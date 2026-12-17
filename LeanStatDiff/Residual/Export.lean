import LeanStatDiff.Cert

open Lean Meta Elab
namespace LeanStatDiff.Export

/-- One closure for all arms. Refuse uninspectable local dependencies. Only definitions
    may have bodies exported. An answer symbol is a typed parameter at the public boundary. -/
def localName (n : Name) : Bool :=
  [`StatDiffRef, `StatDiffPred, `StatDiffCand].any (·.isPrefixOf n)

def protectedName (n : Name) : Bool :=
  n.toString.splitOn "." |>.any fun x =>
    ["answer","solution","referenceanswer","gold","goldanswer"].contains x.toLower

partial def visit (n : Name) (seen : Array Name) (stack : Array Name := #[]) : MetaM (Array Name) := do
  if !localName n || seen.contains n then return seen
  if stack.contains n then throwError "cyclic auxiliary dependency {n}"
  let info ← getConstInfo n
  -- Lean generates proof parameters for e.g. Finset.sort. Re-elaboration must
  -- reconstruct them. Never put a theorem body into the prompt.
  if let .thmInfo t := info then
    if (n.toString.splitOn ".").getLast!.startsWith "_proof_" && (← isProp t.type) &&
        (← hasOnlyAllowedAxiomsExpr (mkConst n (t.levelParams.map Level.param))) then return seen
  let .defnInfo d := info | throwError "refusing non-definition reference {n}"
  if !(← hasOnlyAllowedAxiomsExpr d.type) then throwError "untrusted type {n}"
  let mut deps := d.type.getUsedConstants
  if !protectedName n then
    if !(← hasOnlyAllowedAxiomsExpr d.value) then throwError "untrusted definition {n}"
    deps := deps ++ d.value.getUsedConstants
  let mut acc := seen
  for k in deps do
    acc ← visit k acc (stack.push n)
  return acc.push n

def levels (xs : List Name) : String :=
  if xs.isEmpty then "" else ".{" ++ String.intercalate ", " (xs.map toString) ++ "}"

def render (e : Expr) (tier : Nat := 0) : MetaM String :=
  withOptions (fun o =>
    let o := ((o.setBool `pp.deepTerms true).insert `pp.deepTerms.threshold (.ofNat 100000)).insert `pp.maxSteps (.ofNat 10000000)
    let o := ((o.setBool `pp.fullNames true).setBool `pp.funBinderTypes true).setBool `pp.letVarTypes true
    if tier == 0 then o else if tier == 1 then o.setBool `pp.numericTypes true else o.setBool `pp.all true) do
    return toString (← ppExpr e)

structure Bundle where
  aux : String
  masked : Array Name
  params : String
  goals : Array String
  source : String
  names : Array Name

def indent (t : String) := "  " ++ t.replace "\n" "\n  "

def prepare (arms : Array Expr) (tier : Nat) : MetaM Bundle := do
  let mut required := #[]
  for e in arms do
    for n in e.getUsedConstants do required ← visit n required
  let mut aux := ""
  let mut params := ""
  let mut masked := #[]
  for n in required do
    let .defnInfo d ← getConstInfo n | throwError "not a definition"
    let ty ← render d.type tier
    if protectedName n then
      unless d.levelParams.isEmpty do throwError "polymorphic protected answer"
      params := params ++ s!" (ldProtected{masked.size} : {ty})"
      masked := masked.push n
    else
      if d.value.getUsedConstants.any protectedName then
        throwError "protected dependency in auxiliary definition {n}"
      let val ← render d.value tier
      let kind := if d.hints == .abbrev then "abbrev" else "def"
      aux := aux ++ s!"{kind} {n}{levels d.levelParams} : {ty} :=\n{indent val}\n"
  let mut decls := ""
  let mut texts := #[]
  let mut names := #[]
  for j in [0:arms.size] do
    let e := arms[j]!
    let mut t ← render e tier
    for k in [0:masked.size] do
      t := t.replace masked[k]!.toString s!"ldProtected{k}"
    let name := Name.mkSimple s!"LDPresented{j}"
    decls := decls ++ s!"abbrev {name}{levels (collectLevelParams {} e).params.toList}{params} : Prop :=\n{indent t}\n"
    texts := texts.push t
    names := names.push name
  let publicAux := aux ++ if params.isEmpty then "" else s!"variable{params}\n"
  return {aux := publicAux, params, masked, goals := texts, source := aux ++ decls, names}

def elaborate (base : Environment) (src : String) : IO Environment := do
  let st ← IO.processCommands (Parser.mkInputContext src "offline.lean") {}
    (Command.mkState base {} (Elab.async.set {} false))
  if st.commandState.messages.hasErrors then
    for msg in st.commandState.messages.toList do
      if msg.severity == .error then throw (IO.userError (← msg.toString))
  return st.commandState.env

/-- Local elaboration can generate helper proofs (e.g. the ordering parameter to
    Finset.sort) in a fresh namespace. Inline only such proof terms in our private
    checker. The exported source never contains their declarations. -/
private def restoreProofs (fresh : Environment) (e : Expr) : MetaM Expr := do
  let row ← getEnv
  let mut term := e
  for _ in [0:32] do
    let mut changed := false
    for k in term.getUsedConstants do
      if row.contains k then continue
      let some (.thmInfo t) := fresh.find? k | throwError "unknown dependency {k}"
      unless (k.toString.splitOn ".").getLast!.startsWith "_proof_" do
        throwError "refusing unexpected theorem {k}"
      term := term.replace fun v =>
        if v.isConstOf k then some (t.value.instantiateLevelParams t.levelParams v.constLevels!) else none
      changed := true
    if !changed then return term
  throwError "could not close generated proofs"

/-- Compare independently re-elaborated bodies with the actual row environment.
    No declaration or proof from a reference statement is in the public environment. -/
def verify (bundle : Bundle) (fresh : Environment) (arms : Array Expr) : MetaM (Array (Array String)) := do
  let mut out := #[]
  for (n,info) in fresh.constants.map₂.toList do
    if !localName n then continue
    if let .defnInfo d := info then
      let .defnInfo original ← getConstInfo n | throwError "unexpected local symbol {n}"
      unless ← isDefEq d.type original.type do throwError "type drift {n}"
      let some _ ← mkKernelCert "aux_roundtrip" (← mkEq d.value original.value) (← mkEqRefl original.value)
        | throwError "body drift {n}"
  for j in [0:arms.size] do
    let some (.defnInfo d) := fresh.find? bundle.names[j]! | throwError "missing goal"
    let actual := arms[j]!
    let presented ← restoreProofs fresh (mkAppN d.value (bundle.masked.map mkConst)).headBeta
    let some axs ← verifyInKernelWithAxioms (← mkEq actual presented) (← mkEqRefl actual)
      | throwError "rfl failed for arm {j}"
    out := out.push axs
  return out

def runMeta {α : Type} (env : Environment) (m : MetaM α) : IO α := do
  let c : Core.Context := {fileName := "offline",fileMap := FileMap.ofString "",maxHeartbeats := 0}
  return (← (m.run' {}).toIO c {env}).1

def exportArms (base row : Environment) (hdr : String) (arms : Array Expr) : IO Json := do
  let mut errors := #[]
  for tier in [0:3] do
    try
      let bundle ← runMeta row (prepare arms tier)
      let fresh ← elaborate base (hdr ++ "\nnoncomputable section\nset_option checkBinderAnnotations false\n" ++ bundle.source)
      let axs ← runMeta row (verify bundle fresh arms)
      return Json.mkObj [("aux_context",toJson bundle.aux),("arms",toJson bundle.goals),
        ("protected_inputs",toJson (bundle.masked.map toString)), ("rfl_axioms",toJson axs),
        ("tier",toJson tier), ("verified", toJson true)]
    catch e => errors := errors.push (toString e)
  return Json.mkObj [("verified",toJson false),("errors",toJson errors)]

end LeanStatDiff.Export
