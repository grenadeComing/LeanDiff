import Lean
import LeanStatDiff.Residual

open Lean Elab Meta Term LeanStatDiff

namespace Offline

def check (p : Expr) : TermElabM (Option (Array String)) := do
  if p.hasFVar || p.hasLooseBVars then return none
  try
    let top ← `(tactic| first
      | (refine ⟨⟨continuous_neg, (Homeomorph.neg ℝ).isOpenMap⟩, continuous_neg, (Homeomorph.neg ℝ).isOpenMap⟩))
    if let some h ← tryProveWithTacticExpr p top (800 * 1000) then
      if let some a ← verifyInKernelWithAxioms p h then return some a
    let constTac ← `(tactic|
      (intro h
       have ho : IsOpenMap (fun _ : ℝ => (0 : ℝ)) := h.1.2
       apply not_isOpen_singleton (0 : ℝ)
       simpa using ho Set.univ isOpen_univ))
    if let some h ← tryProveWithTacticExpr p constTac (800 * 1000) then
      if let some a ← verifyInKernelWithAxioms p h then return some a
    let tac ← `(tactic| first | (constructor <;> first | positivity | norm_num | fun_prop | simp) | (norm_num; done) | (simp; done) | (decide; done))
    if let some h ← tryProveWithTacticExpr p tac (4000 * 1000) then
      if let some a ← verifyInKernelWithAxioms p h then return some a
    if let some (h,_) ← tryProveGoalExpr p .fast then
      return ← verifyInKernelWithAxioms p h
    return none
  catch _ => return none

def instantiateAt (f : Expr) (args : Array Expr) : MetaM (Option Expr) := do
  let mut p := f
  for a in args do
    if !p.isForall || !(← isDefEq p.bindingDomain! (← inferType a)) then return none
    p := p.bindingBody!.instantiate1 a
  return some p

/-- Independently check a large re-elaborated body if the bounded Meta precheck
    ran out of resources. The theorem constant still passes the original Cert gate.
    Keep the actual C++ check and transitive axiom check mandatory here too. -/
def checkInline (ty proof : Expr) : MetaM (Array String) := withoutModifyingState do
  for e in #[ty, proof] do
    if e.hasFVar || e.hasMVar || e.hasLooseBVars || usesSorryBackedConst (← getEnv) e ||
        !(← hasOnlyAllowedAxiomsExpr e) then throwError "open or untrusted replay term"
  let levels := (collectLevelParams (collectLevelParams {} ty) proof).params.toList
  let decl := Declaration.thmDecl {
    name := `_ld_replay_body, levelParams := levels, type := ty, value := proof }
  match (← getEnv).addDeclCore 0 8192 decl none (doCheck := true) with
  | .error _ => throwError "kernel rejected inline replay"
  | .ok env =>
    setEnv env
    let axs ← Lean.collectAxioms `_ld_replay_body
    unless axs.all isAllowedAxiom do throwError "non-standard replay axiom"
    return (axs.map (·.toString)).qsort (· < ·)

def audit (spec : Bool) : TermElabM Json := do
  let sol ← getConstInfo `tr_solution
  let p ← getConstInfo `AuditTarget
  let r ← getConstInfo `TRGoal
  let some proof := sol.value? true | throwError "missing theorem body"
  let some rr := r.value? | throwError "not an abbrev"
  let some tt := p.value? | throwError "not an abbrev"
  let lv := sol.type.getAppArgs.back!.constLevels!
  let residual := rr.instantiateLevelParams r.levelParams lv
  let target := if spec then groundLevelParamsToZero tt
    else if p.levelParams.length == lv.length then tt.instantiateLevelParams p.levelParams lv else tt
  let defCheck ← verifyInKernelWithAxioms (mkNot residual) proof
  let some axs ← verifyInKernelWithAxioms (mkNot residual) (mkConst sol.name (sol.levelParams.map Level.param))
    | throwError "rejected negation"
  if spec && (lv.any fun v => !v.isZero) then throwError "unexpected universe"
  if defCheck.isNone then
    let inlineAxs ← checkInline (mkNot residual) proof
    unless inlineAxs == axs do throwError "axioms disagree"
  let r0 := [("inline_body", toJson true),("direct_kernel_recheck",toJson defCheck.isNone),("verified_neg_R", toJson true), ("axioms",toJson axs),("levelZero",toJson spec)]
  let pre := target.getArg! 0
  let conc := target.getArg! 1
  let n ← forallTelescope pre fun xs _ => pure xs.size
  let k ← forallTelescope residual fun xs _ => pure xs.size
  let openResult := fun (s : String) => Json.mkObj (("status",toJson s)::r0)
  if k == 0 then return openResult "NO_OUTER_BINDER"
  withLocalDeclD `_r residual fun h => do
    let body ← zetaReduce (mkApp proof h).headBeta
    let some app := body.find? (fun e => e.getAppFn == h && e.getAppNumArgs == k &&
        !e.hasLooseBVars && !e.getAppArgs.any (·.hasFVar))
      | return openResult "NO_CLOSED_APPLICATION"
    let vals := app.getAppArgs
    let shown ← vals.mapM fun v => do
      return Json.mkObj [("term",toJson (toString (← ppExpr v))), ("type",toJson (toString (← ppExpr (← inferType v))))]
    let r1 := ("assignment",toJson shown)::r0
    let result := fun (s : String) => Json.mkObj (("status",toJson s)::r1)
    if n != k then return result "BINDER_MAPPING_REQUIRED"
    let some g ← instantiateAt pre vals | return result "BINDER_TYPE_MISMATCH"
    let some c ← instantiateAt conc vals | return result "BINDER_TYPE_MISMATCH"
    if !g.isAppOfArity ``Iff 2 then return result "NOT_PRE_IFF"
    -- Check the local disagreement itself. A global ¬R and a syntactic application
    -- of h are insufficient when a solution uses several distinct instantiations.
    let localProof ← withLocalDeclD `_hc c fun hc => do
      let term := body.replace fun e => if e == app then some hc else none
      mkLambdaFVars #[hc] term
    let mut sep ← verifyInKernelWithAxioms (mkNot c) localProof
    if sep.isNone then sep ← check (mkNot c)
    let both := mkApp2 (mkConst ``And) (g.getArg! 0) (g.getArg! 1)
    let yes ← check both
    let no ← if yes.isNone then check (mkNot both) else pure none
    let label :=
      if yes.isSome then if sep.isSome then "CERTIFIED_SHARED_CONC_SEP" else "PRE_ONLY"
      else if no.isSome then if sep.isSome then "VERIFIED_OFF_DOMAIN" else "OUTSIDE_PRE_ONLY"
      else "DOMAIN_UNVERIFIED"
    return Json.mkObj (r1 ++ [("status",toJson label),("local_neg_axioms",toJson sep),
      ("pre_axioms",toJson yes),("neg_pre_axioms",toJson no),
      ("at_pre",toJson (toString (← ppExpr both)))])

def replay (base : Environment) (row : Json) : IO Json := do
  let .ok src := row.getObjValAs? String "source" | throw (IO.userError "source")
  let .ok spec := row.getObjValAs? Bool "spec" | throw (IO.userError "spec")
  let ctx := Parser.mkInputContext src "replay.lean"
  let opts := Elab.async.set {} false
  let st ← IO.processCommands ctx {} (Command.mkState base {} opts)
  if st.commandState.messages.hasErrors then
    for msg in st.commandState.messages.toList do
      if msg.severity == .error then throw (IO.userError (← msg.toString))
  let cc : Core.Context := { fileName := "replay", fileMap := ctx.fileMap, maxHeartbeats := 0 }
  return (← ((audit spec).run' {} {}).toIO cc { env := st.commandState.env }).1
end Offline

unsafe def main (xs : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Mathlib }, { module := `LeanStatDiff.Residual }, { module := `Lean }] {} 0 (loadExts := true)
  let h ← IO.FS.Handle.mk xs[1]! .write
  for line in (← IO.FS.readFile xs[0]!).splitOn "\n" do
    if line.isEmpty then continue
    let .ok r := Json.parse line | throw (IO.userError "bad json")
    let obj ← try Offline.replay env r catch e => pure <| Json.mkObj [("status",toJson "ERROR"),("error",toJson (toString e))]
    h.putStrLn (Json.mkObj [("id",(r.getObjVal? "id").toOption.get!),("audit",obj)]).compress
    h.flush
