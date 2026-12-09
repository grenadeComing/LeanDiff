import Lean
import LeanStatDiff.MathlibEnv
import LeanStatDiff.Cert
import LeanStatDiff.Prover

namespace LeanStatDiff

open Lean Meta

/--
Generalize any unassigned universe metavariables in `e` into distinct named universe parameters
(`u_1`, `u_2`, ...), while preserving all existing named universe parameters, independence,
`Level.succ`, `Level.max`, and `Level.imax`.
-/
def generalizeUniverseMVars (e : Expr) (avoid : Array Name := #[]) : MetaM Expr := do
  let e ← instantiateMVars e
  let collectedM := collectLevelMVars {} e
  if collectedM.result.isEmpty then
    return e
  let existing := (collectLevelParams {} e).params
  let mut used : Array Name := existing ++ avoid
  let mut nextIdx : Nat := 1
  for lmvar in collectedM.result do
    if !(← isLevelMVarAssigned lmvar) then
      let mut cand := Name.mkSimple s!"u_{nextIdx}"
      nextIdx := nextIdx + 1
      while used.contains cand do
        cand := Name.mkSimple s!"u_{nextIdx}"
        nextIdx := nextIdx + 1
      used := used.push cand
      assignLevelMVar lmvar (.param cand)
  instantiateMVars e

/--
Consistently rename corresponding universe parameters of `s2` to match `s1`
only when both expressions have the exact same universe-parameter arity (`ps1.size == ps2.size`),
never grounding or collapsing distinct parameters.
-/
def alignRenamedUniverseParams (s1 s2 : Expr) : Expr × Expr :=
  let ps1 := (collectLevelParams {} s1).params
  let ps2 := (collectLevelParams {} s2).params
  if ps1.size != ps2.size || ps1 == ps2 then
    (s1, s2)
  else
    let pairs := (ps2.toList.zip ps1.toList).filter fun (p2, p1) => p2 != p1
    if pairs.isEmpty then
      (s1, s2)
    else
      let fromPs := pairs.map (·.1)
      let toLvls := pairs.map fun (_, p1) => Level.param p1
      (s1, s2.instantiateLevelParams fromPs toLvls)

/--
Entrypoint universe-parameter name alignment:
Bijectively renames `s2`'s universe parameters so that its prefix of length `min |ps1| |ps2|`
uses `s1`'s parameter names (and any excess parameters of `s2` avoid colliding with `ps1`),
never collapsing distinct parameters (`|ps2'| == |ps2|`).
-/
def alignEntrypointUniverseParams (s1 s2 : Expr) : Expr × Expr :=
  let ps1 := (collectLevelParams {} s1).params
  let ps2 := (collectLevelParams {} s2).params
  let m := min ps1.size ps2.size
  if m == 0 || ps1 == ps2 then
    (s1, s2)
  else Id.run do
    let mut usedTargets : Array Name := #[]
    for i in [0:m] do
      usedTargets := usedTargets.push ps1[i]!
    let mut nextIdx : Nat := 1
    let mut targetNames : Array Name := #[]
    for i in [0:ps2.size] do
      if i < m then
        targetNames := targetNames.push ps1[i]!
      else
        let cur := ps2[i]!
        if !usedTargets.contains cur then
          usedTargets := usedTargets.push cur
          targetNames := targetNames.push cur
        else
          let mut cand := Name.mkSimple s!"u_{nextIdx}"
          nextIdx := nextIdx + 1
          while usedTargets.contains cand || ps1.contains cand || ps2.contains cand do
            cand := Name.mkSimple s!"u_{nextIdx}"
            nextIdx := nextIdx + 1
          usedTargets := usedTargets.push cand
          targetNames := targetNames.push cand
    if targetNames == ps2 then
      (s1, s2)
    else
      let s2Ren := s2.instantiateLevelParams ps2.toList (targetNames.toList.map Level.param)
      if isBijectiveLevelRenaming s2 s2Ren then (s1, s2Ren) else (s1, s2)

/--
Find a bijective level-parameter renaming `s2'` of `s2` such that `safeDefEq s1 s2'`,
preserving level-parameter independence (`ps1.size == ps2.size`).
-/
def findBijectiveLevelDefEq? (s1 s2 : Expr) : MetaM (Option Expr) := do
  let ps1 := (collectLevelParams {} s1).params
  let ps2 := (collectLevelParams {} s2).params
  if ps1.size != ps2.size then
    return none
  if ps1.isEmpty then
    if ← safeDefEq s1 s2 then return some s2 else return none
  let metaMatch? ← withoutModifyingState do
    let lmvars ← ps2.mapM fun _ => mkFreshLevelMVar
    let s2Meta := s2.instantiateLevelParams ps2.toList lmvars.toList
    if !(← safeDefEq s1 s2Meta) then
      return none
    let lvls ← lmvars.mapM instantiateLevelMVars
    if lvls.any (·.hasMVar) then
      return none
    let s2Inst := s2.instantiateLevelParams ps2.toList lvls.toList
    if isBijectiveLevelRenaming s2 s2Inst && (← safeDefEq s1 s2Inst) then
      return some s2Inst
    return none
  if metaMatch?.isSome then
    return metaMatch?
  let s2Pos := (alignRenamedUniverseParams s1 s2).2
  if isBijectiveLevelRenaming s2 s2Pos && (← safeDefEq s1 s2Pos) then
    return some s2Pos
  return none

/--
Canonicalize surface relational sugar (`GT.gt` -> `LT.lt`, `GE.ge` -> `LE.le`) and
eliminate projection redexes created by CIC telescope uncurrying (`Subtype.val (Subtype.mk a h) -> a`,
`Subtype.property (Subtype.mk a h) -> h`, `.proj ``Subtype`, `Fact.out (Fact.mk h) -> h`).
All rewrites preserve exact Lean kernel definitional equality (`isDefEq`).
-/
def normalizeOpsAndProjs (e : Expr) : MetaM Expr := do
  let e ← Core.betaReduce e
  Core.transform e (post := fun sub => do
    if sub.isAppOfArity ``GT.gt 4 then
      let lvls := sub.getAppFn.constLevels!
      return .visit (mkApp4 (mkConst ``LT.lt lvls) (sub.getArg! 0) (sub.getArg! 1) (sub.getArg! 3) (sub.getArg! 2))
    if sub.isAppOfArity ``GE.ge 4 then
      let lvls := sub.getAppFn.constLevels!
      return .visit (mkApp4 (mkConst ``LE.le lvls) (sub.getArg! 0) (sub.getArg! 1) (sub.getArg! 3) (sub.getArg! 2))
    if sub.isAppOfArity ``Subtype.val 3 then
      let arg := sub.getArg! 2
      if arg.isAppOfArity ``Subtype.mk 4 then
        return .visit (arg.getArg! 2)
    if sub.isAppOfArity ``Subtype.property 3 then
      let arg := sub.getArg! 2
      if arg.isAppOfArity ``Subtype.mk 4 then
        return .visit (arg.getArg! 3)
    if sub.isAppOfArity ``Fact.out 2 then
      let arg := sub.getArg! 1
      if arg.isAppOfArity ``Fact.mk 2 then
        return .visit (arg.getArg! 1)
    if let .proj ``Subtype idx arg := sub then
      if arg.isAppOfArity ``Subtype.mk 4 then
        if idx == 0 then
          return .visit (arg.getArg! 2)
        else if idx == 1 then
          return .visit (arg.getArg! 3)
    return .continue)

/--
Proof-producing CIC telescope canonicalizer:
Transforms `(e : Prop)` into `(eCanon, prfIff : e ↔ eCanon)` by direct CIC proof-term construction:
- Case A: `(∃ x, P x) → Q` ↔ `∀ x, P x → Q`
- Case B: `∀ (x : {a : α // P a}), B x` ↔ `∀ (a : α) (ha : P a), B ⟨a, ha⟩` (via `Subtype` eta)
- Case C: `∀ [Fact P], B` ↔ `∀ (h : P) / [h : P], B ⟨h⟩` (via `Fact` eta)
- Case D: `(h : IsDomain R)` ↔ `[h : IsDomain R]` (Prop-valued typeclass promotion)
- Operator sugar `>`/`≥` ↔ `<`/`≤` and projection redexes (definitionally equal).
-/
partial def canonicalizeTelescopeCert (fuel : Nat) (e : Expr) (fallback : Option (IO.Ref Bool) := none) : MetaM (Expr × Expr) := do
  if fuel == 0 || !e.headBeta.isForall then
    let eNorm ← normalizeOpsAndProjs e
    if ← safeDefEq e eNorm then
      return (eNorm, mkApp (mkConst ``Iff.refl) e)
    else
      if let some flag := fallback then flag.set true
      return (e, mkApp (mkConst ``Iff.refl) e)
  let e := e.headBeta
  let nm := e.bindingName!
  let dom := e.bindingDomain!
  let body := e.bindingBody!
  let bi := e.bindingInfo!

  -- Case A: `(∃ x, P x) → Q` (non-dependent)
  if !body.hasLooseBVars && dom.isAppOfArity ``Exists 2 then
    let alpha := dom.getArg! 0
    let pred := dom.getArg! 1
    let (canon, mpBody, mprBody) ← withLocalDeclD `x alpha fun x => do
      let px := (mkApp pred x).headBeta
      withLocalDeclD `hx px fun hx => do
        let (body', hBodyIff) ← canonicalizeTelescopeCert (fuel - 1) body fallback
        let canon ← mkForallFVars #[x, hx] body'
        let mp ← withLocalDeclD `_hOrig e fun hOrig => do
          let exProof ← mkAppOptM ``Exists.intro #[some alpha, some pred, some x, some hx]
          let applied := mkApp hOrig exProof
          let rhs ← mkAppM ``Iff.mp #[hBodyIff, applied]
          mkLambdaFVars #[hOrig, x, hx] rhs
        let mpr ← withLocalDeclD `_hCanon canon fun hCanon => do
          withLocalDeclD `_hex dom fun hex => do
            let elimFn ← do
              let hAp := mkApp2 hCanon x hx
              let hOrigBody ← mkAppM ``Iff.mpr #[hBodyIff, hAp]
              mkLambdaFVars #[x, hx] hOrigBody
            let bodyElim ← mkAppOptM ``Exists.elim #[some alpha, some pred, some body, some hex, some elimFn]
            mkLambdaFVars #[hCanon, hex] bodyElim
        return (canon, mp, mpr)
    let prf ← mkAppM ``Iff.intro #[mpBody, mprBody]
    return (canon, prf)

  -- Case B: `Subtype` binder uncurrying `{a : α // P a}`
  if dom.isAppOfArity ``Subtype 2 then
    let alpha := dom.getArg! 0
    let pred := dom.getArg! 1
    let bi' := if bi == .instImplicit then .default else bi
    let (canon, mp, mpr) ← withLocalDecl nm bi' alpha fun a => do
      let pa := (mkApp pred a).headBeta
      withLocalDeclD (nm.appendAfter "_prop") pa fun ha => do
        let mkTerm ← mkAppOptM ``Subtype.mk #[some alpha, some pred, some a, some ha]
        let instBody := body.instantiate1 mkTerm
        let (body', hBodyIff) ← canonicalizeTelescopeCert (fuel - 1) instBody fallback
        let canon ← mkForallFVars #[a, ha] body'
        let mp ← withLocalDeclD `_hOrig e fun hOrig => do
          let hAp := mkApp hOrig mkTerm
          let rhs ← mkAppM ``Iff.mp #[hBodyIff, hAp]
          mkLambdaFVars #[hOrig, a, ha] rhs
        let mpr ← withLocalDeclD `_hCanon canon fun hCanon => do
          withLocalDecl nm bi dom fun x => do
            let x1 ← mkAppOptM ``Subtype.val #[some alpha, some pred, some x]
            let x2 ← mkAppOptM ``Subtype.property #[some alpha, some pred, some x]
            let hBodyAtX := hBodyIff.replaceFVars #[a, ha] #[x1, x2]
            let hAp := mkApp2 hCanon x1 x2
            let rhs ← mkAppM ``Iff.mpr #[hBodyAtX, hAp]
            mkLambdaFVars #[hCanon, x] rhs
        return (canon, mp, mpr)
    let prf ← mkAppM ``Iff.intro #[mp, mpr]
    return (canon, prf)

  -- Case C: `Fact` binder unwrapping
  if dom.isAppOfArity ``Fact 1 then
    let p := dom.getArg! 0
    let env ← getEnv
    let bi' :=
      match p.getAppFn with
      | .const c _ => if isClass env c then BinderInfo.instImplicit else BinderInfo.default
      | _ => BinderInfo.default
    let (canon, mp, mpr) ← withLocalDecl nm bi' p fun h => do
      let mkTerm ← mkAppOptM ``Fact.mk #[some p, some h]
      let instBody := body.instantiate1 mkTerm
      let (body', hBodyIff) ← canonicalizeTelescopeCert (fuel - 1) instBody fallback
      let canon ← mkForallFVars #[h] body'
      let mp ← withLocalDeclD `_hOrig e fun hOrig => do
        let hAp := mkApp hOrig mkTerm
        let rhs ← mkAppM ``Iff.mp #[hBodyIff, hAp]
        mkLambdaFVars #[hOrig, h] rhs
      let mpr ← withLocalDeclD `_hCanon canon fun hCanon => do
        withLocalDecl nm bi dom fun hf => do
          let hout ← mkAppOptM ``Fact.out #[some p, some hf]
          let hBodyAtF := hBodyIff.replaceFVars #[h] #[hout]
          let hAp := mkApp hCanon hout
          let rhs ← mkAppM ``Iff.mpr #[hBodyAtF, hAp]
          mkLambdaFVars #[hCanon, hf] rhs
      return (canon, mp, mpr)
    let prf ← mkAppM ``Iff.intro #[mp, mpr]
    return (canon, prf)

  -- Case D: Standard binder + Prop-valued typeclass promotion (`(h : IsDomain R)` ↔ `[h : IsDomain R]`)
  let env ← getEnv
  let domProp ← tryCatchRuntimeEx (isProp dom) (fun _ => pure false)
  let domIsClass :=
    match dom.getAppFn with
    | .const c _ => isClass env c
    | _ => false
  let bi' := if bi != .instImplicit && domProp && domIsClass then BinderInfo.instImplicit else bi
  let (canon, mp, mpr) ← withLocalDecl nm bi' dom fun x => do
    let (body', hBodyIff) ← canonicalizeTelescopeCert (fuel - 1) (body.instantiate1 x) fallback
    let canon ← mkForallFVars #[x] body'
    let mp ← withLocalDeclD `_hOrig e fun hOrig => do
      let hAp := mkApp hOrig x
      let rhs ← mkAppM ``Iff.mp #[hBodyIff, hAp]
      mkLambdaFVars #[hOrig, x] rhs
    let mpr ← withLocalDeclD `_hCanon canon fun hCanon => do
      withLocalDecl nm bi dom fun xOrig => do
        let hBodyAtX := hBodyIff.replaceFVars #[x] #[xOrig]
        let hAp := mkApp hCanon xOrig
        let rhs ← mkAppM ``Iff.mpr #[hBodyAtX, hAp]
        mkLambdaFVars #[hCanon, xOrig] rhs
    return (canon, mp, mpr)
  let prf ← mkAppM ``Iff.intro #[mp, mpr]
  return (canon, prf)

/-- Run proof-producing CIC canonicalization, returning `(canonExpr, prfIff : e ↔ canonExpr)` verified in `Lean.addDecl`. -/
def canonicalizeStmtWithStatus (e : Expr) : MetaM (Expr × Expr × Bool) := do
  let g ← generalizeUniverseMVars e
  let fallback ← IO.mkRef false
  let res? ← tryCatchRuntimeEx
    (do
      let (c0, prf0) ← canonicalizeTelescopeCert 32 g (some fallback)
      let c ← normalizeOpsAndProjs c0
      if !(← safeDefEq c0 c) then
        return none
      let iffGoal := mkApp2 (mkConst ``Iff) g c
      if ← verifyInKernel iffGoal prf0 then
        return some (c, prf0)
      return none)
    (fun _ => return none)
  match res? with
  | some (c, p) => return (c, p, ← fallback.get)
  | none =>
    let reflPrf := mkApp (mkConst ``Iff.refl) g
    return (g, reflPrf, true)

def canonicalizeStmtWithProof (e : Expr) : MetaM (Expr × Expr) := do
  let (c, p, _) ← canonicalizeStmtWithStatus e
  return (c, p)

/-- Convenience wrapper returning only the canonicalized expression. -/
def canonicalizeStmt (e : Expr) : MetaM Expr := do
  return (← canonicalizeStmtWithProof e).1

end LeanStatDiff