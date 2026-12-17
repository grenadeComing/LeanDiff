import Lean
import LeanStatDiff.Types
import LeanStatDiff.Cert
import LeanStatDiff.Decompose
import LeanStatDiff.Prover
import LeanStatDiff.Counterexample

namespace LeanStatDiff

open Lean Meta Elab Term

/-!
## Definitional Witness Reconstruction (P0) & Domain-Constrained Re-search (P1)

1. **Acyclic definitional premise elimination**:
   Extracts non-circular explicit definitions from premise conjuncts of three general shapes:
   - direct equality: `x = D` or `D = x`
   - total pointwise function equality: `∀ y₁ ... yₖ, f y₁ ... yₖ = D` (or symmetric)
   - total pointwise predicate equivalence: `∀ y₁ ... yₖ, P y₁ ... yₖ ↔ D` (or symmetric)
   All eliminated definitions are kept in closed form over only the remaining binders `remBinders`.

2. **P0 (Definitional Witness Reconstruction)**:
   Given an off-domain conclusion refutation with existing concrete witness values `wbVals`,
   keeps the non-definitional variable assignments, reconstructs definitional binders from
   `cand.pre1 ∧ cand.pre2`, and kernel-verifies both original shared premises and conclusion
   disagreement (aided by propositional `ce_iff_disagree_*` cancellation).

3. **P1 (Domain-Constrained Re-search)**:
   Without altering the exact residual `R` or its `R ↔ T` certificate:
   - **P1a**: Definitional premise separation search on `pre1 ∧ ¬pre2` and `pre2 ∧ ¬pre1`.
   - **P1b**: Shared-domain conclusion search on `G_π := ∀ x⃗, (pre1 ∧ pre2) → (conc1 ↔ conc2)`
     with definitional premise elimination, followed by full end-to-end kernel verification
     against the original `cand.pre1 ∧ cand.pre2` and `¬(cand.conc1 ↔ cand.conc2)`.
-/

structure DefBinding where
  binder : Expr
  value  : Expr
  kind   : String  -- "eq" | "fun_eq" | "pred_iff"
  deriving Inhabited

structure DefElimResult where
  defs          : Array DefBinding
  remBinders    : Array Expr
  remAtoms      : Array Expr
  eliminatedIds : Std.HashSet FVarId

structure ReconstructedRefutation where
  prfNegComp : Expr
  isPremise  : Bool
  usedSpec   : Bool
  source     : String
  domainTag  : String
  wLbl       : String
  wAssigns   : Array BindingAssignment
  wbVals     : Array WitnessBinderVal
  deriving Inhabited

private def mkAndArrayRec (es : Array Expr) : Expr :=
  if es.isEmpty then Lean.mkConst ``True
  else if es.size == 1 then es[0]!
  else (es.extract 0 (es.size - 1)).foldr (fun a acc => mkApp2 (Lean.mkConst ``And) a acc) es[es.size - 1]!

private def safeMetaCheck (e : Expr) : MetaM Bool :=
  tryCatchRuntimeEx (do Meta.check e; return true) (fun _ => return false)

/-- Check whether binder `fv` can be eliminated without breaking the type of any remaining binder. -/
private def isEligibleDefBinder (binders : Array Expr) (elimSet : Std.HashSet FVarId) (fv : Expr) :
    MetaM Bool := do
  let .fvar fid := fv | return false
  if elimSet.contains fid then return false
  if !binders.any (fun b => b.fvarId! == fid) then return false
  let decl ← fid.getDecl
  if decl.binderInfo == .instImplicit then return false
  if decl.type.isSort then return false
  for other in binders do
    let ofid := other.fvarId!
    if ofid != fid && !elimSet.contains ofid then
      let odecl ← ofid.getDecl
      if odecl.type.containsFVar fid then
        return false
  return true

/-- Check whether `atom` defines some eligible binder via `x = D`, `∀ ys, f ys = D`, or `∀ ys, P ys ↔ D`. -/
private def tryMatchDefAtom (binders : Array Expr) (elimSet : Std.HashSet FVarId) (atom : Expr) :
    MetaM (Option (Expr × Expr × String)) := do
  let atom := atom.consumeMData.headBeta
  tryCatchRuntimeEx
    (forallTelescope atom fun ys body => do
      -- Only accept total definitions (no propositional guards among `ys`).
      for y in ys do
        let yTy ← inferType y
        if ← isProp yTy then
          return none
      let body := body.consumeMData.headBeta
      let checkSide (lhs rhs : Expr) (kind : String) : MetaM (Option (Expr × Expr × String)) := do
        let lhs := lhs.consumeMData.headBeta
        let rhs := rhs.consumeMData.headBeta
        if rhs.hasLooseBVars || rhs.hasExprMVar then
          return none
        if ys.isEmpty then
          let .fvar fid := lhs | return none
          if !(← isEligibleDefBinder binders elimSet lhs) then return none
          if rhs.containsFVar fid then return none
          let expectedTy := (← fid.getDecl).type
          let rhsTy ← inferType rhs
          if !(← safeDefEq rhsTy expectedTy) then return none
          if !(← safeMetaCheck rhs) then return none
          return some (lhs, rhs, kind)
        else
          let fn := lhs.getAppFn
          let args := lhs.getAppArgs
          let .fvar fid := fn | return none
          if args != ys then return none
          if !(← isEligibleDefBinder binders elimSet fn) then return none
          if rhs.containsFVar fid then return none
          for y in ys do
            if (← y.fvarId!.getDecl).type.containsFVar fid then
              return none
          let val ← mkLambdaFVars ys rhs
          let expectedTy := (← fid.getDecl).type
          let valTy ← inferType val
          if !(← safeDefEq valTy expectedTy) then return none
          if !(← safeMetaCheck val) then return none
          return some (fn, val, kind)
      if body.isAppOfArity ``Eq 3 then
        let eqTy := body.getArg! 0
        if eqTy.isSort then return none
        let lhs := body.getArg! 1
        let rhs := body.getArg! 2
        let k := if ys.isEmpty then "eq" else "fun_eq"
        if let some hit ← checkSide lhs rhs k then return some hit
        if let some hit ← checkSide rhs lhs k then return some hit
      else if body.isAppOfArity ``Iff 2 then
        let lhs := body.getArg! 0
        let rhs := body.getArg! 1
        if let some hit ← checkSide lhs rhs "pred_iff" then return some hit
        if let some hit ← checkSide rhs lhs "pred_iff" then return some hit
      return none)
    (fun _ => return none)

private def isTrivialDefAtom (atom : Expr) : MetaM Bool := do
  let atom := atom.consumeMData.headBeta
  if atom.isConstOf ``True then return true
  tryCatchRuntimeEx
    (forallTelescope atom fun _ body => do
      let body := body.consumeMData.headBeta
      if body.isAppOfArity ``Eq 3 then
        safeDefEq (body.getArg! 1) (body.getArg! 2)
      else if body.isAppOfArity ``Iff 2 then
        safeDefEq (body.getArg! 0) (body.getArg! 1)
      else
        return false)
    (fun _ => return false)

/--
Extract an acyclic set of definitional bindings from `preConj` over `binders`.
Invariant: every `d.value` in `defs` mentions ONLY binders in `remBinders`.
-/
def extractAcyclicDefs (binders : Array Expr) (preConj : Expr) : MetaM DefElimResult := do
  let mut curAtoms := flattenAnd preConj
  let mut defs : Array DefBinding := #[]
  let mut elimSet : Std.HashSet FVarId := {}
  for _ in [0:binders.size] do
    let mut found? : Option (Expr × Expr × String) := none
    for atom in curAtoms do
      if found?.isNone then
        if let some hit ← tryMatchDefAtom binders elimSet atom then
          found? := some hit
    match found? with
    | none => break
    | some (fv, val, kind) =>
      -- Substitute `fv := val` into all previously extracted definitions and all remaining atoms.
      defs := defs.map fun d => { d with value := (d.value.replaceFVars #[fv] #[val]).headBeta }
      defs := defs.push { binder := fv, value := val, kind }
      elimSet := elimSet.insert fv.fvarId!
      curAtoms := curAtoms.map fun a => (a.replaceFVars #[fv] #[val]).headBeta
  let remBinders := binders.filter fun b => !elimSet.contains b.fvarId!
  let mut remAtoms : Array Expr := #[]
  for a in curAtoms do
    if !(← isTrivialDefAtom a) then
      remAtoms := remAtoms.push a
  return { defs, remBinders, remAtoms, eliminatedIds := elimSet }

/-- Prove a closed proposition in Lean's kernel, splitting `And` recursively and combining ground + full tactics. -/
partial def proveClosedPropInKernel (goal : Expr) : TermElabM (Option Expr) := do
  let goal := (← instantiateMVars goal).consumeMData.headBeta
  if goal.hasFVar || goal.hasLooseBVars || goal.hasExprMVar then
    return none
  withLCtx {} {} do
    if goal.isAppOfArity ``And 2 then
      let g0 := goal.getArg! 0
      let g1 := goal.getArg! 1
      if let some p0 ← proveClosedPropInKernel g0 then
        if let some p1 ← proveClosedPropInKernel g1 then
          let prf ← mkAppM ``And.intro #[p0, p1]
          if ← verifyInKernel goal prf then
            return some prf
    if let some prf ← tryProveGroundExpr goal 0 then
      if ← verifyInKernel goal prf then
        return some prf
    if let some (prf, _) ← tryProveGoalExpr goal .full then
      if ← verifyInKernel goal prf then
        return some prf
    return none

private def ppCompactValue (e : Expr) : MetaM String := do
  let s := toString (← ppExpr e)
  if s.length <= 160 then return s
  else return (s.take 157).toString ++ "..."

/-- Reconstruct concrete values, `BindingAssignment`s, and `WitnessBinderVal`s for all `sharedBinders`. -/
private def buildFullAssignment (sharedBinders : Array Expr) (el : DefElimResult)
    (remVals : Array Expr) (extraTag : String := "") :
    MetaM (Option (Array Expr × Array BindingAssignment × Array WitnessBinderVal × String)) := do
  if remVals.size != el.remBinders.size then
    return none
  let mut fullVals : Array Expr := #[]
  let mut assigns : Array BindingAssignment := #[]
  let mut wbVals : Array WitnessBinderVal := #[]
  let mut labels : Array String := #[]
  for fv in sharedBinders do
    let decl ← fv.fvarId!.getDecl
    let val? : Option (Expr × Bool) ← do
      match el.remBinders.findIdx? (fun b => b.fvarId! == fv.fvarId!) with
      | some ri => pure (some (remVals[ri]!, false))
      | none =>
        match el.defs.find? (fun d => d.binder.fvarId! == fv.fvarId!) with
        | some d =>
          let v := (d.value.replaceFVars el.remBinders remVals).headBeta
          pure (some (v, true))
        | none => pure none
    let some (val, isDef) := val? | return none
    if val.hasFVar || val.hasLooseBVars || val.hasExprMVar then
      return none
    let expectedTy := (decl.type.replaceFVars (sharedBinders.extract 0 fullVals.size) fullVals).headBeta
    let valTy ← inferType val
    if !(← safeDefEq valTy expectedTy) then
      return none
    if !(← safeMetaCheck val) then
      return none
    fullVals := fullVals.push val
    wbVals := wbVals.push { userName := decl.userName, binderInfo := decl.binderInfo, val }
    if decl.binderInfo != .instImplicit then
      let valStr ← ppCompactValue val
      let tyStr := toString (← ppExpr expectedTy)
      assigns := assigns.push {
        varName := decl.userName.toString
        varType := tyStr
        value := valStr
      }
      let tag := if isDef then " [def]" else ""
      labels := labels.push s!"{decl.userName} := {valStr}{tag}"
  let baseLbl := if labels.isEmpty then "(closed proposition)" else String.intercalate ", " labels.toList
  let fullLbl := if extraTag.isEmpty then baseLbl else s!"{baseLbl} [{extraTag}]"
  return some (fullVals, assigns, wbVals, fullLbl)

/-- Match concrete values for `remBinders` out of an existing `wbVals` array (no new value search). -/
private def matchExistingRemVals (remBinders : Array Expr) (wbVals : Array WitnessBinderVal) :
    TermElabM (Option (Array Expr)) := do
  let mut usedWb := Array.replicate wbVals.size false
  let mut substFrom : Array Expr := #[]
  let mut substTo : Array Expr := #[]
  for fv in remBinders do
    let decl ← fv.fvarId!.getDecl
    let expectedTy := (decl.type.replaceFVars substFrom substTo).headBeta
    if decl.binderInfo == .instImplicit then
      let mut matchedInst? : Option Expr := none
      for j in [0:wbVals.size] do
        if !usedWb[j]! && matchedInst?.isNone && wbVals[j]!.binderInfo == .instImplicit then
          let wTy ← inferType wbVals[j]!.val
          if ← safeDefEq wTy expectedTy then
            usedWb := usedWb.set! j true
            matchedInst? := some wbVals[j]!.val
      match matchedInst? with
      | some iv =>
        substFrom := substFrom.push fv
        substTo := substTo.push iv
      | none =>
        match ← withoutModifyingState (tryCatchRuntimeEx (trySynthInstance expectedTy) (fun _ => pure .none)) with
        | .some iv =>
          substFrom := substFrom.push fv
          substTo := substTo.push iv
        | _ => return none
    else
      let mut matchedVal? : Option Expr := none
      for j in [0:wbVals.size] do
        if !usedWb[j]! && matchedVal?.isNone && wbVals[j]!.binderInfo != .instImplicit &&
           wbVals[j]!.userName == decl.userName then
          let wTy ← inferType wbVals[j]!.val
          if ← safeDefEq wTy expectedTy then
            usedWb := usedWb.set! j true
            matchedVal? := some wbVals[j]!.val
      if matchedVal?.isNone then
        for j in [0:wbVals.size] do
          if !usedWb[j]! && matchedVal?.isNone && wbVals[j]!.binderInfo != .instImplicit &&
             wbVals[j]!.userName.eraseMacroScopes == decl.userName.eraseMacroScopes then
            let wTy ← inferType wbVals[j]!.val
            if ← safeDefEq wTy expectedTy then
              usedWb := usedWb.set! j true
              matchedVal? := some wbVals[j]!.val
      match matchedVal? with
      | some v =>
        substFrom := substFrom.push fv
        substTo := substTo.push v
      | none => return none
  return some substTo

/-- Verify `cand.pre1 ∧ cand.pre2` and `¬(cand.conc1 ↔ cand.conc2)` at `fullVals`, then build `¬rawConc`. -/
private def verifyAndBuildSharedConcRefute
    (sharedBinders : Array Expr) (pre1 pre2 conc1 conc2 rawConc : Expr)
    (el : DefElimResult) (remVals : Array Expr) (usedSpec : Bool)
    (source extraTag : String) : TermElabM (Option ReconstructedRefutation) := do
  let some (fullVals, assigns, fullWbVals, lbl) ← buildFullAssignment sharedBinders el remVals extraTag
    | return none
  let preConj := mkApp2 (Lean.mkConst ``And) pre1 pre2
  let concIff := mkApp2 (Lean.mkConst ``Iff) conc1 conc2
  let preInst := (preConj.replaceFVars sharedBinders fullVals).headBeta
  let notConcInst := (mkApp (Lean.mkConst ``Not) concIff).replaceFVars sharedBinders fullVals |>.headBeta
  -- Verify shared premise holds at the reconstructed assignment
  let some prfPre ← proveClosedPropInKernel preInst | return none
  -- Verify conclusions disagree at the reconstructed assignment
  let some prfNotConc ← proveClosedPropInKernel notConcInst | return none
  -- Use the checked conjunction, or its correct projection, for guarded goals.
  let expectedNeg := mkNot rawConc
  let mut chosen := none
  for g in #[preConj,pre1,pre2] do
    if ← safeDefEq rawConc (← mkForallFVars sharedBinders (← mkArrow g concIff)) then
      let hg ← if g == preConj then pure prfPre else
        mkAppM (if g == pre1 then ``And.left else ``And.right) #[prfPre]
      chosen ← mkNegUniversalProof sharedBinders g concIff true fullVals (← mkAndIntro hg prfNotConc)
      break
  if chosen.isNone then
    chosen ← mkNegUniversalProof sharedBinders (mkConst ``True) concIff false fullVals prfNotConc
  let some (negGoal,prfNegConc) := chosen | return none
  unless ← safeDefEq negGoal expectedNeg do return none
  if !(← verifyInKernel expectedNeg prfNegConc) then
    return none
  return some {
    prfNegComp := prfNegConc
    isPremise := false
    usedSpec := usedSpec
    source := source
    domainTag := "verified_shared"
    wLbl := lbl
    wAssigns := assigns
    wbVals := fullWbVals
  }

/--
P0 (Definitional Witness Reconstruction):
Repairs an off-domain conclusion witness (or evaluates a 0-free-binder definitional goal)
strictly by recovering acyclic definitional binders from `cand.pre1 ∧ cand.pre2` without
searching new values for non-definitional binders.
-/
def tryReconstructConclusionWithDefs (cand : AlignedCandidate) (rawConc : Expr)
    (wbVals : Array WitnessBinderVal) : TermElabM (Option ReconstructedRefutation) := do
  let runCore (binders : Array Expr) (pre1 pre2 conc1 conc2 rawC : Expr) (usedSpec : Bool) :
      TermElabM (Option ReconstructedRefutation) := do
    let preSearch ← if ← safeDefEq pre1 pre2 then pure pre1 else pure (mkApp2 (Lean.mkConst ``And) pre1 pre2)
    let el ← extractAcyclicDefs binders preSearch
    if el.defs.isEmpty then
      return none
    let some remVals ← matchExistingRemVals el.remBinders wbVals | return none
    verifyAndBuildSharedConcRefute binders pre1 pre2 conc1 conc2 rawC el remVals usedSpec
      "reconstructed_conc" "p0_def_reconstruct"
  if let some hit ← runCore cand.sharedBinders cand.pre1 cand.pre2 cand.conc1 cand.conc2 rawConc false then
    return some hit
  -- Optional Level.zero specialization fallback for universe-polymorphic statements
  let packed ← mkForallFVars cand.sharedBinders
    (mkApp2 (Lean.mkConst ``And) (mkApp2 (Lean.mkConst ``And) cand.pre1 cand.pre2)
      (mkApp2 (Lean.mkConst ``Iff) cand.conc1 cand.conc2))
  if (collectLevelParams {} packed).params.isEmpty then
    return none
  let packed0 := groundLevelParamsToZero packed
  if packed0 == packed then
    return none
  let rawConc0 := groundLevelParamsToZero rawConc
  forallBoundedTelescope packed0 (some cand.sharedBinders.size) fun binders0 body0 => do
    if binders0.size != cand.sharedBinders.size || !body0.isAppOfArity ``And 2 then
      return none
    let p0 := body0.getArg! 0
    let c0 := body0.getArg! 1
    if !p0.isAppOfArity ``And 2 || !c0.isAppOfArity ``Iff 2 then
      return none
    runCore binders0 (p0.getArg! 0) (p0.getArg! 1) (c0.getArg! 0) (c0.getArg! 1) rawConc0 true

/-- Search `(remBinders, targetProp)` via frozen Pass 1 and optional Pass 2. -/
private def searchReducedGoal (remBinders : Array Expr) (targetProp : Expr) (enablePass2 : Bool) :
    TermElabM (Option WitnessCert) := do
  if let some w1 ← findSatisfyingWitnessCert remBinders targetProp 0 then
    return some w1
  if enablePass2 then
    if let some w2 ← findSatisfyingWitnessPass2Cert remBinders targetProp 0 then
      return some w2
  return none

/--
P1a (Definitional Premise Re-search):
Uses acyclic definitional elimination on `pre1` (targeting `pre1 ∧ ¬pre2`) and `pre2`
(targeting `pre2 ∧ ¬pre1`) to find kernel-verified premise separations.
-/
def tryDomainResearchPremise (cand : AlignedCandidate) (rawPre : Expr) (enablePass2 : Bool) :
    TermElabM (Option ReconstructedRefutation) := do
  let runDir (binders : Array Expr) (pre1 pre2 rawP : Expr) (holdLeft usedSpec : Bool) :
      TermElabM (Option ReconstructedRefutation) := do
    let holdPre := if holdLeft then pre1 else pre2
    let failPre := if holdLeft then pre2 else pre1
    let el ← extractAcyclicDefs binders holdPre
    if el.defs.isEmpty then
      return none
    let defBinders := el.defs.map (·.binder)
    let defVals := el.defs.map (·.value)
    let notFailSubst := (mkApp (Lean.mkConst ``Not) failPre).replaceFVars defBinders defVals |>.headBeta
    let targetProp :=
      if el.remAtoms.isEmpty then notFailSubst
      else mkApp2 (Lean.mkConst ``And) (mkAndArrayRec el.remAtoms) notFailSubst
    let some w ← searchReducedGoal el.remBinders targetProp enablePass2 | return none
    let some (fullVals, assigns, fullWbVals, lbl) ← buildFullAssignment binders el w.args "p1_def_premise"
      | return none
    let pre1Inst := (pre1.replaceFVars binders fullVals).headBeta
    let pre2Inst := (pre2.replaceFVars binders fullVals).headBeta
    let holdInst := if holdLeft then pre1Inst else pre2Inst
    let notFailInst := mkApp (Lean.mkConst ``Not) (if holdLeft then pre2Inst else pre1Inst)
    let some prfHold ← proveClosedPropInKernel holdInst | return none
    let some prfNotFail ← proveClosedPropInKernel notFailInst | return none
    let preIffInst := mkApp2 (Lean.mkConst ``Iff) pre1Inst pre2Inst
    let prfNotIff ← withLocalDeclD `_hIff preIffInst fun hIff => do
      let proj ← mkAppM (if holdLeft then ``Iff.mp else ``Iff.mpr) #[hIff, prfHold]
      mkLambdaFVars #[hIff] (mkApp prfNotFail proj)
    let preIff := mkApp2 (Lean.mkConst ``Iff) pre1 pre2
    let some (negGoal, prfNegPre) ← mkNegUniversalProof binders (Lean.mkConst ``True) preIff false fullVals prfNotIff
      | return none
    let expectedNeg := mkApp (Lean.mkConst ``Not) rawP
    if !(← safeDefEq negGoal expectedNeg) then
      return none
    if !(← verifyInKernel expectedNeg prfNegPre) then
      return none
    return some {
      prfNegComp := prfNegPre
      isPremise := true
      usedSpec := usedSpec
      source := "domain_research_pre"
      domainTag := "premise_separation"
      wLbl := lbl
      wAssigns := assigns
      wbVals := fullWbVals
    }
  if let some hit ← runDir cand.sharedBinders cand.pre1 cand.pre2 rawPre true false then
    return some hit
  if let some hit ← runDir cand.sharedBinders cand.pre1 cand.pre2 rawPre false false then
    return some hit
  return none

/--
P1b (Domain-Constrained Conclusion Search on `G_π`):
Searches `∀ x⃗, (pre1 ∧ pre2) → (conc1 ↔ conc2)` after acyclic definitional premise elimination,
then verifies the reconstructed witness end-to-end in Lean's kernel against `pre1 ∧ pre2` and
`¬(conc1 ↔ conc2)` and lifts to `¬rawConc` (without altering `R` or `R ↔ T`).
-/
def tryDomainResearchConclusion (cand : AlignedCandidate) (rawConc : Expr)
    (enablePass2 : Bool) (requireDefs : Bool := false) :
    TermElabM (Option ReconstructedRefutation) := do
  let runCore (binders : Array Expr) (pre1 pre2 conc1 conc2 rawC : Expr) (usedSpec : Bool) :
      TermElabM (Option ReconstructedRefutation) := do
    let preSearch ← if ← safeDefEq pre1 pre2 then pure pre1 else pure (mkApp2 (Lean.mkConst ``And) pre1 pre2)
    let el ← extractAcyclicDefs binders preSearch
    if requireDefs && el.defs.isEmpty then
      return none
    let defBinders := el.defs.map (·.binder)
    let defVals := el.defs.map (·.value)
    let notConcSubst :=
      (mkApp (Lean.mkConst ``Not) (mkApp2 (Lean.mkConst ``Iff) conc1 conc2)).replaceFVars defBinders defVals |>.headBeta
    let targetProp :=
      if el.remAtoms.isEmpty then notConcSubst
      else mkApp2 (Lean.mkConst ``And) (mkAndArrayRec el.remAtoms) notConcSubst
    let some w ← searchReducedGoal el.remBinders targetProp enablePass2 | return none
    let tag := if el.defs.isEmpty then "p1_domain_search" else "p1_def_domain_search"
    verifyAndBuildSharedConcRefute binders pre1 pre2 conc1 conc2 rawC el w.args usedSpec
      "domain_research_conc" tag
  if let some hit ← runCore cand.sharedBinders cand.pre1 cand.pre2 cand.conc1 cand.conc2 rawConc false then
    return some hit
  let packed ← mkForallFVars cand.sharedBinders
    (mkApp2 (Lean.mkConst ``And) (mkApp2 (Lean.mkConst ``And) cand.pre1 cand.pre2)
      (mkApp2 (Lean.mkConst ``Iff) cand.conc1 cand.conc2))
  if (collectLevelParams {} packed).params.isEmpty then
    return none
  let packed0 := groundLevelParamsToZero packed
  if packed0 == packed then
    return none
  let rawConc0 := groundLevelParamsToZero rawConc
  forallBoundedTelescope packed0 (some cand.sharedBinders.size) fun binders0 body0 => do
    if binders0.size != cand.sharedBinders.size || !body0.isAppOfArity ``And 2 then
      return none
    let p0 := body0.getArg! 0
    let c0 := body0.getArg! 1
    if !p0.isAppOfArity ``And 2 || !c0.isAppOfArity ``Iff 2 then
      return none
    runCore binders0 (p0.getArg! 0) (p0.getArg! 1) (c0.getArg! 0) (c0.getArg! 1) rawConc0 true

end LeanStatDiff
