import LeanStatDiff.Residual.Domain
import LeanStatDiff.Residual.Exact
import LeanStatDiff.Residual.Solve

namespace LeanStatDiff

open Lean Meta Elab Tactic Term

/-- Restrict `LocalContext` and `LocalInstances` to `binders` and their transitive dependencies (excludes `hypVars`). -/
private def withBindersOnlyLCtx {α : Type} (binders : Array Expr) (act : TermElabM α) :
    TermElabM α := do
  let lctx ← getLCtx
  let mut needed : Std.HashSet FVarId := {}
  for fv in binders do
    needed := needed.insert fv.fvarId!
  let decls := lctx.foldl (init := #[]) fun acc d => acc.push d
  let mut i := decls.size
  while i > 0 do
    i := i - 1
    let d := decls[i]!
    if needed.contains d.fvarId then
      for j in [0:i] do
        let prev := decls[j]!
        if d.type.containsFVar prev.fvarId then
          needed := needed.insert prev.fvarId
        if let some v := d.value? then
          if v.containsFVar prev.fvarId then
            needed := needed.insert prev.fvarId
  let mut cleanLCtx : LocalContext := {}
  for d in decls do
    if needed.contains d.fvarId then
      cleanLCtx := cleanLCtx.addDecl d
  let cleanInsts := (← getLocalInstances).filter fun li => needed.contains li.fvar.fvarId!
  withLCtx cleanLCtx cleanInsts act

/-- Collect leading non-dependent propositional premises (`none` if none or if any proof term is depended upon). -/
private def collectLeadingNonDepPropPremises (e : Expr) : TermElabM (Option (Array Expr × Expr)) := do
  let mut cur := e
  let mut atoms : Array Expr := #[]
  let mut sawPropArrow := false
  while cur.isForall do
    let dom := cur.bindingDomain!
    if !(← safeTryBool (isProp dom)) then
      break
    if cur.bindingBody!.hasLooseBVars then
      return none
    sawPropArrow := true
    atoms := atoms ++ flattenAnd dom
    cur := cur.bindingBody!
  if !sawPropArrow then
    return none
  if atoms.isEmpty then
    atoms := #[Lean.mkConst ``True]
  return some (atoms, cur)

/--
If `rExpr` is a quantified biconditional `∀ binders, LHS ↔ RHS`, export standalone Lean theorem declarations
`(theorem res_lhs : ∀ binders, LHS := sorry, theorem res_rhs : ∀ binders, RHS := sorry)` for external `BEq+`.
-/
private def extractBeqTheoremPair? (rExpr : Expr) : MetaM (Option (String × String)) := do
  forallTelescope rExpr fun fvars body => do
    if !body.isAppOfArity ``Iff 2 then
      return none
    let lhsFull ← mkForallFVars fvars (body.getArg! 0)
    let rhsFull ← mkForallFVars fvars (body.getArg! 1)
    let lhsStr := toString (← ppExpr lhsFull)
    let rhsStr := toString (← ppExpr rhsFull)
    return some (s!"theorem res_lhs : {lhsStr} := sorry", s!"theorem res_rhs : {rhsStr} := sorry")

/-! ## Exact Alignment-Level Residual Simplification -/

private def proveAndRearrange (orig reordered : Expr) : TermElabM (Option Expr) := do
  tryProveWithTacticExpr (mkIffExpr orig reordered) (← `(tactic| tauto)) (8000 * 1000)

/-- Match atomic conjuncts of `p` and `q` in current `LocalContext` and cancel matched prefix via `res_cancel_shared_and`. -/
private def cancelSharedConjunctsLocal (p q : Expr)
    (known? : Option (Bool × Expr) := none) :
    TermElabM (Option (Expr × Expr × Array RuleId)) := do
  let cs1 := flattenAnd p
  let cs2 := flattenAnd q
  if cs1.size <= 1 && cs2.size <= 1 then
    return none
  let mut used2 := Array.replicate cs2.size false
  let mut matched1 : Array Expr := #[]
  let mut matched2 : Array Expr := #[]
  let mut matchedPrfs : Array Expr := #[]
  let mut rem1 : Array Expr := #[]
  for a1 in cs1 do
    let mut hit? : Option (Nat × Expr) := none
    for j in [0:cs2.size] do
      if !used2[j]! && hit?.isNone then
        if let some prf ← tryProveIff a1 cs2[j]! false then
          hit? := some (j, prf)
    match hit? with
    | some (j, prf) =>
      used2 := used2.set! j true
      matched1 := matched1.push a1
      matched2 := matched2.push cs2[j]!
      matchedPrfs := matchedPrfs.push prf
    | none =>
      rem1 := rem1.push a1
  if matched1.isEmpty then
    return none
  let mut rem2 : Array Expr := #[]
  for j in [0:cs2.size] do
    if !used2[j]! then
      rem2 := rem2.push cs2[j]!
  if rem1.isEmpty && rem2.isEmpty then
    return none
  safeTry do
    let shared1 := mkAndArray matched1
    let shared2 := mkAndArray matched2
    let rest1 := mkAndArray rem1
    let rest2 := mkAndArray rem2
    let tgt1 := mkAndExpr shared1 rest1
    let tgt2 := mkAndExpr shared2 rest2
    let some hSplit1 ← proveAndRearrange p tgt1 | return none
    let some hSplit2 ← proveAndRearrange q tgt2 | return none
    let k := matchedPrfs.size
    let mut hShared := matchedPrfs[k - 1]!
    let mut idx := k - 1
    while idx > 0 do
      idx := idx - 1
      hShared ← mkAppM ``res_and_congr #[matchedPrfs[idx]!, hShared]
    let hRearr ← mkAppM ``iff_congr #[hSplit1, hSplit2]
    let hCancel ← mkAppM ``res_cancel_shared_and #[shared1, shared2, rest1, rest2, hShared]
    let rawRest := mkIffExpr rest1 rest2
    let mut innerRest := rawRest
    let mut totalIff ← mkIffTrans hRearr hCancel
    let mut ops : Array RuleId :=
      if matched1.any (fun e => !e.isConstOf ``True) then #[.rCancelSharedConjunct]
      else #[.rUnitNorm]
    if rem1.isEmpty then
      let hU ← mkAppM ``res_true_iff_eqv #[rest2]
      let hLift ← mkAppM ``res_contract_to_imp_iff #[shared1, shared1, rawRest, rest2, mkApp (Lean.mkConst ``Iff.refl) shared1, hU]
      totalIff ← mkIffTrans totalIff hLift
      innerRest := rest2
      ops := ops.push .rUnitNorm
    else if rem2.isEmpty then
      let hU ← mkAppM ``res_iff_true_eqv #[rest1]
      let hLift ← mkAppM ``res_contract_to_imp_iff #[shared1, shared1, rawRest, rest1, mkApp (Lean.mkConst ``Iff.refl) shared1, hU]
      totalIff ← mkIffTrans totalIff hLift
      innerRest := rest1
      ops := ops.push .rUnitNorm
    else if let some (rev,proof) := known? then
      let projected ← if rev then
          mkAppM ``res_project_backward #[hSplit1,hSplit2,hShared,proof]
        else mkAppM ``res_project_forward #[hSplit1,hSplit2,proof]
      let keep ← mkAppM (if rev then ``res_keep_under_rev else ``res_keep_under) #[projected]
      totalIff ← mkIffTrans totalIff keep
      innerRest ← if rev then mkArrow rest1 rest2 else mkArrow rest2 rest1
      ops := ops.push .rKeepDirection
    let mut outProp ← mkImpSmart shared1 innerRest
    if shared1.isConstOf ``True then
      let hUnit ← mkAppM ``res_true_imp_iff #[innerRest]
      totalIff ← mkIffTrans totalIff hUnit
      ops := ops.push .rUnitNorm
    else if let some hSharedTrue ← tryProveLocalGoal shared1 false then
      let hDrop ← mkAppM ``res_imp_of_true_ante #[shared1, innerRest, hSharedTrue]
      totalIff ← mkIffTrans totalIff hDrop
      outProp := innerRest
      ops := ops.push .rDropProvableGuard
    let origSize := resAstSize (mkIffExpr p q)
    let newSize := resAstSize outProp
    if newSize < origSize && (← verifySubgoalProof (mkIffExpr (mkIffExpr p q) outProp) totalIff) then
      return some (outProp, totalIff, ops)
    return none

/-- Shared exact binder-peeling step (collapse `True`, drop unused `[Nonempty α]`, or drop witnessed guard). -/
private def peelSingleBinderExact (x innerOrig innerSim innerIff : Expr) (ops : Array RuleId) :
    TermElabM (Expr × Expr × Expr × Array RuleId) := do
  let origPred ← mkLambdaFVars #[x] innerOrig
  let simPred ← mkLambdaFVars #[x] innerSim
  let innerIffLam ← mkLambdaFVars #[x] innerIff
  let origClosed ← mkForallFVars #[x] innerOrig
  let simClosed ← mkForallFVars #[x] innerSim
  let liftStep ← mkAppM ``res_forall_congr #[origPred, simPred, innerIffLam]
  if innerSim.isConstOf ``True then
    let xTy ← instantiateMVars (← inferType x)
    let dropStep ← mkAppOptM ``res_forall_true #[some xTy]
    let total ← mkIffTrans liftStep dropStep
    return (origClosed, Lean.mkConst ``True, total, ops.push .rUnitNorm)
  if !innerSim.containsFVar x.fvarId! then
    let xTy ← instantiateMVars (← inferType x)
    if let .some nonemp ← withoutModifyingState (trySynthInstance (← mkAppM ``Nonempty #[xTy])) then
      let dropStep ← mkAppOptM ``res_drop_unused_forall #[some xTy, some nonemp, some innerSim]
      let total ← mkIffTrans liftStep dropStep
      if ← closesOverPrefix x #[innerSim,total] then
        return (origClosed, innerSim, total, ops.push .rDropUnusedNonemptyBinder)
  if innerSim.isForall && !innerSim.bindingBody!.hasLooseBVars then
    let guard := innerSim.bindingDomain!
    let body := innerSim.bindingBody!
    if (← safeTryBool (isProp guard)) && !body.containsFVar x.fvarId! then
      if let some w ← safeTry (findSatisfyingWitnessCert #[x] guard 1) then
        if let [w0] := w.args.toList then
          let dropGuard? ← safeTry do
            let xTy ← instantiateMVars (← inferType x)
            let qPred ← mkLambdaFVars #[x] guard
            let step ← mkAppOptM ``res_drop_inhabited_guard #[some xTy, some qPred, some body, some w0, some w.proofTerm]
            let tot ← mkIffTrans liftStep step
            unless ← closesOverPrefix x #[body,tot] do return none
            if ← verifySubgoalProof (mkIffExpr origClosed body) tot then
              return some tot
            return none
          if let some tot := dropGuard? then
            return (origClosed, body, tot, ops.push .rDropWitnessedGuardBinder)
  return (origClosed, simClosed, liftStep, ops.push .rForallCongr)

/-- Recursively simplify `(∀ binders[idx..], p ↔ q)` -> `(orig, sim, prf : orig ↔ sim, ops)` preserving exactness. -/
private partial def peelAndSimplifyForallExact (binders : Array Expr) (idx : Nat) (p q : Expr)
    (known? : Option (Bool × Expr) := none) :
    TermElabM (Expr × Expr × Expr × Array RuleId) := do
  if _h : idx >= binders.size then
    let origBody := mkIffExpr p q
    if let some prfTrue ← tryProveIff p q false then
      let prfEqv ← mkAppM ``res_true_iff_of_true #[origBody, prfTrue]
      let rule : RuleId := if p.isConstOf ``True && q.isConstOf ``True then .rUnitNorm else .rCancelEquivComponent
      return (origBody, Lean.mkConst ``True, prfEqv, #[rule])
    if let some (simBody, simIff, ops) ← cancelSharedConjunctsLocal p q known? then
      return (origBody, simBody, simIff, ops)
    if let some (rev,proof) := known? then
      let keep ← mkAppM (if rev then ``res_keep_forward else ``res_keep_converse) #[proof]
      let other ← if rev then mkArrow p q else mkArrow q p
      return (origBody,other,keep,#[.rKeepDirection])
    return (origBody, origBody, mkApp (Lean.mkConst ``Iff.refl) origBody, #[])
  else
    let x := binders[idx]!
    let (innerOrig, innerSim, innerIff, ops) ← peelAndSimplifyForallExact binders (idx + 1) p q known?
    peelSingleBinderExact x innerOrig innerSim innerIff ops

private def simplifyUniversallyQuantifiedIff (binders : Array Expr) (p q : Expr)
    (known? : Option (Bool × Expr) := none) :
    TermElabM (Expr × Expr × Array RuleId) := do
  let fullGoal ← mkForallFVars binders (mkIffExpr p q)
  if let some prfTrue ← tryProveLocalGoal fullGoal false then
    let prfEqv ← mkAppM ``res_true_iff_of_true #[fullGoal, prfTrue]
    let rule : RuleId := if p.isConstOf ``True && q.isConstOf ``True then .rUnitNorm else .rCancelEquivComponent
    return (Lean.mkConst ``True, prfEqv, #[rule])
  let (origClosed, simClosed, prfIff, ops) ← peelAndSimplifyForallExact binders 0 p q known?
  if ← safeDefEq origClosed fullGoal then
    return (simClosed, prfIff, ops)
  return (fullGoal, mkApp (Lean.mkConst ``Iff.refl) fullGoal, #[])

/-- Construct proof of `c1Form ↔ c2Form` from `(preIff : ∀ xs, pre1 ↔ pre2)` and `(concIff : ∀ xs, conc1 ↔ conc2)`. -/
private def buildContractBranchToCanonIff (cand : AlignedCandidate) (branchExpr : Expr) :
    TermElabM (Option Expr) := do
  safeTry do
    withLocalDeclD `_hBr branchExpr fun hBr => do
      let hPreAll ← mkAppM ``And.left #[hBr]
      let hConcAll ← mkAppM ``And.right #[hBr]
      let hPreAtX := mkAppN hPreAll cand.sharedBinders
      let hConcAtX := mkAppN hConcAll cand.sharedBinders
      let mp ← withLocalDeclD `_hc1 cand.c1Form fun hc1 => do
        withLocalDeclD `_hp2 cand.pre2 fun hp2 => do
          let hp1 ← mkAppM ``Iff.mpr #[hPreAtX, hp2]
          let c1Res := mkAppN hc1 (cand.sharedBinders.push hp1)
          let c2Res ← mkAppM ``Iff.mp #[hConcAtX, c1Res]
          mkLambdaFVars (#[hc1] ++ cand.sharedBinders ++ #[hp2]) c2Res
      let mpr ← withLocalDeclD `_hc2 cand.c2Form fun hc2 => do
        withLocalDeclD `_hp1 cand.pre1 fun hp1 => do
          let hp2 ← mkAppM ``Iff.mp #[hPreAtX, hp1]
          let c2Res := mkAppN hc2 (cand.sharedBinders.push hp2)
          let c1Res ← mkAppM ``Iff.mpr #[hConcAtX, c2Res]
          mkLambdaFVars (#[hc2] ++ cand.sharedBinders ++ #[hp1]) c1Res
      let iffPrf ← mkAppM ``Iff.intro #[mp, mpr]
      return some (← mkLambdaFVars #[hBr] iffPrf)

/-- Construct proof of `Branch → (s1Raw ↔ s2Raw)`. -/
def buildBranchToRawIff (_s1Raw _s2Raw h1Canon h2Canon : Expr) (cand : AlignedCandidate)
    (branchExpr : Expr) : TermElabM (Option Expr) := do
  let (some h1Decomp, some h2Decomp) := (cand.s1IffC1?, cand.s2IffC2?) | return none
  let some brToCanon ← buildContractBranchToCanonIff cand branchExpr | return none
  safeTry do
    let s1ToC1 ← mkIffTrans h1Canon h1Decomp
    let s2ToC2 ← mkIffTrans h2Canon h2Decomp
    withLocalDeclD `_hBr branchExpr fun hBr => do
      let c1ToC2 := mkApp brToCanon hBr
      let tailIff ← mkIffTrans c1ToC2 (← mkIffSymm s2ToC2)
      let rawPrf ← mkIffTrans s1ToC1 tailIff
      return some (← mkLambdaFVars #[hBr] rawPrf)

theorem res_false_of_neg {A : Prop} (h : ¬ A) : A ↔ False :=
  ⟨h, False.elim⟩

/-- A fully refuted family has a proof of ¬target. A True branch discharges the
    disjunction even if the other branches are unresolved. -/
def terminalOr? (items : Array ExactBranchData) : MetaM (Option (Expr × Expr × Expr)) := do
  if items.isEmpty then return none
  if items.all (·.refutePrf?.isSome) then
    let (target, neg) ← mkOrElimArray (items.map fun x => (x.rawBranch,x.refutePrf?.get!)) (mkConst ``False)
    let equiv ← mkAppM ``res_false_of_neg #[neg]
    return some (target,mkConst ``False,equiv)
  unless items.any (fun x => x.rBranch.isConstOf ``True && x.refutePrf?.isNone) do return none
  let mut goal := items.back!.rawBranch
  let mut proof : Option Expr := none
  for j in [0:items.size] do
    let x := items[items.size-1-j]!
    let hit := x.rBranch.isConstOf ``True && x.refutePrf?.isNone
    if hit then
      let h ← mkAppM ``Iff.mpr #[x.brEqv,mkConst ``True.intro]
      proof ← if j == 0 then pure (some h)
        else some <$> mkAppOptM ``Or.inl #[some x.rawBranch,some goal,some h]
    else if let some h := proof then
      proof := some (← mkAppOptM ``Or.inr #[some x.rawBranch,some goal,some h])
    if j > 0 then goal := mkOrExpr x.rawBranch goal
  let some h := proof | return none
  return some (goal,mkConst ``True,← mkAppM ``res_true_iff_of_true #[goal,h])

private partial def assemblePrunedOr (items : Array ExactBranchData) (allSurvivors : Array ExactBranchData) :
    MetaM (Expr × Expr × Expr) := do
  if let some t ← terminalOr? items then return t
  if _h : items.size = 1 then
    let b := items[0]!
    return (b.rawBranch, b.rBranch, b.brEqv)
  let head := items[0]!
  let tail := items.extract 1 items.size
  let headAlive := head.refutePrf?.isNone
  let tailHasAlive := tail.any (·.refutePrf?.isNone)
  if !headAlive && tailHasAlive then
    let negH := head.refutePrf?.get!
    let (origTail, simTail, tailEqv) ← assemblePrunedOr tail allSurvivors
    let step1 ← mkAppM ``res_or_elim_left #[head.rawBranch, origTail, negH]
    let total ← mkIffTrans step1 tailEqv
    return (mkOrExpr head.rawBranch origTail, simTail, total)
  else if headAlive && !tailHasAlive then
    let rec buildNegTail (sub : Array ExactBranchData) : MetaM (Option (Expr × Expr)) := do
      if sub.size == 1 then
        let it := sub[0]!
        return it.refutePrf?.map fun p => (it.rawBranch, p)
      let it0 := sub[0]!
      let some p0 := it0.refutePrf? | return none
      let some (tRest, pRest) ← buildNegTail (sub.extract 1 sub.size) | return none
      let disj := mkOrExpr it0.rawBranch tRest
      let pDisj ← withLocalDeclD `_hDead disj fun hDead => do
        let term ← mkAppOptM ``Or.elim #[some it0.rawBranch, some tRest, some (Lean.mkConst ``False), some hDead, some p0, some pRest]
        mkLambdaFVars #[hDead] term
      return some (disj, pDisj)
    let origTail :=
      if tail.size == 1 then tail[0]!.rawBranch
      else (tail.extract 0 (tail.size - 1)).foldr (fun x acc => mkOrExpr x.rawBranch acc) tail[tail.size - 1]!.rawBranch
    if let some (disjBuilt, pNegTail) ← buildNegTail tail then
      if ← safeDefEq disjBuilt origTail then
        let step1 ← mkAppM ``res_or_elim_right #[head.rawBranch, origTail, pNegTail]
        let total ← mkIffTrans step1 head.brEqv
        return (mkOrExpr head.rawBranch origTail, head.rBranch, total)
    let (origT, simT, tEqv) ← assemblePrunedOr tail allSurvivors
    let total ← mkAppM ``res_or_congr #[head.brEqv, tEqv]
    return (mkOrExpr head.rawBranch origT, mkOrExpr head.rBranch simT, total)
  else
    let (origTail, simTail, tailEqv) ← assemblePrunedOr tail allSurvivors
    let total ← mkAppM ``res_or_congr #[head.brEqv, tailEqv]
    return (mkOrExpr head.rawBranch origTail, mkOrExpr head.rBranch simTail, total)

/-- Shared finalizer for `buildExactContractResidual` and `buildExactLogicalResidual`. -/
private def finalizeExactResidual (targetKind : ResidualTargetKind) (s1Raw s2Raw : Expr)
    (cleanDatas : Array ExactBranchData) (targetExpr targetToRaw rExpr targetIffR : Expr)
    (sizeCap rawSz : Nat) (exactCertKind suffCertKind : String)
    (cfg : GenerationOptions := {}) (frame? : Option Domain.Frame := none) :
    TermElabM (Option (ResidualReduction × Expr × Expr)) := do
  let mut ops : Array RuleId := #[]
  let deadCount := cleanDatas.filter (·.refutePrf?.isSome) |>.size
  if deadCount > 0 then
    ops := ops.push .rPruneRefutedDisjunct
  for b in cleanDatas do
    if b.refutePrf?.isNone then
      ops := ops ++ b.ops

  let rSize := resAstSize rExpr
  if !allExactRules ops || (frame?.isNone &&
      ((!hasEliminationRule ops && !rExpr.isConstOf ``True) || rSize >= sizeCap)) then
    return none

  let rawIff := mkIffExpr s1Raw s2Raw
  let exactGoal := mkIffExpr rExpr targetExpr
  let exactPrf ← mkIffSymm targetIffR
  let some exactCert ← mkKernelCert exactCertKind exactGoal exactPrf | return none
  let suffGoal ← mkArrow rExpr rawIff
  let suffPrf ← withLocalDeclD `_hR rExpr fun hR => do
    let hT ← mkAppM ``Iff.mp #[exactPrf, hR]
    mkLambdaFVars #[hR] (mkApp targetToRaw hT)
  let some suffCert ← mkKernelCert suffCertKind suffGoal suffPrf | return none
  if let some id := cfg.traceId? then
    let mut d := Json.mkObj [("id",toJson id),("ast",toJson rSize),("size_cap",toJson sizeCap),
      ("exact",toJson exactCert.axioms),("suff",toJson suffCert.axioms),("ops",toJson (traceToCodes ops))]
    if let some f := frame? then
      let layout := Domain.report f (cfg.domain.getD .full) cleanDatas rSize rawSz f.links
      d := d.setObjVal! "domain" (toJson layout)
    IO.println s!"@@GEN {d.compress}"
    (← IO.getStdout).flush
  let enablePass2Res ← pass2EntryEnabled "LEANDIFF_PASS2_RESIDUAL" true
  let enableRecRes ← pass2EntryEnabled "LEANDIFF_RESIDUAL_RECURSIVE" true
  let enableRawFb ← pass2EntryEnabled "LEANDIFF_RESIDUAL_RAW_FALLBACK" false
  let enableDefRec ← pass2EntryEnabled "LEANDIFF_DEF_RECONSTRUCT" true
  let enableDomRes ← pass2EntryEnabled "LEANDIFF_DOMAIN_RESEARCH" true
  let mut proved : Option KernelCert := none
  if rExpr.isConstOf ``True then
    proved ← mkKernelCert "exact_true_branch" targetExpr (← mkAppM ``Iff.mp #[exactPrf,mkConst ``True.intro])
    if proved.isNone then throwError "failed inject True disjunct"
  if let some f := frame? then
    if proved.isNone then
      if let some ap := (f.links.find? (·.certKind == "proved_A")).bind (·.proofExpr) then
        proved := some (← Domain.certify "positive_from_A" f.b (mkApp f.ab ap))
    -- Solve components of the same alignment and inject the result, without
    -- joining evidence from different permutations.
    if proved.isNone && !cfg.generateOnly && !rExpr.isConstOf ``False then
      let mut successes := #[]
      for row in cleanDatas do
        let pr ← safeTry do
          if row.refutePrf?.isSome || row.saved?.isSome then return none
          let some hp ← tryProveLocalGoal row.rPreExpr?.get! | return none
          let some hk ← tryProveLocalGoal row.rConcExpr?.get! | return none
          let ph ← mkAppM ``Iff.mpr #[row.hPreEqv?.get!,hp]
          let pk ← mkAppM ``Iff.mpr #[row.hConcEqv?.get!,hk]
          return some (← mkAndIntro ph pk)
        successes := successes.push pr
        if pr.isSome then break
      if successes.any (·.isSome) then
        let hits := successes ++ Array.replicate (cleanDatas.size-successes.size) none
        if let some hi ← Domain.inject? (cleanDatas.map (·.rawBranch)) hits then
          let h ← mkAppM ``Iff.mpr #[f.bi,hi]
          proved := some (← Domain.certify "positive_components" f.b h)
  let solve : TermElabM RefutationResult := do
    if proved.isSome || cfg.generateOnly then return {}
    if cleanDatas.all (·.refutePrf?.isSome) then
      let h ← withLocalDeclD `_t targetExpr fun t => do
        mkLambdaFVars #[t] (← mkAppM ``Iff.mp #[targetIffR,t])
      let some kc ← mkKernelCert "exact_all_branches" (mkNot targetExpr) h
        | throwError "failed all-dead assembly"
      let reasons := cleanDatas.map fun x => x.pruneReason?.getD "pruned_logical"
      let sep := summarizeSeparation <| reasons.map fun tag =>
        if tag == "pruned_premise" || tag == "evidence_premise" then .premise else if tag == "pruned_conclusion_in_domain" || tag == "evidence_shared" then .sharedConclusion else .disjunctive
      let assignments := cleanDatas.flatMap (·.pruneAssignments)
      let trace : NegativeTrace := {
        refutedTarget := true, inDomainSepStatus := some sep,
        winningPath := reasons, liftKind := some "or_elim",
        concreteWitness? := if cleanDatas.all (fun x => x.pruneComplete && !x.pruneAssignments.isEmpty) then some assignments else none}
      return { trace, cert := some kc, assignments, details := reasons, check := some sep.toCode }
    if let some f := frame? then
      if enableRecRes then
        let neg ← certifyExactContractRefutationRecursive cleanDatas f.internal enablePass2Res enableRawFb enableDefRec enableDomRes cfg
        let some kc := neg.cert | return neg
        let some h := kc.proofExpr | throwError "missing negative proof"
        let ground (x : Expr) := if neg.trace.universeSpecialized then groundLevelParamsToZero x else x
        let hb ← withLocalDeclD `hb (ground f.b) fun hb => do
          mkLambdaFVars #[hb] (mkApp h (← mkAppM ``Iff.mp #[ground f.bi,hb]))
        let carried ← Domain.certify kc.certKind (mkNot (ground f.b)) hb
        return {neg with cert := some carried}
    if targetKind == .contract && enableRecRes then
      return ← certifyExactContractRefutationRecursive cleanDatas targetExpr enablePass2Res enableRawFb enableDefRec enableDomRes cfg
    let (_,wit,assigns,wbVals,some kc) ← certifyExactRefutation rExpr targetExpr exactPrf enablePass2Res
      | return {}
    let dom ← if targetKind == .contract then isContractRefutationInDomain cleanDatas wbVals else pure true
    let sep := if dom then SeparationStatus.disjunctive else .unverified
    let trace : NegativeTrace := {
      refutedTarget := true, inDomainSepStatus := some sep
      concreteWitness? := if assigns.isEmpty || frame?.isSome then none else some assigns
      universeSpecialized := kc.theoremExpr.any (fun n => n != mkNot targetExpr && n == groundLevelParamsToZero (mkNot targetExpr))
      winningPath := #["residual_monolithic"], liftKind := some "residual_iff" }
    return {trace, cert := some kc, check := some sep.toCode, label := wit, assignments := assigns}
  let ts ← IO.monoMsNow
  let result ← solve
  let elapsed := (← IO.monoMsNow) - ts
  cfg.record fun t => {t with searchMs := elapsed}
  let beqPair? ← extractBeqTheoremPair? rExpr
  let mut links := #[]
  let mut domainReport := none
  let mut status := ResidualStatus.reduced
  if let some f := frame? then
    links := f.links
    if let some h := proved.bind (·.proofExpr) then
      let l := mkApp f.bl h
      links := links ++ #[← Domain.certify "proved_B" f.b h,← Domain.certify "proved_L" f.logical l,
        ← Domain.certify "proved_E" rawIff (mkApp f.le l)]
    if let some n := result.cert.bind (·.proofExpr) then
      let ground (x : Expr) := if result.trace.universeSpecialized then groundLevelParamsToZero x else x
      let na ← mkAppM ``Domain.contra #[ground f.ab,n]
      links := links ++ #[← Domain.certify "refuted_B" (mkNot (ground f.b)) n,
        ← Domain.certify "refuted_A" (mkNot (ground f.a)) na]
    let d := Domain.report f (cfg.domain.getD .full) cleanDatas rSize rawSz links
    if d.layout == "split_only" then status := .splitOnly
    if d.layout == "unreduced" then status := .unreduced
    domainReport := some d
  let rr : ResidualReduction := {
    status, domainReport, layerCerts := links
    targetKind := some targetKind
    exactness := some .exact
    residualStmt := some (toString (← ppExpr rExpr))
    rawAstNodes := rawSz
    residualAstNodes := some rSize
    alignmentComplete := true
    opsApplied := traceToCodes ops
    sufficiencyCert := some suffCert
    exactTargetCert := some exactCert
    negative := result.trace
    exactProveCert := proved
    refuteStatus := result.trace.inDomainSepStatus.map legacyStatus
    refuteSource := if result.cert.isSome then some (String.intercalate "+" result.trace.winningPath.toList) else none
    domainCheck := result.check
    refuteDetails := result.details
    allBranchesWitnessed := result.trace.concreteWitness?.isSome
    refuteWitness := result.label
    refuteAssignments := result.assignments
    exactRefuteCert := result.cert
    beqLhsStmt := beqPair?.map (·.1)
    beqRhsStmt := beqPair?.map (·.2)
  }
  return some (rr, rExpr, suffPrf)

/-- Complete or orient an aligned biconditional using proofs over its full telescope.
    The remaining implication has exactly the opposite direction to the known one. -/
private def reduceComponent (cfg : GenerationOptions) (e : CandidateEvidence)
    (part : EvidenceComponent) (xs : Array Expr) (l r : Expr) :
    TermElabM (Expr × Expr × Array RuleId) := do
  let key := if part == .premise then "premise" else "conclusion"
  let forward := e.get? part false false
  let backward := e.get? part true false
  let goal ← mkForallFVars xs (mkIffExpr l r)
  if let (some f,some g) := (forward,backward) then
    let both ← mkAppM ``Iff.intro #[mkAppN f.proof xs,mkAppN g.proof xs]
    let proof ← mkLambdaFVars xs both
    cfg.record fun t => { t with closed := t.closed.push key }
    return (mkConst ``True, ← mkAppM ``res_true_iff_of_true #[goal,proof], #[.rCancelEquivComponent])
  cfg.record fun t => { t with simplifyCalls := t.simplifyCalls+1 }
  let known? := if cfg.oneWay then
      (forward <|> backward).map fun f => (f.reverse,mkAppN f.proof xs)
    else none
  let result ← simplifyUniversallyQuantifiedIff xs l r known?
  if result.2.2.contains .rKeepDirection then
    unless ← verifyInKernel (mkIffExpr goal result.1) result.2.1 do throwError "direction certificate rejected"
    cfg.record fun t => { t with oneWay := t.oneWay.push key }
  let (p,proof,ops) := result
  let next ← Exact.refineExact cfg p
  if next.ops.isEmpty then return result
  return (next.goal,← mkIffTrans proof next.proof,ops ++ next.ops)

/-- A negated direction separates the corresponding A component. Only premise and
    guarded conclusion directions certify an in-domain separation on their own. -/
private def captureSeparation (e : CandidateEvidence) (c : AlignedCandidate)
    (raw : Expr) (side? : Option String := none) : TermElabM (Option BranchSeparation) := do
  for part in #[EvidenceComponent.premise,.shared,.unconditional] do
    if side?.isSome && part == .unconditional then continue
    for rev in #[false,true] do
      let some f := e.get? part rev true | continue
      let neg ← withLocalDeclD `_branch raw fun h => do
        let proj ← mkAppM (if part == .premise then ``And.left else ``And.right) #[h]
        let atX := mkAppN proj c.sharedBinders
        let dir := if rev then ``Iff.mpr else ``Iff.mp
        let body ← if part == .shared then
            withLocalDeclD `_shared (mkAndExpr c.pre1 c.pre2) fun g => do
              let both ← match side? with
                | none => pure atX
                | some "both" => pure (mkApp atX g)
                | some s => do pure (mkApp atX (← mkAppM (if s == "left" then ``And.left else ``And.right) #[g]))
              mkLambdaFVars #[g] (← mkAppM dir #[both])
          else mkAppM dir #[atX]
        let direction ← mkLambdaFVars c.sharedBinders body
        mkLambdaFVars #[h] (mkApp f.proof direction)
      let ty := mkNot raw
      let goal := if f.specialized then groundLevelParamsToZero ty else ty
      let proof := if f.specialized then groundLevelParamsToZero neg else neg
      if ← verifyInKernel goal proof then return some {proof, fact := f}
      throwError "contract separation did not lift"
  return none


/-- An A-only witness is a hint. The evidence receiver must first check its
    arguments, both actual premises and disagreement at this very point. -/
private def recheckSharedPoint (c : AlignedCandidate) (e : CandidateEvidence) :
    TermElabM CandidateEvidence := do
  for rev in #[false,true] do
    if (e.get? .shared rev true).isSome || (e.get? .shared rev false).isSome then continue
    let some f := e.get? .unconditional rev true | continue
    let some w := f.point? | continue
    let result ← safeTry do
      let joint := mkAndExpr c.pre1 c.pre2
      let raw ← mkForallFVars c.sharedBinders joint
      let vs := w.args.map fun x => (⟨.anonymous,.default,x⟩ : WitnessBinderVal)
      let some atPoint ← pointAt? raw vs f.specialized | return none
      -- A seed is optional. Keep the original replay check for open negation
      -- maps polymorphic and bound the work before the normal P0/P1 search.
      let tac ← `(tactic|
        (repeat' apply And.intro) <;> solve | rfl | decide | exact continuous_neg | exact isOpenMap_neg _ | norm_num | simp | fun_prop)
      let some hg ← tryProveWithTacticExpr atPoint tac (16000*1000) | return none
      unless ← verifyInKernel atPoint hg do return none
      let u ← mkAppM ``And.left #[w.proof]
      let nv ← mkAppM ``And.right #[w.proof]
      let sep ← mkAndIntro (← mkAndIntro hg u) nv
      let goal ← directionType c .shared rev
      let t := if f.specialized then groundLevelParamsToZero goal else goal
      let proof ← withLocalDeclD `d t fun d =>
        mkLambdaFVars #[d] (mkApp nv (mkApp2 (mkAppN d w.args) hg u))
      let fact := {f with component := .shared,goal := mkNot t,proof,point? := some ⟨w.args,sep⟩}
      let v ← validateCandidateEvidence c #[{facts := #[fact]}]
      let some fresh := v.get? .shared rev true | return none
      unless fresh.point?.isSome do return none
      return some {e with facts := e.facts.push fresh}
    if let some v := result then return v
  return e

private def hasBoth (e : CandidateEvidence) (part : EvidenceComponent) : Bool :=
  (e.get? part false false).isSome && (e.get? part true false).isSome

private def cheapPointIff (p q : Expr) (xs : Array Expr) (e : CandidateEvidence)
    (part : EvidenceComponent) (g? : Option Expr := none) : MetaM (Option Expr) := do
  if ← safeDefEq p q then return some (mkApp (mkConst ``Iff.refl) p)
  let (some f,some r) := (e.get? part false false,e.get? part true false) | return none
  let args := if let some g := g? then xs.push g else xs
  return some (← mkAppM ``Iff.intro #[mkAppN f.proof args,mkAppN r.proof args])

private def cheapA (c : AlignedCandidate) (e : CandidateEvidence) : MetaM (Option Expr) := do
  let xs := c.sharedBinders
  let some ph ← cheapPointIff c.pre1 c.pre2 xs e .premise | return none
  let some pk ← cheapPointIff c.conc1 c.conc2 xs e .unconditional | return none
  return some (← mkAndIntro (← mkLambdaFVars xs ph) (← mkLambdaFVars xs pk))

private def guardedComponent (c : AlignedCandidate) (b : Domain.Branch)
    (cfg : GenerationOptions) (e : CandidateEvidence) (isPremise : Bool) :
    TermElabM (Expr × Expr × Array RuleId) := do
  let goal := if isPremise then b.h else b.k
  let same := (goal,mkApp (mkConst ``Iff.refl) goal,#[])
  if cfg.domain == some .raw then return same
  let xs := c.sharedBinders
  let (p,q) := if isPremise then (c.pre1,c.pre2) else (c.conc1,c.conc2)
  if cfg.domain == some .basic then
    if !(← safeDefEq p q) then return same
    let pr := mkApp (mkConst ``Iff.refl) p
    let all ← if isPremise then mkLambdaFVars xs pr
      else withLocalDeclD `g b.guard fun g => mkLambdaFVars (xs.push g) pr
    return (mkConst ``True,← mkAppM ``res_true_iff_of_true #[goal,all],#[.rCancelEquivComponent])
  if isPremise then return ← reduceComponent cfg e .premise xs p q
  -- Full shared evidence is applied to the conjunction, never to a one-sided
  -- premise in isolation. The whole component then vanishes before assembly.
  withLocalDeclD `g b.guard fun g => do
    let args := xs.push g
    let cheap ← if b.side == "both" && hasBoth e .shared then
        cheapPointIff p q xs e .shared (some g)
      else cheapPointIff p q xs e .unconditional
    if let some h := cheap then
      let all ← mkLambdaFVars args h
      cfg.record fun s => {s with closed := s.closed.push (if b.side == "both" then "shared" else "unconditional")}
      return (mkConst ``True,← mkAppM ``res_true_iff_of_true #[goal,all],#[.rCancelEquivComponent])
    cfg.record fun s => {s with simplifyCalls := s.simplifyCalls+1}
    let (r,prf,ops) ← simplifyUniversallyQuantifiedIff args p q
    let t ← Exact.refineExact cfg r
    if t.ops.isEmpty then return (r,prf,ops)
    return (t.goal,← mkIffTrans prf t.proof,ops ++ t.ops)

private def combineDomain (r s hp hq : Expr) (ops : Array RuleId) : MetaM (Expr × Expr × Array RuleId) := do
  let both ← mkAppM ``res_and_congr #[hp,hq]
  if r.isConstOf ``True then return (s,← mkIffTrans both (← mkAppM ``res_true_and_iff #[s]),ops.push .rUnitNorm)
  if s.isConstOf ``True then return (r,← mkIffTrans both (← mkAppM ``res_and_true_iff #[r]),ops.push .rUnitNorm)
  return (mkAndExpr r s,both,ops.push .rAndCongr)

/-- All three profiles expose exactly the same symmetric B. T keeps B intact,
    basic performs only definitional component cancellation after choosing a
    guard, and full uses the validated pool and the gated exact reducer. -/
def buildExactDomainResidual (s1Raw s2Raw h1Canon h2Canon : Expr)
    (cands : Array AlignedCandidate) (allComplete : Bool) (cfg : GenerationOptions) :
    TermElabM (Option (ResidualReduction × Expr × Expr)) := do
  if !allComplete || cands.isEmpty || !cands.all (fun c =>
      c.tcRel == .equivalent && c.s1IffC1?.isSome && c.s2IffC2?.isSome) then return none
  let mode := cfg.domain.getD .full
  let rawIff := mkIffExpr s1Raw s2Raw
  let mut xs := #[]
  let mut rows := #[]
  let mut aProofs := #[]
  let mut aNeg := #[]
  for c in cands do
    let e ← validateCandidateEvidence c cfg.evidence
    let seed? := e.facts.findSome? fun f =>
      if f.negative && f.component == .unconditional then f.point? else none
    let e ← recheckSharedPoint c e
    let b ← Domain.branch c h1Canon h2Canon (mode == .raw || (mode == .full && hasBoth e .shared))
    xs := xs.push b
    aProofs := aProofs.push (← cheapA c e)
    if cfg.auditA then
      if let some s ← captureSeparation e c b.a then
        if !s.fact.specialized then aNeg := aNeg.push (b.a,s.proof)
    let saved? ← captureSeparation e c b.internal (some b.side)
    let mut refutePrf? := none
    let mut pruneReason? := none
    let mut pruneAssignments := #[]
    let mut pruneComplete := false
    if let some s := saved? then
      let tag := savedTag s.fact.component
      cfg.record fun t => {t with negative := t.negative.push tag}
      if mode == .full && !s.fact.specialized then
        refutePrf? := some s.proof
        pruneReason? := some tag
        pruneAssignments := s.fact.assignments
        pruneComplete := s.fact.point?.isSome && !pruneAssignments.isEmpty
    let live := if refutePrf?.isSome then {cfg with rules := #[]} else cfg
    let (p,hp,op) ← withBindersOnlyLCtx c.sharedBinders (guardedComponent c b live e true)
    let (q,hq,oq) ← withBindersOnlyLCtx c.sharedBinders (guardedComponent c b live e false)
    let (r,brEqv,ops) ← combineDomain p q hp hq (op ++ oq)
    let rawToTarget ← withLocalDeclD `h b.internal fun h => do
      let hb ← mkAppM ``Iff.mpr #[b.bi,h]
      mkLambdaFVars #[h] (mkApp b.le (mkApp b.bl hb))
    rows := rows.push ({
      rawBranch := b.internal,rawToTarget,rBranch := r,brEqv,ops,refutePrf?,pruneReason?,
      pruneAssignments,pruneComplete,saved?,cand? := some c,guard? := some b.guard,seed?
      hasPreComponent := !p.isConstOf ``True,hasConcComponent := !q.isConstOf ``True
      rPreExpr? := some p,rConcExpr? := some q,rawPreExpr? := some b.h,rawConcExpr? := some b.k,
      hPreEqv? := some hp,hConcEqv? := some hq } : ExactBranchData)
  let mut frame ← Domain.assemble xs rawIff
  if let some pa ← Domain.inject? (xs.map (·.a)) aProofs then
    let ka ← Domain.certify "proved_A" frame.a pa
    frame := {frame with links := frame.links.push ka}
  if aNeg.size == cands.size then
    let (_,na) ← mkOrElimArray aNeg (mkConst ``False)
    let ka ← Domain.certify "refuted_A" (mkNot frame.a) na
    frame := {frame with links := frame.links.push ka}
  let (inside,r,eqv) ← assemblePrunedOr rows rows
  unless ← safeDefEq inside frame.internal do throwError "misaligned domain assembly"
  let targetIffR ← mkIffTrans frame.bi eqv
  let lift ← withLocalDeclD `hb frame.b fun h => mkLambdaFVars #[h] (mkApp frame.le (mkApp frame.bl h))
  finalizeExactResidual .domain s1Raw s2Raw rows frame.b lift r targetIffR
    (resAstSize frame.one) (resAstSize rawIff) "residual_exact_domain" "residual_suff_exact_domain" cfg (some frame)

/-- Try building an `EXACT` residual against `Target_con` (ACE Def 2.1). -/
def buildExactContractResidual (s1Raw s2Raw h1Canon h2Canon : Expr)
    (cands : Array AlignedCandidate) (allComplete : Bool) (sizeCap rawSz : Nat)
    (cfg : GenerationOptions := {}) :
    TermElabM (Option (ResidualReduction × Expr × Expr)) := do
  if !allComplete || cands.isEmpty then
    return none
  if !cands.all (fun c => c.tcRel == .equivalent && c.s1IffC1?.isSome && c.s2IffC2?.isSome) then
    return none

  let rawIff := mkIffExpr s1Raw s2Raw
  let mut branchDatas : Array ExactBranchData := #[]

  for cand in cands do
    let preIff ← mkForallFVars cand.sharedBinders (mkIffExpr cand.pre1 cand.pre2)
    let concIff ← mkForallFVars cand.sharedBinders (mkIffExpr cand.conc1 cand.conc2)
    let rawBr := mkAndExpr preIff concIff
    let some rawToTarget ← buildBranchToRawIff s1Raw s2Raw h1Canon h2Canon cand rawBr | return none

    let e ← validateCandidateEvidence cand cfg.evidence
    let saved? ← captureSeparation e cand rawBr
    let mut refutePrf? : Option Expr := none
    let mut pruneReason? : Option String := none
    let mut pruneAssignments : Array BindingAssignment := #[]
    let mut pruneComplete := false
    if let some hit := saved? then
      let part := hit.fact.component
      cfg.record fun t => {t with negative := t.negative.push (savedTag part)}
      if !hit.fact.specialized && part != .unconditional then
        refutePrf? := some hit.proof
        pruneAssignments := hit.fact.assignments
        pruneComplete := hit.fact.point?.isSome && !pruneAssignments.isEmpty
        pruneReason? := some (savedTag part)
    if refutePrf?.isNone && cands.size > 1 && cands.size <= 8 then
      -- Premise-component (`preIff`) refutation is explicitly exempt from `pre1 ∧ pre2` verification
      -- because any witness separating `Pre₁ ↔ Pre₂` falsifies `Pre₁ ∧ Pre₂`.
      if let some (_, asign, preVals, negPre) ← tryRefuteStatementCertDetailed preIff then
        let prfNegBr ← withLocalDeclD `_hBr rawBr fun hBr => do
          let hL ← mkAppM ``And.left #[hBr]
          mkLambdaFVars #[hBr] (mkApp negPre hL)
        if ← verifySubgoalProof (mkApp (Lean.mkConst ``Not) rawBr) prfNegBr then
          refutePrf? := some prfNegBr
          pruneReason? := some "pruned_premise"
          pruneAssignments := asign
          pruneComplete := preVals.size == cand.sharedBinders.size
      if refutePrf?.isNone then
        -- Conclusion-component (`concIff`) pruning requires the existing witness to satisfy `cand.pre1 ∧ cand.pre2`.
        if let some (_, asign, concWbVals, negConc) ← tryRefuteStatementCertDetailed concIff then
          if ← verifyWitnessSatisfiesCandPre cand concWbVals then
            let prfNegBr ← withLocalDeclD `_hBr rawBr fun hBr => do
              let hR ← mkAppM ``And.right #[hBr]
              mkLambdaFVars #[hBr] (mkApp negConc hR)
            if ← verifySubgoalProof (mkApp (Lean.mkConst ``Not) rawBr) prfNegBr then
              refutePrf? := some prfNegBr
              pruneReason? := some "pruned_conclusion_in_domain"
              pruneAssignments := asign
              pruneComplete := concWbVals.size == cand.sharedBinders.size

    let live := if refutePrf?.isSome then {cfg with rules := #[]} else cfg
    let (rPre, hPreEqv, opsPre) ← withBindersOnlyLCtx cand.sharedBinders
      (reduceComponent live e .premise cand.sharedBinders cand.pre1 cand.pre2)
    let (rConc, hConcEqv, opsConc) ← withBindersOnlyLCtx cand.sharedBinders
      (reduceComponent live e .unconditional cand.sharedBinders cand.conc1 cand.conc2)
    let (rBr, brEqv, opsBr) ← do
      let hComb ← mkAppM ``res_and_congr #[hPreEqv, hConcEqv]
      if rPre.isConstOf ``True && rConc.isConstOf ``True then
        let hDrop ← mkAppM ``res_true_and_iff #[Lean.mkConst ``True]
        pure (Lean.mkConst ``True, ← mkIffTrans hComb hDrop, (opsPre ++ opsConc).push .rUnitNorm)
      else if rPre.isConstOf ``True then
        let hDrop ← mkAppM ``res_true_and_iff #[rConc]
        pure (rConc, ← mkIffTrans hComb hDrop, (opsPre ++ opsConc).push .rUnitNorm)
      else if rConc.isConstOf ``True then
        let hDrop ← mkAppM ``res_and_true_iff #[rPre]
        pure (rPre, ← mkIffTrans hComb hDrop, (opsPre ++ opsConc).push .rUnitNorm)
      else
        pure (mkAndExpr rPre rConc, hComb, (opsPre ++ opsConc).push .rAndCongr)
    branchDatas := branchDatas.push {
      rawBranch := rawBr, rawToTarget := rawToTarget, rBranch := rBr,
      brEqv := brEqv, ops := opsBr, refutePrf? := refutePrf?, pruneReason? := pruneReason?, pruneAssignments, pruneComplete,
      cand? := some cand, saved?,
      hasPreComponent := !rPre.isConstOf ``True,
      hasConcComponent := !rConc.isConstOf ``True,
      rPreExpr? := some rPre,
      rConcExpr? := some rConc,
      rawPreExpr? := some preIff,
      rawConcExpr? := some concIff,
      hPreEqv? := some hPreEqv,
      hConcEqv? := some hConcEqv
    }

  let cleanDatas := branchDatas

  let orPairs := cleanDatas.map fun b => (b.rawBranch, b.rawToTarget)
  let (targetCon, targetToRaw) ← mkOrElimArray orPairs rawIff
  let (assembledTarget, rExpr, targetIffR) ← assemblePrunedOr cleanDatas cleanDatas
  if !(← safeDefEq assembledTarget targetCon) then
    return none

  let cap := if (← IO.getEnv "LEANDIFF_TARGET") == some "A" then resAstSize targetCon else sizeCap
  finalizeExactResidual .contract s1Raw s2Raw cleanDatas targetCon targetToRaw rExpr targetIffR cap rawSz
    "residual_exact_contract" "residual_suff_exact_contract" cfg

/-- Try building an `EXACT` residual against `Target_log` (pointwise equivalence disjunction). -/
def buildExactLogicalResidual (s1Raw s2Raw h1Canon h2Canon : Expr)
    (cands : Array AlignedCandidate) (allComplete : Bool) (sizeCap rawSz : Nat) :
    TermElabM (Option (ResidualReduction × Expr × Expr)) := do
  if !allComplete || cands.isEmpty then
    return none
  if !cands.all (fun c => c.tcRel == .equivalent && c.s1IffC1?.isSome && c.s2IffC2?.isSome) then
    return none

  let rawIff := mkIffExpr s1Raw s2Raw
  let mut branchDatas : Array ExactBranchData := #[]

  for cand in cands do
    let s1ToC1 ← mkIffTrans h1Canon cand.s1IffC1?.get!
    let s2ToC2 ← mkIffTrans h2Canon cand.s2IffC2?.get!
    let imp1 ← mkArrow cand.pre1 cand.conc1
    let imp2 ← mkArrow cand.pre2 cand.conc2
    let rawBr ← mkForallFVars cand.sharedBinders (mkIffExpr imp1 imp2)

    let rawToTarget? ← safeTry
      (withLocalDeclD `_hLogBr rawBr fun hBr => do
        let mp ← withLocalDeclD `_hc1 cand.c1Form fun hc1 => do
          let brAtX := mkAppN hBr cand.sharedBinders
          let c1AtX := mkAppN hc1 cand.sharedBinders
          let res2 ← mkAppM ``Iff.mp #[brAtX, c1AtX]
          mkLambdaFVars (#[hc1] ++ cand.sharedBinders) res2
        let mpr ← withLocalDeclD `_hc2 cand.c2Form fun hc2 => do
          let brAtX := mkAppN hBr cand.sharedBinders
          let c2AtX := mkAppN hc2 cand.sharedBinders
          let res1 ← mkAppM ``Iff.mpr #[brAtX, c2AtX]
          mkLambdaFVars (#[hc2] ++ cand.sharedBinders) res1
        let cIff ← mkAppM ``Iff.intro #[mp, mpr]
        let tailIff ← mkIffTrans cIff (← mkIffSymm s2ToC2)
        let rawPrf ← mkIffTrans s1ToC1 tailIff
        return some (← mkLambdaFVars #[hBr] rawPrf))
    let some rawToTarget := rawToTarget? | return none

    let mut refutePrf? : Option Expr := none
    if cands.size > 1 && cands.size <= 8 then
      if let some (_, negBr) ← tryRefuteStatementCert rawBr then
        if ← verifySubgoalProof (mkApp (Lean.mkConst ``Not) rawBr) negBr then
          refutePrf? := some negBr

    let preIffGoal ← mkForallFVars cand.sharedBinders (mkIffExpr cand.pre1 cand.pre2)
    let hPreAll? ← tryProveLocalGoal preIffGoal false
    let (rBr, brEqv, opsBr) ← withBindersOnlyLCtx cand.sharedBinders do
      match hPreAll? with
      | some hPreAll =>
        let preBothTrue := cand.pre1.isConstOf ``True && cand.pre2.isConstOf ``True
        let factorRule : RuleId := if preBothTrue then .rUnitNorm else .rFactorSharedPremise
        let rec simpLog (idx : Nat) : TermElabM (Expr × Expr × Expr × Array RuleId) := do
          if _h : idx >= cand.sharedBinders.size then
            let origB := mkIffExpr imp1 imp2
            let hPreX := mkAppN hPreAll cand.sharedBinders
            let underPre ← mkAppM ``res_imp_congr_under_pre #[cand.pre1, cand.pre2, cand.conc1, cand.conc2, hPreX]
            let concIff := mkIffExpr cand.conc1 cand.conc2
            let factoredGoal ← mkArrow cand.pre1 concIff
            let (innerSimConc, innerIffInPre, cOps) ← withLocalDeclD `_hp1 cand.pre1 fun _ => do
              if let some prfTrue ← tryProveIff cand.conc1 cand.conc2 false then
                let eqvT ← mkAppM ``res_true_iff_of_true #[concIff, prfTrue]
                let cRule : RuleId := if cand.conc1.isConstOf ``True && cand.conc2.isConstOf ``True then .rUnitNorm else .rCancelEquivComponent
                return (Lean.mkConst ``True, eqvT, #[cRule])
              match ← cancelSharedConjunctsLocal cand.conc1 cand.conc2 with
              | some (sc, si, ops) => return (sc, si, ops)
              | none => return (concIff, mkApp (Lean.mkConst ``Iff.refl) concIff, #[])
            let simpUnderPre ← mkArrow cand.pre1 innerSimConc
            let liftIff? ← safeTry do
              let mp ← withLocalDeclD `_hf factoredGoal fun hf =>
                withLocalDeclD `_hp1 cand.pre1 fun hp1 => do
                  let r1 ← mkAppM ``Iff.mp #[innerIffInPre, mkApp hf hp1]
                  mkLambdaFVars #[hf, hp1] r1
              let mpr ← withLocalDeclD `_hs simpUnderPre fun hs =>
                withLocalDeclD `_hp1 cand.pre1 fun hp1 => do
                  let r1 ← mkAppM ``Iff.mpr #[innerIffInPre, mkApp hs hp1]
                  mkLambdaFVars #[hs, hp1] r1
              let impEqv ← mkAppM ``Iff.intro #[mp, mpr]
              let mut total ← mkIffTrans underPre impEqv
              let mut finalOut := simpUnderPre
              let mut allOps := #[factorRule] ++ cOps
              if innerSimConc.isConstOf ``True then
                let dropImp ← mkAppM ``res_imp_true_iff #[cand.pre1]
                total ← mkIffTrans total dropImp
                finalOut := Lean.mkConst ``True
                allOps := allOps.push .rUnitNorm
              else if cand.pre1.isConstOf ``True then
                let dropTrueImp ← mkAppM ``res_true_imp_iff #[innerSimConc]
                total ← mkIffTrans total dropTrueImp
                finalOut := innerSimConc
                allOps := allOps.push .rUnitNorm
              if ← verifySubgoalProof (mkIffExpr origB finalOut) total then
                return some (finalOut, total, allOps)
              return none
            if let some (su, tot, allOps) := liftIff? then
              return (origB, su, tot, allOps)
            if cand.pre1.isConstOf ``True then
              let dropTrueImp ← mkAppM ``res_true_imp_iff #[concIff]
              let tot ← mkIffTrans underPre dropTrueImp
              return (origB, concIff, tot, #[.rUnitNorm])
            return (origB, factoredGoal, underPre, #[factorRule])
          else
            let x := cand.sharedBinders[idx]!
            let (origTail, simTail, tailIff, ops) ← simpLog (idx + 1)
            peelSingleBinderExact x origTail simTail tailIff ops
        let (origBrBuilt, simBr, brIff, ops) ← simpLog 0
        if ← safeDefEq origBrBuilt rawBr then
          pure (simBr, brIff, ops)
        else
          pure (rawBr, mkApp (Lean.mkConst ``Iff.refl) rawBr, #[])
      | none =>
        simplifyUniversallyQuantifiedIff cand.sharedBinders imp1 imp2

    branchDatas := branchDatas.push {
      rawBranch := rawBr, rawToTarget := rawToTarget, rBranch := rBr,
      brEqv := brEqv, ops := opsBr, refutePrf? := refutePrf?
    }

  let cleanDatas := branchDatas

  let orPairs := cleanDatas.map fun b => (b.rawBranch, b.rawToTarget)
  let (targetLog, targetToRaw) ← mkOrElimArray orPairs rawIff
  let (assembledTarget, rExpr, targetIffR) ← assemblePrunedOr cleanDatas cleanDatas
  if !(← safeDefEq assembledTarget targetLog) then
    return none

  finalizeExactResidual .logical s1Raw s2Raw cleanDatas targetLog targetToRaw rExpr targetIffR sizeCap rawSz
    "residual_exact_logical" "residual_suff_exact_logical"

/-- Try building an `EXACT` residual against `Target_con` (ACE Def 2.1) or `Target_log`. -/
private def buildExactResidual (s1Raw s2Raw h1Canon h2Canon : Expr)
    (cands : Array AlignedCandidate) (allComplete : Bool) (sizeCap rawSz : Nat)
    (cfg : GenerationOptions := {}) :
    TermElabM (Option (ResidualReduction × Expr × Expr)) := do
  if cfg.domain.isSome then
    return ← buildExactDomainResidual s1Raw s2Raw h1Canon h2Canon cands allComplete cfg
  if (← IO.getEnv "LEANDIFF_TARGET") == some "A" then
    return ← buildExactContractResidual s1Raw s2Raw h1Canon h2Canon cands allComplete sizeCap rawSz cfg
  let con? ← buildExactContractResidual s1Raw s2Raw h1Canon h2Canon cands allComplete sizeCap rawSz cfg
  let log? ← buildExactLogicalResidual s1Raw s2Raw h1Canon h2Canon cands allComplete sizeCap rawSz
  match con?, log? with
  | some c, some l =>
    if c.1.exactProveCert.isSome then return some c
    if l.1.exactProveCert.isSome && !c.1.refuted then return some l
    if c.1.refuted && !l.1.refuted then return some c
    if l.1.refuted && !c.1.refuted then return some l
    let cSz := c.1.residualAstNodes.getD rawSz
    let lSz := l.1.residualAstNodes.getD rawSz
    if cSz <= lSz then return some c else return some l
  | some c, none => return some c
  | none, some l => return some l
  | none, none => return none

/-! ## Lossy Structural Congruence Peeling & One-Way Completion -/

mutual
/--
Peel shared single-differing-argument outer application spines on term equality `t1 = t2`,
returning `(subProp, prf : subProp → t1 = t2, trace)`. NEVER splits multi-arg non-injective ops.
-/
private partial def peelTermEq (t1 t2 : Expr) (depth : Nat := 0) :
    TermElabM (Expr × Expr × Array RuleId) := do
  if ← safeDefEq t1 t2 then
    let prf ← withLocalDeclD `_hT (Lean.mkConst ``True) fun hT => do
      mkLambdaFVars #[hT] (← mkEqRefl t1)
    return (Lean.mkConst ``True, prf, #[])
  let fallback : TermElabM (Expr × Expr × Array RuleId) := do
    let eqG ← mkEqWithType (← inferType t1) t1 t2
    let idPrf ← withLocalDeclD `_hEq eqG fun h => mkLambdaFVars #[h] h
    return (eqG, idPrf, #[])
  if depth >= 6 then
    return ← fallback
  let fn1 := t1.getAppFn
  let fn2 := t2.getAppFn
  let args1 := t1.getAppArgs
  let args2 := t2.getAppArgs
  if args1.isEmpty || args1.size != args2.size then
    return ← fallback
  if !(← safeDefEq fn1 fn2) then
    return ← fallback
  let mut diffIdxs : Array Nat := #[]
  for i in [0:args1.size] do
    if !(← safeDefEq args1[i]! args2[i]!) then
      diffIdxs := diffIdxs.push i
  if diffIdxs.size != 1 then
    return ← fallback
  let diffIdx := diffIdxs[0]!
  let a1 := args1[diffIdx]!
  let a2 := args2[diffIdx]!
  let a1Ty ← instantiateMVars (← inferType a1)
  let a2Ty ← instantiateMVars (← inferType a2)
  if a1Ty.isSort || (← isProp a1Ty) || !(← safeDefEq a1Ty a2Ty) then
    return ← fallback
  let ctxFn? ← safeTry
    (withLocalDeclD `_z a1Ty fun z => do
      let appZ := mkAppN fn1 (args1.set! diffIdx z)
      Meta.check appZ
      let appA1 := mkAppN fn1 (args1.set! diffIdx a1)
      let appA2 := mkAppN fn2 (args2.set! diffIdx a2)
      if !(← safeDefEq appA1 t1) || !(← safeDefEq appA2 t2) then
        return none
      return some (← mkLambdaFVars #[z] appZ))
  let some ctxFn := ctxFn? | return ← fallback
  let (sub, subPrf, ops) ← peelTermEq a1 a2 (depth + 1)
  let eqG ← mkEqWithType (← inferType t1) t1 t2
  let lifted? ← safeTry
    (withLocalDeclD `_hSub sub fun hSub => do
      let aEqPrf := mkApp subPrf hSub
      let cPrf ← mkAppM ``congrArg #[ctxFn, aEqPrf]
      let lam ← mkLambdaFVars #[hSub] cPrf
      if ← verifySubgoalProof (← mkArrow sub eqG) lam then
        return some lam
      return none)
  match lifted? with
  | some lp => return (sub, lp, ops.push .rPeelTermCongr)
  | none => return ← fallback

/--
Peel logical connectives (`¬`, `∧`, `∨`, `→`, `∀`, `∃`) and shared predicate applications
`F a ↔ F b` into `(subProp, prf : subProp → (p ↔ q), trace)`.
-/
private partial def peelPropIff (p q : Expr) (depth : Nat := 0) :
    TermElabM (Expr × Expr × Array RuleId) := do
  if ← safeDefEq p q then
    let isBothTrue := p.isConstOf ``True && q.isConstOf ``True
    let ops : Array RuleId :=
      if isBothTrue then #[.rUnitNorm]
      else if depth > 0 then #[.rCancelEquivComponent]
      else #[]
    return (Lean.mkConst ``True, ← withLocalDeclD `_hT (Lean.mkConst ``True) fun hT =>
      mkLambdaFVars #[hT] (mkApp (Lean.mkConst ``Iff.refl) p), ops)
  let iffPQ := mkIffExpr p q
  let fallback : TermElabM (Expr × Expr × Array RuleId) := do
    let idPrf ← withLocalDeclD `_hIff iffPQ fun h => mkLambdaFVars #[h] h
    return (iffPQ, idPrf, #[])
  if depth >= 8 then
    return ← fallback
  if !(p.isAppOfArity ``And 2) && !(p.isAppOfArity ``Or 2) && !p.isForall then
    if let some prf ← tryProveIff p q false then
      if ← verifySubgoalProof iffPQ prf then
        let lam ← withLocalDeclD `_hT (Lean.mkConst ``True) fun hT => mkLambdaFVars #[hT] prf
        let rule : RuleId := if p.isConstOf ``True && q.isConstOf ``True then .rUnitNorm else .rCancelEquivComponent
        return (Lean.mkConst ``True, lam, #[rule])
  if p.isAppOfArity ``Not 1 && q.isAppOfArity ``Not 1 then
    let (sub, prf, ops) ← peelPropIff (p.getArg! 0) (q.getArg! 0) (depth + 1)
    let resPrf ← withLocalDeclD `_hSub sub fun hSub => do
      mkLambdaFVars #[hSub] (← mkAppM ``res_not_congr #[mkApp prf hSub])
    return (sub, resPrf, ops.push .rPeelNot)
  let combineBinary (isAnd : Bool) (p1 p2 q1 q2 : Expr) : TermElabM (Expr × Expr × Array RuleId) := do
    let (subA, prfA, opsA) ← peelPropIff p1 q1 (depth + 1)
    let (subB, prfB, opsB) ← peelPropIff p2 q2 (depth + 1)
    let congrConst := if isAnd then ``res_and_congr else ``res_or_congr
    let opTag : RuleId := if isAnd then .rPeelAnd else .rPeelOr
    if subA.isConstOf ``True && subB.isConstOf ``True then
      let prf ← withLocalDeclD `_hT (Lean.mkConst ``True) fun hT => do
        let c ← mkAppM congrConst #[mkApp prfA hT, mkApp prfB hT]
        mkLambdaFVars #[hT] c
      return (Lean.mkConst ``True, prf, opsA ++ opsB ++ #[opTag])
    else if subA.isConstOf ``True then
      let prf ← withLocalDeclD `_hSub subB fun hSub => do
        let c ← mkAppM congrConst #[mkApp prfA (Lean.mkConst ``True.intro), mkApp prfB hSub]
        mkLambdaFVars #[hSub] c
      return (subB, prf, opsA ++ opsB ++ #[opTag, .rUnitNorm])
    else if subB.isConstOf ``True then
      let prf ← withLocalDeclD `_hSub subA fun hSub => do
        let c ← mkAppM congrConst #[mkApp prfA hSub, mkApp prfB (Lean.mkConst ``True.intro)]
        mkLambdaFVars #[hSub] c
      return (subA, prf, opsA ++ opsB ++ #[opTag, .rUnitNorm])
    else
      let sub := mkAndExpr subA subB
      let prf ← withLocalDeclD `_hSub sub fun hSub => do
        let h1 ← mkAppM ``And.left #[hSub]
        let h2 ← mkAppM ``And.right #[hSub]
        let c ← mkAppM congrConst #[mkApp prfA h1, mkApp prfB h2]
        mkLambdaFVars #[hSub] c
      return (sub, prf, opsA ++ opsB ++ #[opTag])
  if p.isAppOfArity ``And 2 && q.isAppOfArity ``And 2 then
    return ← combineBinary true (p.getArg! 0) (p.getArg! 1) (q.getArg! 0) (q.getArg! 1)
  if p.isAppOfArity ``Or 2 && q.isAppOfArity ``Or 2 then
    return ← combineBinary false (p.getArg! 0) (p.getArg! 1) (q.getArg! 0) (q.getArg! 1)
  if p.isAppOfArity ``Exists 2 && q.isAppOfArity ``Exists 2 then
    let dom1 := p.getArg! 0
    let dom2 := q.getArg! 0
    if ← safeDefEq dom1 dom2 then
      let pLam := p.getArg! 1
      let qLam := q.getArg! 1
      let innerRes ← withLocalDeclD `_ex dom1 fun x => do
        let b1 := (mkApp pLam x).headBeta
        let b2 := (mkApp qLam x).headBeta
        let (subB, prfB, ops) ← peelPropIff b1 b2 (depth + 1)
        let usesX := subB.containsFVar x.fvarId!
        let lamPrf ← mkLambdaFVars #[x] prfB
        let pPred ← mkLambdaFVars #[x] b1
        let qPred ← mkLambdaFVars #[x] b2
        let subClosed ← if usesX then mkForallFVars #[x] subB else pure subB
        return (subClosed, usesX, lamPrf, pPred, qPred, ops)
      let (sub, usesX, lamPrf, pPred, qPred, ops) := innerRes
      let prf ← withLocalDeclD `_hSub sub fun hSub => do
        let hPoint ← withLocalDeclD `_ex dom1 fun y => do
          let argSub := if usesX then mkApp hSub y else hSub
          mkLambdaFVars #[y] (mkApp2 lamPrf y argSub)
        let exPrf ← mkAppM ``res_exists_congr #[pPred, qPred, hPoint]
        mkLambdaFVars #[hSub] exPrf
      if ← verifySubgoalProof (← mkArrow sub iffPQ) prf then
        return (sub, prf, ops.push .rPeelExists)
  if p.isForall && q.isForall then
    let pDom := p.bindingDomain!
    let qDom := q.bindingDomain!
    let isP ← safeTryBool (isProp pDom)
    let isQ ← safeTryBool (isProp qDom)
    if isP && isQ then
      match ← collectLeadingNonDepPropPremises p, ← collectLeadingNonDepPropPremises q with
      | some (atomsP, concP), some (atomsQ, concQ) =>
        let preP := mkAndArray atomsP
        let preQ := mkAndArray atomsQ
        let arrowP ← mkArrow preP concP
        let arrowQ ← mkArrow preQ concQ
        let hUncP? ← if ← safeDefEq p arrowP then pure (some (mkApp (Lean.mkConst ``Iff.refl) p)) else proveAndRearrange p arrowP
        let hUncQ? ← if ← safeDefEq q arrowQ then pure (some (mkApp (Lean.mkConst ``Iff.refl) q)) else proveAndRearrange q arrowQ
        if let (some hUncP, some hUncQ) := (hUncP?, hUncQ?) then
          let (subConc, prfConc, opsConc) ← peelPropIff concP concQ (depth + 1)
          let (subPre, prfPre, opsPre) ← do
            if let some hPreEqv ← tryProveIff preP preQ false then
              let prfPre ← withLocalDeclD `_hT (Lean.mkConst ``True) fun hT => mkLambdaFVars #[hT] hPreEqv
              let rule : RuleId := if preP.isConstOf ``True && preQ.isConstOf ``True then .rUnitNorm else .rCancelEquivComponent
              pure (Lean.mkConst ``True, prfPre, #[rule])
            else if atomsP.size == 1 && atomsQ.size == 1 then
              peelPropIff preP preQ (depth + 1)
            else
              -- Unordered proved-equivalence matching; unmatched remainder stays as whole conjunction (no positional pairing).
              let mut usedQ := Array.replicate atomsQ.size false
              let mut matched1 : Array Expr := #[]
              let mut matched2 : Array Expr := #[]
              let mut matchedPrfs : Array Expr := #[]
              let mut rem1 : Array Expr := #[]
              for a1 in atomsP do
                let mut hit? : Option (Nat × Expr) := none
                for j in [0:atomsQ.size] do
                  if !usedQ[j]! && hit?.isNone then
                    if let some prf ← tryProveIff a1 atomsQ[j]! false then
                      hit? := some (j, prf)
                match hit? with
                | some (j, prf) =>
                  usedQ := usedQ.set! j true
                  matched1 := matched1.push a1
                  matched2 := matched2.push atomsQ[j]!
                  matchedPrfs := matchedPrfs.push prf
                | none =>
                  rem1 := rem1.push a1
              let mut rem2 : Array Expr := #[]
              for j in [0:atomsQ.size] do
                if !usedQ[j]! then
                  rem2 := rem2.push atomsQ[j]!
              if matched1.isEmpty then
                let wholeIff := mkIffExpr preP preQ
                let idPrf ← withLocalDeclD `_hW wholeIff fun hW => mkLambdaFVars #[hW] hW
                pure (wholeIff, idPrf, #[])
              else
                let built? ← safeTry do
                  let shared1 := mkAndArray matched1
                  let shared2 := mkAndArray matched2
                  let rest1 := mkAndArray rem1
                  let rest2 := mkAndArray rem2
                  let tgt1 := if rem1.isEmpty then shared1 else mkAndExpr shared1 rest1
                  let tgt2 := if rem2.isEmpty then shared2 else mkAndExpr shared2 rest2
                  let some hSplit1 ← proveAndRearrange preP tgt1 | return none
                  let some hSplit2 ← proveAndRearrange preQ tgt2 | return none
                  let k := matchedPrfs.size
                  let mut hShared := matchedPrfs[k - 1]!
                  let mut idx := k - 1
                  while idx > 0 do
                    idx := idx - 1
                    hShared ← mkAppM ``res_and_congr #[matchedPrfs[idx]!, hShared]
                  let preSubOps : Array RuleId :=
                    if matched1.any (fun e => !e.isConstOf ``True) then #[.rCancelSharedConjunct]
                    else #[.rUnitNorm]
                  if rem1.isEmpty && rem2.isEmpty then
                    let hEqv ← mkIffTrans hSplit1 (← mkIffTrans hShared (← mkIffSymm hSplit2))
                    let pUnit ← withLocalDeclD `_hT (Lean.mkConst ``True) fun hT => mkLambdaFVars #[hT] hEqv
                    return some (Lean.mkConst ``True, pUnit, preSubOps)
                  else
                    let restIff := mkIffExpr rest1 rest2
                    let (subP, normOps) ←
                      if rem1.isEmpty then pure (rest2, preSubOps.push .rUnitNorm)
                      else if rem2.isEmpty then pure (rest1, preSubOps.push .rUnitNorm)
                      else pure (restIff, preSubOps)
                    let liftPrf ← withLocalDeclD `_hSubP subP fun hSubP => do
                      let hRestIff ←
                        if rem1.isEmpty then mkAppM ``Iff.mpr #[← mkAppM ``res_true_iff_eqv #[rest2], hSubP]
                        else if rem2.isEmpty then mkAppM ``Iff.mpr #[← mkAppM ``res_iff_true_eqv #[rest1], hSubP]
                        else pure hSubP
                      let hPair ←
                        if rem1.isEmpty then
                          let hT2 ← mkAppM ``Iff.mp #[hRestIff, Lean.mkConst ``True.intro]
                          withLocalDeclD `_hs1 shared1 fun hs1 => do
                            mkAppM ``Iff.intro #[
                              ← mkLambdaFVars #[hs1] (← mkAppM ``And.intro #[← mkAppM ``Iff.mp #[hShared, hs1], hT2]),
                              ← withLocalDeclD `_hsr (mkAndExpr shared2 rest2) fun hsr => do
                                mkLambdaFVars #[hsr] (← mkAppM ``Iff.mpr #[hShared, ← mkAppM ``And.left #[hsr]])
                            ]
                        else if rem2.isEmpty then
                          let hT1 ← mkAppM ``Iff.mpr #[hRestIff, Lean.mkConst ``True.intro]
                          withLocalDeclD `_hsr (mkAndExpr shared1 rest1) fun hsr => do
                            mkAppM ``Iff.intro #[
                              ← mkLambdaFVars #[hsr] (← mkAppM ``Iff.mp #[hShared, ← mkAppM ``And.left #[hsr]]),
                              ← withLocalDeclD `_hs2 shared2 fun hs2 => do
                                mkLambdaFVars #[hs2] (← mkAppM ``And.intro #[← mkAppM ``Iff.mpr #[hShared, hs2], hT1])
                            ]
                        else
                          mkAppM ``res_and_congr #[hShared, hRestIff]
                      let hPreIff ← mkIffTrans hSplit1 (← mkIffTrans hPair (← mkIffSymm hSplit2))
                      mkLambdaFVars #[hSubP] hPreIff
                    return some (subP, liftPrf, normOps)
                match built? with
                | some res => pure res
                | none =>
                  let wholeIff := mkIffExpr preP preQ
                  let idPrf ← withLocalDeclD `_hW wholeIff fun hW => mkLambdaFVars #[hW] hW
                  pure (wholeIff, idPrf, #[])
          let (subAll, prfImpRaw, allOps) ←
            if subPre.isConstOf ``True && subConc.isConstOf ``True then
              let p0 ← withLocalDeclD `_hT (Lean.mkConst ``True) fun hT => do
                let c ← mkAppM ``res_contract_to_imp_iff #[preP, preQ, concP, concQ, mkApp prfPre hT, mkApp prfConc hT]
                let lifted ← mkIffTrans hUncP (← mkIffTrans c (← mkIffSymm hUncQ))
                mkLambdaFVars #[hT] lifted
              pure (Lean.mkConst ``True, p0, opsPre ++ opsConc ++ #[.rPeelImpCongr])
            else if subPre.isConstOf ``True then
              let p0 ← withLocalDeclD `_hSub subConc fun hSub => do
                let c ← mkAppM ``res_contract_to_imp_iff #[preP, preQ, concP, concQ, mkApp prfPre (Lean.mkConst ``True.intro), mkApp prfConc hSub]
                let lifted ← mkIffTrans hUncP (← mkIffTrans c (← mkIffSymm hUncQ))
                mkLambdaFVars #[hSub] lifted
              pure (subConc, p0, opsPre ++ opsConc ++ #[.rPeelImpCongr, .rUnitNorm])
            else if subConc.isConstOf ``True then
              let p0 ← withLocalDeclD `_hSub subPre fun hSub => do
                let c ← mkAppM ``res_contract_to_imp_iff #[preP, preQ, concP, concQ, mkApp prfPre hSub, mkApp prfConc (Lean.mkConst ``True.intro)]
                let lifted ← mkIffTrans hUncP (← mkIffTrans c (← mkIffSymm hUncQ))
                mkLambdaFVars #[hSub] lifted
              pure (subPre, p0, opsPre ++ opsConc ++ #[.rPeelImpCongr, .rUnitNorm])
            else
              let comb := mkAndExpr subPre subConc
              let p0 ← withLocalDeclD `_hSub comb fun hSub => do
                let h1 ← mkAppM ``And.left #[hSub]
                let h2 ← mkAppM ``And.right #[hSub]
                let c ← mkAppM ``res_contract_to_imp_iff #[preP, preQ, concP, concQ, mkApp prfPre h1, mkApp prfConc h2]
                let lifted ← mkIffTrans hUncP (← mkIffTrans c (← mkIffSymm hUncQ))
                mkLambdaFVars #[hSub] lifted
              pure (comb, p0, opsPre ++ opsConc ++ #[.rPeelImpCongr])
          if ← verifySubgoalProof (← mkArrow subAll iffPQ) prfImpRaw then
            return (subAll, prfImpRaw, allOps)
      | _, _ => return ← fallback
    if !isP && !isQ then
      if ← safeDefEq pDom qDom then
        let innerRes ← withLocalDecl p.bindingName! p.bindingInfo! pDom fun x => do
          let b1 := p.bindingBody!.instantiate1 x
          let b2 := q.bindingBody!.instantiate1 x
          let (subB, prfB, ops) ← peelPropIff b1 b2 (depth + 1)
          let usesX := subB.containsFVar x.fvarId!
          let lamPrf ← mkLambdaFVars #[x] prfB
          let pPred ← mkLambdaFVars #[x] b1
          let qPred ← mkLambdaFVars #[x] b2
          let subClosed ← if usesX then mkForallFVars #[x] subB else pure subB
          return (subClosed, usesX, lamPrf, pPred, qPred, ops)
        let (sub, usesX, lamPrf, pPred, qPred, ops) := innerRes
        let prf ← withLocalDeclD `_hSub sub fun hSub => do
          let hPoint ← withLocalDecl p.bindingName! p.bindingInfo! pDom fun y => do
            let argSub := if usesX then mkApp hSub y else hSub
            mkLambdaFVars #[y] (mkApp2 lamPrf y argSub)
          let faPrf ← mkAppM ``res_forall_congr #[pPred, qPred, hPoint]
          mkLambdaFVars #[hSub] faPrf
        if ← verifySubgoalProof (← mkArrow sub iffPQ) prf then
          return (sub, prf, ops.push .rPeelForall)
  let fnP := p.getAppFn
  let fnQ := q.getAppFn
  let argsP := p.getAppArgs
  let argsQ := q.getAppArgs
  if !argsP.isEmpty && argsP.size == argsQ.size && (← safeDefEq fnP fnQ) then
    let mut diffIdxs : Array Nat := #[]
    for i in [0:argsP.size] do
      if !(← safeDefEq argsP[i]! argsQ[i]!) then
        diffIdxs := diffIdxs.push i
    if diffIdxs.size == 1 then
      let diffIdx := diffIdxs[0]!
      let a1 := argsP[diffIdx]!
      let a2 := argsQ[diffIdx]!
      let a1Ty ← instantiateMVars (← inferType a1)
      let a2Ty ← instantiateMVars (← inferType a2)
      if !a1Ty.isSort && !(← isProp a1Ty) && (← safeDefEq a1Ty a2Ty) then
        let ctxFn? ← safeTry
          (withLocalDeclD `_z a1Ty fun z => do
            let appZ := mkAppN fnP (argsP.set! diffIdx z)
            Meta.check appZ
            let app1 := mkAppN fnP (argsP.set! diffIdx a1)
            let app2 := mkAppN fnQ (argsQ.set! diffIdx a2)
            if !(← safeDefEq app1 p) || !(← safeDefEq app2 q) then
              return none
            return some (← mkLambdaFVars #[z] appZ))
        if let some ctxFn := ctxFn? then
          let (sub, subEqPrf, ops) ← peelTermEq a1 a2 (depth + 1)
          let lifted? ← safeTry
            (withLocalDeclD `_hSub sub fun hSub => do
              let aEq := mkApp subEqPrf hSub
              let iffPrf ← mkAppM ``res_congr_eq_to_iff #[ctxFn, aEq]
              let lam ← mkLambdaFVars #[hSub] iffPrf
              if ← verifySubgoalProof (← mkArrow sub iffPQ) lam then
                return some lam
              return none)
          if let some lp := lifted? then
            return (sub, lp, ops.push .rPeelPredCongr)
  return ← fallback
end

private def evaluateLossyCandidate (s1Raw s2Raw rExpr suffPrf : Expr) (ops : Array RuleId)
    (targetKind : ResidualTargetKind) (allComplete : Bool) (sizeCap rawSz : Nat)
    (certKind : String := "residual_suff_lossy") :
    TermElabM (Option (ResidualReduction × Expr × Expr)) := do
  let rSize := resAstSize rExpr
  if !hasEliminationRule ops || rExpr.isConstOf ``True || rSize >= sizeCap then
    return none
  let rawIff := mkIffExpr s1Raw s2Raw
  let suffGoal ← mkArrow rExpr rawIff
  let some suffCert ← mkKernelCert certKind suffGoal suffPrf | return none
  -- Anti-False-Reduction Guard (`docs/RESIDUAL_SPEC.md` §4): never emit a refutable LOSSY residual.
  if (← tryRefuteStatementWithSpecDetailed rExpr).isSome then
    return none
  let beqPair? ← extractBeqTheoremPair? rExpr
  let rr : ResidualReduction := {
    status := .reduced
    targetKind := some targetKind
    exactness := some .lossy
    residualStmt := some (toString (← ppExpr rExpr))
    rawAstNodes := rawSz
    residualAstNodes := some rSize
    alignmentComplete := allComplete
    opsApplied := traceToCodes ops
    sufficiencyCert := some suffCert
    exactTargetCert := none
    beqLhsStmt := beqPair?.map (·.1)
    beqRhsStmt := beqPair?.map (·.2)
  }
  return some (rr, rExpr, suffPrf)

/-- Try `LOSSY` reductions via one-way completion, aligned conclusion/premise peeling, and direct peeling. -/
private def buildLossyResidual (s1Raw s2Raw s1Canon s2Canon h1Canon h2Canon : Expr)
    (cands : Array AlignedCandidate) (allComplete : Bool)
    (closedImp? : Option (Bool × Expr)) (sizeCap rawSz : Nat) :
    TermElabM (Option (ResidualReduction × Expr × Expr)) := do
  let mut best? : Option (ResidualReduction × Expr × Expr) := none
  let consider (candOpt : Option (ResidualReduction × Expr × Expr))
      (cur? : Option (ResidualReduction × Expr × Expr)) : Option (ResidualReduction × Expr × Expr) :=
    match candOpt, cur? with
    | none, cur => cur
    | some c, none => some c
    | some c, some p =>
      let cSz := c.1.residualAstNodes.getD rawSz
      let pSz := p.1.residualAstNodes.getD rawSz
      if cSz < pSz then some c else some p

  let eqCands := cands.filter fun c => c.tcRel == .equivalent && c.s1IffC1?.isSome && c.s2IffC2?.isSome
  let mut ordered : Array AlignedCandidate := #[]
  for c in eqCands do
    if c.isNameMatched && c.isIdentityOrder then ordered := ordered.push c
  for c in eqCands do
    if c.isNameMatched && !c.isIdentityOrder then ordered := ordered.push c
  for c in eqCands do
    if !c.isNameMatched && c.isIdentityOrder then ordered := ordered.push c
  for c in eqCands do
    if !c.isNameMatched && !c.isIdentityOrder then ordered := ordered.push c
  let topCands := ordered.extract 0 (min ordered.size 2)
  let selectedMultiple := cands.size > 1 || !allComplete

  for cand in topCands do
    let s1ToC1 ← mkIffTrans h1Canon cand.s1IffC1?.get!
    let s2ToC2 ← mkIffTrans h2Canon cand.s2IffC2?.get!
    -- 1. One-way completion when Layer 1 already certified `s1 → s2` or `s2 → s1`.
    if let some (is12, hClosed) := closedImp? then
      let preNeededFrom := if is12 then cand.pre1 else cand.pre2
      let preTarget := if is12 then cand.pre2 else cand.pre1
      let concFrom := if is12 then cand.conc2 else cand.conc1
      let concTo := if is12 then cand.conc1 else cand.conc2
      let preAtoms := flattenAnd preTarget
      let mut provedPreAtomMap : Array (Option Expr) := #[]
      let mut missingPreAtoms : Array Expr := #[]
      for atom in preAtoms do
        let g ← mkForallFVars cand.sharedBinders (← mkArrow preNeededFrom atom)
        let allowFull := preAtoms.size <= 3
        if let some prf ← tryProveLocalGoal g allowFull then
          provedPreAtomMap := provedPreAtomMap.push (some prf)
        else
          provedPreAtomMap := provedPreAtomMap.push none
          missingPreAtoms := missingPreAtoms.push atom

      let (subConc, prfConc, opsConc) ← withBindersOnlyLCtx cand.sharedBinders (peelPropIff concFrom concTo)
      let buildOneWayGeneral (useConcGuard : Bool) : TermElabM (Option (ResidualReduction × Expr × Expr)) := do
        let missingConj := mkAndArray missingPreAtoms
        let preIsTrue := preNeededFrom.isConstOf ``True
        let keepConcGuard := useConcGuard && !preIsTrue
        let rPrePart? ← do
          if missingPreAtoms.isEmpty then pure none
          else
            let preBody ← mkImpSmart preNeededFrom missingConj
            let preBinders ← collectNeededBinders cand.sharedBinders #[preBody]
            pure (some (← mkForallFVars preBinders preBody, preBinders))
        let rConcPart? ← do
          if subConc.isConstOf ``True then pure none
          else
            let concBody ← if keepConcGuard then mkImpSmart preNeededFrom subConc else pure subConc
            let concBinders ← collectNeededBinders cand.sharedBinders #[concBody]
            pure (some (← mkForallFVars concBinders concBody, concBinders))
        let rExpr : Expr ←
          match rPrePart?, rConcPart? with
          | none, none => pure (Lean.mkConst ``True)
          | some (pE, _), none => pure pE
          | none, some (cE, _) => pure cE
          | some (pE, _), some (cE, _) => pure (mkAndExpr pE cE)
        let suffPrf? ← safeTry
          (withLocalDeclD `_hR rExpr fun hR => do
            let (hPreR?, hConcR?) ←
              match rPrePart?, rConcPart? with
              | none, none => pure (none, none)
              | some _, none => pure (some hR, none)
              | none, some _ => pure (none, some hR)
              | some _, some _ =>
                pure (some (← mkAppM ``And.left #[hR]), some (← mkAppM ``And.right #[hR]))
            let impMissing ←
              if !is12 then
                withLocalDeclD `_hc1 cand.c1Form fun hc1 => do
                  withLocalDeclD `_hp2 cand.pre2 fun hp2 => do
                    let missAtomsPrfs ←
                      match rPrePart?, hPreR? with
                      | some (_, preBinders), some hPreR =>
                        let rawVal :=
                          if preIsTrue then mkAppN hPreR preBinders
                          else mkApp (mkAppN hPreR preBinders) hp2
                        splitAndProofs missingConj rawVal
                      | _, _ => pure #[]
                    let mut prePrfs : Array Expr := #[]
                    let mut mIdx := 0
                    for slot? in provedPreAtomMap do
                      match slot? with
                      | some p => prePrfs := prePrfs.push (mkApp (mkAppN p cand.sharedBinders) hp2)
                      | none =>
                        prePrfs := prePrfs.push missAtomsPrfs[mIdx]!
                        mIdx := mIdx + 1
                    let idxRef ← IO.mkRef 0
                    let pre1Prf ← reassembleAndProof cand.pre1 prePrfs idxRef
                    let c1Res := mkAppN hc1 (cand.sharedBinders.push pre1Prf)
                    let subVal :=
                      match rConcPart?, hConcR? with
                      | some (_, concBinders), some hConcR =>
                        let atX := mkAppN hConcR concBinders
                        if keepConcGuard then mkApp atX hp2 else atX
                      | _, _ => Lean.mkConst ``True.intro
                    let hIff := mkApp prfConc subVal
                    let c2Res ← mkAppM ``Iff.mp #[hIff, c1Res]
                    mkLambdaFVars (#[hc1] ++ cand.sharedBinders ++ #[hp2]) c2Res
              else
                withLocalDeclD `_hc2 cand.c2Form fun hc2 => do
                  withLocalDeclD `_hp1 cand.pre1 fun hp1 => do
                    let missAtomsPrfs ←
                      match rPrePart?, hPreR? with
                      | some (_, preBinders), some hPreR =>
                        let rawVal :=
                          if preIsTrue then mkAppN hPreR preBinders
                          else mkApp (mkAppN hPreR preBinders) hp1
                        splitAndProofs missingConj rawVal
                      | _, _ => pure #[]
                    let mut prePrfs : Array Expr := #[]
                    let mut mIdx := 0
                    for slot? in provedPreAtomMap do
                      match slot? with
                      | some p => prePrfs := prePrfs.push (mkApp (mkAppN p cand.sharedBinders) hp1)
                      | none =>
                        prePrfs := prePrfs.push missAtomsPrfs[mIdx]!
                        mIdx := mIdx + 1
                    let idxRef ← IO.mkRef 0
                    let pre2Prf ← reassembleAndProof cand.pre2 prePrfs idxRef
                    let c2Res := mkAppN hc2 (cand.sharedBinders.push pre2Prf)
                    let subVal :=
                      match rConcPart?, hConcR? with
                      | some (_, concBinders), some hConcR =>
                        let atX := mkAppN hConcR concBinders
                        if keepConcGuard then mkApp atX hp1 else atX
                      | _, _ => Lean.mkConst ``True.intro
                    let hIff := mkApp prfConc subVal
                    let c1Res ← mkAppM ``Iff.mp #[hIff, c2Res]
                    mkLambdaFVars (#[hc2] ++ cand.sharedBinders ++ #[hp1]) c1Res
            let liftedCanonIff ←
              if !is12 then
                withLocalDeclD `_hs1 s1Raw fun hs1 => do
                  let hc1 ← mkAppM ``Iff.mp #[s1ToC1, hs1]
                  let hc2 := mkApp impMissing hc1
                  let hs2 ← mkAppM ``Iff.mpr #[s2ToC2, hc2]
                  let h12Raw ← mkLambdaFVars #[hs1] hs2
                  mkAppM ``Iff.intro #[h12Raw, hClosed]
              else
                withLocalDeclD `_hs2 s2Raw fun hs2 => do
                  let hc2 ← mkAppM ``Iff.mp #[s2ToC2, hs2]
                  let hc1 := mkApp impMissing hc2
                  let hs1 ← mkAppM ``Iff.mpr #[s1ToC1, hc1]
                  let h21Raw ← mkLambdaFVars #[hs2] hs1
                  mkAppM ``Iff.intro #[hClosed, h21Raw]
            return some (← mkLambdaFVars #[hR] liftedCanonIff))
        match suffPrf? with
        | none => return none
        | some suffPrf =>
          let mut ops := opsConc.push .rOneWayCompletion
          if preIsTrue then
            ops := ops.push .rUnitNorm
          if selectedMultiple then
            ops := ops.push .rSelectAlignmentBranch
          evaluateLossyCandidate s1Raw s2Raw rExpr suffPrf ops .closedIff allComplete sizeCap rawSz "residual_suff_lossy_oneway"

      let ow1? ← buildOneWayGeneral false
      best? := consider ow1? best?
      if ow1?.isNone then
        best? := consider (← buildOneWayGeneral true) best?

    -- 2. Symmetric aligned peeling when `∀ xs, pre1 ↔ pre2` is proved.
    let preIffGoal ← mkForallFVars cand.sharedBinders (mkIffExpr cand.pre1 cand.pre2)
    if let some hPreAll ← withBindersOnlyLCtx cand.sharedBinders (tryProveLocalGoal preIffGoal false) then
      let (subConc, prfConc, opsConc) ← withBindersOnlyLCtx cand.sharedBinders (peelPropIff cand.conc1 cand.conc2)
      let preBothTrue := cand.pre1.isConstOf ``True && cand.pre2.isConstOf ``True
      let buildSymWithSub (useGuard : Bool) : TermElabM (Option (ResidualReduction × Expr × Expr)) := do
        let keepGuard := useGuard && !cand.pre1.isConstOf ``True
        let droppedGuard := !keepGuard && !preBothTrue
        let coreBody ←
          if keepGuard then mkImpSmart cand.pre1 subConc
          else pure subConc
        let usedBinders ←
          if droppedGuard then collectNeededBinders cand.sharedBinders #[coreBody]
          else pure cand.sharedBinders
        let rExpr ←
          if subConc.isConstOf ``True then pure (Lean.mkConst ``True)
          else mkForallFVars usedBinders coreBody
        let suffPrf? ← safeTry
          (withLocalDeclD `_hR rExpr fun hR => do
            let rAtX :=
              if subConc.isConstOf ``True then Lean.mkConst ``True.intro
              else mkAppN hR usedBinders
            let hPreAtX := mkAppN hPreAll cand.sharedBinders
            let mp ← withLocalDeclD `_hc1 cand.c1Form fun hc1 => do
              withLocalDeclD `_hp2 cand.pre2 fun hp2 => do
                let hp1 ← mkAppM ``Iff.mpr #[hPreAtX, hp2]
                let c1Res := mkAppN hc1 (cand.sharedBinders.push hp1)
                let subVal := if keepGuard then mkApp rAtX hp1 else rAtX
                let hConcIff := mkApp prfConc subVal
                let c2Res ← mkAppM ``Iff.mp #[hConcIff, c1Res]
                mkLambdaFVars (#[hc1] ++ cand.sharedBinders ++ #[hp2]) c2Res
            let mpr ← withLocalDeclD `_hc2 cand.c2Form fun hc2 => do
              withLocalDeclD `_hp1 cand.pre1 fun hp1 => do
                let hp2 ← mkAppM ``Iff.mp #[hPreAtX, hp1]
                let c2Res := mkAppN hc2 (cand.sharedBinders.push hp2)
                let subVal := if keepGuard then mkApp rAtX hp1 else rAtX
                let hConcIff := mkApp prfConc subVal
                let c1Res ← mkAppM ``Iff.mpr #[hConcIff, c2Res]
                mkLambdaFVars (#[hc2] ++ cand.sharedBinders ++ #[hp1]) c1Res
            let cIff ← mkAppM ``Iff.intro #[mp, mpr]
            let tailIff ← mkIffTrans cIff (← mkIffSymm s2ToC2)
            let rawPrf ← mkIffTrans s1ToC1 tailIff
            return some (← mkLambdaFVars #[hR] rawPrf))
        match suffPrf? with
        | none => return none
        | some suffPrf =>
          let mut ops := opsConc
          if droppedGuard then
            ops := ops.push .rDropSharedPremiseGuard
          else if !preBothTrue then
            ops := ops.push .rFactorSharedPremise
          else
            ops := ops.push .rUnitNorm
          if selectedMultiple then
            ops := ops.push .rSelectAlignmentBranch
          if allComplete && allExactRules ops then
            return none
          evaluateLossyCandidate s1Raw s2Raw rExpr suffPrf ops .logical allComplete sizeCap rawSz "residual_suff_lossy_aligned"

      best? := consider (← buildSymWithSub false) best?
      if best?.isNone then
        best? := consider (← buildSymWithSub true) best?

  -- 3. Direct peeling on canonical and raw pairs
  for (p, q, liftP1, liftP2) in #[(s1Canon, s2Canon, h1Canon, h2Canon), (s1Raw, s2Raw, mkApp (Lean.mkConst ``Iff.refl) s1Raw, mkApp (Lean.mkConst ``Iff.refl) s2Raw)] do
    let (rExpr, subToIff, ops) ← withLCtx {} {} (peelPropIff p q)
    if !(← safeDefEq rExpr (mkIffExpr p q)) then
      let suffPrf? ← safeTry
        (withLocalDeclD `_hR rExpr fun hR => do
          let pqIff := mkApp subToIff hR
          let tailIff ← mkIffTrans pqIff (← mkIffSymm liftP2)
          let rawPrf ← mkIffTrans liftP1 tailIff
          return some (← mkLambdaFVars #[hR] rawPrf))
      if let some suffPrf := suffPrf? then
        best? := consider (← evaluateLossyCandidate s1Raw s2Raw rExpr suffPrf ops .closedIff allComplete sizeCap rawSz "residual_suff_lossy_direct") best?

  return best?

/-! ## Top-Level Non-Intrusive Entrypoint -/

def computeBranchSizeCap (s1Raw s2Raw : Expr) (cands : Array AlignedCandidate) : MetaM Nat := do
  let rawSz := resAstSize (mkIffExpr s1Raw s2Raw)
  let mut cap := rawSz
  for c in cands do
    let preIff ← mkForallFVars c.sharedBinders (mkIffExpr c.pre1 c.pre2)
    let concIff ← mkForallFVars c.sharedBinders (mkIffExpr c.conc1 c.conc2)
    let conBranch := mkAndExpr preIff concIff
    let logBranch ← mkForallFVars c.sharedBinders (mkIffExpr (← mkArrow c.pre1 c.conc1) (← mkArrow c.pre2 c.conc2))
    cap := min cap (min (resAstSize conBranch) (resAstSize logBranch))
  return cap

/-- Only these verdicts receive canonical inputs for residual generation in Engine. -/
def Verdict.isResidualOpen : Verdict → Bool
  | .unknown | .impliesLeftOnly | .impliesRightOnly => true
  | _ => false

/--
Compute `ResidualReduction` strictly post-decision without altering Layer 1 or Layer 2.
When `status == .reduced`, also returns `some (rExpr, suffPrf)` for direct kernel-verified
downstream prover composition (`mkApp suffPrf prfR : s1Raw ↔ s2Raw`).
-/
def computeResidualReduction (s1Raw s2Raw s1Canon s2Canon h1Canon h2Canon : Expr)
    (baseRes : DiffResult) (closedImp? : Option (Bool × Expr) := none)
    (levelAlignComplete : Bool := true) (evidence : Array CandidateEvidence := #[]) :
    TermElabM (ResidualReduction × Option (Expr × Expr)) :=
  withCurrHeartbeats do
    withTheReader Core.Context (fun ctx =>
      { ctx with maxHeartbeats := if ctx.maxHeartbeats == 0 then 0 else max ctx.maxHeartbeats (10000000 * 1000) }) do
  let s1Raw ← instantiateMVars s1Raw
  let s2Raw ← instantiateMVars s2Raw
  let rawSz := resAstSize (mkIffExpr s1Raw s2Raw)

  -- Closed verdicts may carry raw statements and reflexive placeholders.
  -- A diagnostic may never opt these statements into residual generation.
  if baseRes.verdict == .equivalent then
    return ({
      status := .trivialTrue
      residualStmt := some "True"
      rawAstNodes := rawSz
      residualAstNodes := some 1
      alignmentComplete := true
    }, none)

  if !baseRes.verdict.isResidualOpen then
    return ({
      status := .notApplicable
      rawAstNodes := rawSz
      alignmentComplete := true
    }, none)

  let fallback : ResidualReduction := {
    status := .unreduced
    rawAstNodes := rawSz
    alignmentComplete := false
  }

  let res? ← safeTry
    (do
      withAlignedCandidates s1Canon s2Canon fun _ _ cands allComplete => do
        let effComplete := allComplete && levelAlignComplete
        let sizeCap ← computeBranchSizeCap s1Raw s2Raw cands
        let cfg : GenerationOptions := {
          evidence := if ← pass2EntryEnabled "LEANDIFF_REUSE" true then evidence else #[]
          oneWay := ← pass2EntryEnabled "LEANDIFF_ONEWAY" false
          rules := ← readExactRules
          domain := ← readDomainMode
          auditA := ← readAuditA }
        let exact? ← buildExactResidual s1Raw s2Raw h1Canon h2Canon cands effComplete sizeCap rawSz cfg
        let lossy? ← buildLossyResidual s1Raw s2Raw s1Canon s2Canon h1Canon h2Canon cands effComplete closedImp? sizeCap rawSz
        match exact?, lossy? with
        | some (exRes, exExpr, exPrf), some (loRes, _loExpr, _loPrf) =>
          let exSz := exRes.residualAstNodes.getD rawSz
          let loSz := loRes.residualAstNodes.getD rawSz
          let merged :=
            if !exRes.refuted && loSz < exSz then
              { exRes with
                compactLossyStmt     := loRes.residualStmt
                compactLossyAstNodes := loRes.residualAstNodes
                compactLossyOps      := loRes.opsApplied
                compactLossyCert     := loRes.sufficiencyCert }
            else
              exRes
          return some (merged, some (exExpr, exPrf))
        | some (exRes, exExpr, exPrf), none =>
          return some (exRes, some (exExpr, exPrf))
        | none, some (loRes, loExpr, loPrf) =>
          return some (loRes, some (loExpr, loPrf))
        | none, none =>
          return some ({ fallback with alignmentComplete := effComplete }, none))

  let (rr, pair?) :=
    match res? with
    | some p => p
    | none => (fallback, none)
  if !checkResidualExactnessInvariant rr then
    throwError "Residual exactness rule-table invariant violated: {reprStr rr}"
  return (rr, pair?)

/--
Built-in kernel-lifted downstream tactic prover used in `--eval-downstream`
for Control (`s1Raw ↔ s2Raw`) vs Treatment (`Residual R`, lifted via `sufficiencyCert`).
Returns `(tacticName, proofTerm)` ONLY when `verifyInKernel goalType proofTerm` succeeds.
-/
partial def runDownstreamBaselineProver (goalType : Expr) (depth : Nat := 0) :
    TermElabM (Option (String × Expr)) :=
  safeTry do
    warmupExactSearch
    let attempts : Array (String × TacticM Unit × Nat) ← pure #[
      ("intros; rfl", evalTactic (← `(tactic| intros; rfl)), 8000 * 1000),
      ("intros; tauto", evalTactic (← `(tactic| intros; tauto)), 10000 * 1000),
      ("intros; omega", evalTactic (← `(tactic| intros; safe_omega)), 12000 * 1000),
      ("intros; ring", evalTactic (← `(tactic| intros; ring)), 12000 * 1000),
      ("intros; linarith", evalTactic (← `(tactic| intros; linarith)), 12000 * 1000),
      ("intros; norm_num", evalTactic (← `(tactic| intros; norm_num; done)), 12000 * 1000),
      ("intros; simp", evalTactic (← `(tactic| intros; simp; done)), 15000 * 1000),
      ("intros; simp_all", evalTactic (← `(tactic| intros; simp_all)), 15000 * 1000),
      ("intros; aesop", evalTactic (← `(tactic| intros; aesop)), 15000 * 1000),
      ("constructor <;> auto", evalTactic (← `(tactic| intros; constructor <;> (intro h; first | exact h | exact h.symm | tauto | safe_omega | ring | linarith | simp_all | aesop))), 15000 * 1000),
      ("exact?", do evalTactic (← `(tactic| repeat intro)); destructLogicalHypsMeta; evalTactic (← `(tactic| exact?)), exactSearchFixedHeartbeats)
    ]
    for (label, act, hb) in attempts do
      if let some prf ← tryProveWithActionExpr goalType act hb then
        if ← verifyInKernel goalType prf then
          return some (label, prf)
    if depth == 0 && goalType.isAppOfArity ``And 2 then
      let g1 := goalType.getArg! 0
      let g2 := goalType.getArg! 1
      if let some (t1, p1) ← runDownstreamBaselineProver g1 1 then
        if let some (t2, p2) ← runDownstreamBaselineProver g2 1 then
          let prf ← mkAndIntro p1 p2
          if ← verifyInKernel goalType prf then
            return some (s!"and({t1}, {t2})", prf)
    return none

end LeanStatDiff
