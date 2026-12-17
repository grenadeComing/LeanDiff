import LeanStatDiff.Residual.Generate

namespace LeanStatDiff

open Lean Meta Elab Tactic Term

/-- Result record for one Experiment B arm (`direct`, `split`, or `residual`) on `Target_con`. -/
structure ExpBArmResult where
  arm                 : String
  status              : String := "OK"
  numMatchings        : Nat := 0
  alignmentComplete   : Bool := false
  rawIffAstNodes      : Nat := 0
  targetAstNodes      : Nat := 0
  residualAstNodes?   : Option Nat := none
  provedNegT          : Bool := false
  inDomain            : Bool := false
  hasConcreteWitness  : Bool := false
  allBranchesWitnessed: Bool := false
  refuteStatus?       : Option String := none
  refuteSource?       : Option String := none
  domainCheck?        : Option String := none
  refuteWitness?      : Option String := none
  certKind?           : Option String := none
  certTheorem?        : Option String := none
  targetStmt?         : Option String := none
  residualStmt?       : Option String := none
  residualOps         : Array String := #[]
  branchDetails       : Array String := #[]
  setupMs             : Nat := 0
  armMs               : Nat := 0
  error?              : Option String := none
  deriving Inhabited

instance : ToJson ExpBArmResult where
  toJson r := Json.mkObj [
    ("arm", toJson r.arm),
    ("status", toJson r.status),
    ("num_matchings", toJson r.numMatchings),
    ("alignment_complete", toJson r.alignmentComplete),
    ("raw_iff_ast_nodes", toJson r.rawIffAstNodes),
    ("target_ast_nodes", toJson r.targetAstNodes),
    ("residual_ast_nodes", toJson r.residualAstNodes?),
    ("proved_neg_T", toJson r.provedNegT),
    ("in_domain", toJson r.inDomain),
    ("has_concrete_witness", toJson r.hasConcreteWitness),
    ("all_branches_witnessed", toJson r.allBranchesWitnessed),
    ("refute_status", toJson r.refuteStatus?),
    ("refute_source", toJson r.refuteSource?),
    ("domain_check", toJson r.domainCheck?),
    ("refute_witness", toJson r.refuteWitness?),
    ("cert_kind", toJson r.certKind?),
    ("cert_theorem", toJson r.certTheorem?),
    ("target_stmt", toJson r.targetStmt?),
    ("residual_stmt", toJson r.residualStmt?),
    ("residual_ops", toJson r.residualOps),
    ("branch_details", toJson r.branchDetails),
    ("setup_ms", toJson r.setupMs),
    ("arm_ms", toJson r.armMs),
    ("error", toJson r.error?)
  ]

private structure ExpBSplitBranch where
  rawBranch          : Expr
  prfNegBr           : Expr
  usedSpec           : Bool
  inDomain           : Bool
  hasConcreteWitness : Bool
  detail             : String

/--
Evaluate one isolated Experiment B arm (`"direct"`, `"split"`, or `"residual"`) on the exact same
aligned `Target_con` target (`⋁_π ((∀x, Pre₁ ↔ Pre₂) ∧ (∀x, Conc₁ ↔ Conc₂))`) constructed by
`buildExactContractResidual`, returning kernel-checked `¬Target_con` status and exact wall-clock ms.
-/
def evalExpBContractArm (s1 s2 : Expr) (arm : String) (sampleId : String := "") : TermElabM ExpBArmResult :=
  withCurrHeartbeats do
    withTheReader Core.Context (fun ctx =>
      { ctx with maxHeartbeats := if ctx.maxHeartbeats == 0 then 0 else max ctx.maxHeartbeats (10000000 * 1000) }) do
  let tSetup0 ← IO.monoMsNow
  let s1 ← instantiateMVars s1
  let s2 ← instantiateMVars s2
  let s1RawOrig ← generalizeUniverseMVars s1
  let s2RawOrig ← generalizeUniverseMVars s2
  let (s1Raw0, s2Raw0) := alignEntrypointUniverseParams s1RawOrig s2RawOrig
  let (c1, p1) ← canonicalizeStmtWithProof s1Raw0
  let (c2, p2) ← canonicalizeStmtWithProof s2Raw0
  let (bijs, substTrunc) ← discoverBinderLevelSubstsWithStatus c1 c2 false
  let lvlComp := !substTrunc
  let (s1Raw, s1Canon, h1Canon, s2Raw, s2Canon, h2Canon) :=
    match bijs[0]? with
    | some (_, c2Ren, .exactOrBijective) =>
      if c2Ren != c2 then
        match instantiateRawAndCanon s2Raw0 c2 p2 c2Ren with
        | some (s2RR, h2CR) => (s1Raw0, c1, p1, s2RR, c2Ren, h2CR)
        | none => (s1Raw0, c1, p1, s2Raw0, c2, p2)
      else
        (s1Raw0, c1, p1, s2Raw0, c2, p2)
    | _ => (s1Raw0, c1, p1, s2Raw0, c2, p2)
  let rawIff := mkIffExpr s1Raw s2Raw
  let rawSz := resAstSize rawIff

  let res? ← safeTry
    (withAlignedCandidates s1Canon s2Canon fun _ _ cands allComplete => do
      let effComplete := allComplete && lvlComp
      if !effComplete || cands.isEmpty then
        let tSetup1 ← IO.monoMsNow
        return some ({
          arm, status := "NO_COMPLETE_ALIGNMENT", numMatchings := cands.size,
          alignmentComplete := effComplete, rawIffAstNodes := rawSz,
          setupMs := tSetup1 - tSetup0
        } : ExpBArmResult)
      if !cands.all (fun c => c.tcRel == .equivalent && c.s1IffC1?.isSome && c.s2IffC2?.isSome) then
        let tSetup1 ← IO.monoMsNow
        return some ({
          arm, status := "INELIGIBLE_CANDIDATES", numMatchings := cands.size,
          alignmentComplete := effComplete, rawIffAstNodes := rawSz,
          setupMs := tSetup1 - tSetup0
        } : ExpBArmResult)

      let mut rawBranches : Array (AlignedCandidate × Expr × Expr × Expr × Expr) := #[]
      for cand in cands do
        let preIff ← mkForallFVars cand.sharedBinders (mkIffExpr cand.pre1 cand.pre2)
        let concIff ← mkForallFVars cand.sharedBinders (mkIffExpr cand.conc1 cand.conc2)
        let rawBr := mkAndExpr preIff concIff
        let some rawToTarget ← buildBranchToRawIff s1Raw s2Raw h1Canon h2Canon cand rawBr | do
          let tSetup1 ← IO.monoMsNow
          return some ({
            arm, status := "BRANCH_LIFT_FAILED", numMatchings := cands.size,
            alignmentComplete := effComplete, rawIffAstNodes := rawSz,
            setupMs := tSetup1 - tSetup0
          } : ExpBArmResult)
        rawBranches := rawBranches.push (cand, preIff, concIff, rawBr, rawToTarget)

      let orPairs := rawBranches.map fun (_, _, _, rawBr, rawToTarget) => (rawBr, rawToTarget)
      let (targetCon, _targetToRaw) ← mkOrElimArray orPairs rawIff
      let targetSz := resAstSize targetCon
      let targetPp := toString (← ppExpr targetCon)
      let sizeCap ← computeBranchSizeCap s1Raw s2Raw cands
      let tSetup1 ← IO.monoMsNow
      let setupMs := tSetup1 - tSetup0
      let enablePass2 ← pass2EntryEnabled "LEANDIFF_PASS2_RESIDUAL" true

      if arm == "direct" then
        IO.println s!"@@ARM_START {sampleId} direct"
        (← IO.getStdout).flush
        let t0 ← IO.monoMsNow
        let mut provedNegT := false
        let mut inDomain := false
        let mut hasConcreteWitness := false
        let mut refuteStatus? : Option String := none
        let mut refuteWitness? : Option String := none
        let mut certKind? : Option String := none
        let mut certTheorem? : Option String := none
        if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegT) ← tryRefuteStatementWithSpecDetailed targetCon (enablePass2 := enablePass2) then
          let targetEff := if usedSpec then groundLevelParamsToZero targetCon else targetCon
          let negGoal := mkApp (Lean.mkConst ``Not) targetEff
          if let some kc ← mkKernelCert "exp_b_direct_neg_target" negGoal prfNegT then
            provedNegT := true
            hasConcreteWitness := !wAssigns.isEmpty
            refuteWitness? := some wLbl
            certKind? := some kc.certKind
            certTheorem? := some kc.theoremType
            let rawDatas : Array ExactBranchData := rawBranches.map fun (cand, preIff, concIff, rawBr, rawToTarget) => {
              rawBranch := rawBr, rawToTarget := rawToTarget, rBranch := rawBr,
              brEqv := mkApp (Lean.mkConst ``Iff.refl) rawBr, ops := #[],
              refutePrf? := none, cand? := some cand,
              hasPreComponent := true, hasConcComponent := true,
              rPreExpr? := some preIff, rConcExpr? := some concIff
            }
            inDomain ← isContractRefutationInDomain rawDatas wbVals
            refuteStatus? := some (if inDomain then "REFUTED_IN_DOMAIN" else "REFUTED_OFF_DOMAIN")
        let t1 ← IO.monoMsNow
        return some ({
          arm, status := "OK", numMatchings := cands.size, alignmentComplete := effComplete,
          rawIffAstNodes := rawSz, targetAstNodes := targetSz,
          provedNegT, inDomain, hasConcreteWitness, refuteStatus?, refuteWitness?, certKind?, certTheorem?,
          targetStmt? := some targetPp, setupMs, armMs := t1 - t0
        } : ExpBArmResult)

      else if arm == "split" then
        IO.println s!"@@ARM_START {sampleId} split"
        (← IO.getStdout).flush
        let t0 ← IO.monoMsNow
        let mut solvedBranches : Array ExpBSplitBranch := #[]
        let mut details : Array String := #[]
        let mut allSolved := true
        for idx in [0:rawBranches.size] do
          let (cand, preIff, concIff, rawBr, _) := rawBranches[idx]!
          let mut brSolved? : Option ExpBSplitBranch := none
          if let some (_, usedSpec, wLbl, wAssigns, _wbVals, prfNegPre) ← tryRefuteStatementWithSpecDetailed preIff (enablePass2 := enablePass2) then
            let rawBrEff := if usedSpec then groundLevelParamsToZero rawBr else rawBr
            let prfNegBr ← withLocalDeclD `_hBr rawBrEff fun hBr => do
              let hL ← mkAppM ``And.left #[hBr]
              mkLambdaFVars #[hBr] (mkApp prfNegPre hL)
            brSolved? := some {
              rawBranch := rawBr, prfNegBr, usedSpec, inDomain := true,
              hasConcreteWitness := !wAssigns.isEmpty,
              detail := s!"m{idx}:premise:{wLbl}"
            }
          else if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegConc) ← tryRefuteStatementWithSpecDetailed concIff (enablePass2 := enablePass2) then
            let rawBrEff := if usedSpec then groundLevelParamsToZero rawBr else rawBr
            let prfNegBr ← withLocalDeclD `_hBr rawBrEff fun hBr => do
              let hR ← mkAppM ``And.right #[hBr]
              mkLambdaFVars #[hBr] (mkApp prfNegConc hR)
            let okDom ← verifyWitnessSatisfiesCandPre cand wbVals
            let domTag := if okDom then "in_domain" else "off_domain"
            brSolved? := some {
              rawBranch := rawBr, prfNegBr, usedSpec, inDomain := okDom,
              hasConcreteWitness := !wAssigns.isEmpty,
              detail := s!"m{idx}:conclusion({domTag}):{wLbl}"
            }
          match brSolved? with
          | some sb =>
            solvedBranches := solvedBranches.push sb
            details := details.push sb.detail
          | none =>
            details := details.push s!"m{idx}:open"
            allSolved := false
            break

        let mut provedNegT := false
        let mut inDomain := false
        let mut hasConcreteWitness := false
        let mut refuteStatus? : Option String := none
        let mut refuteWitness? : Option String := none
        let mut certKind? : Option String := none
        let mut certTheorem? : Option String := none
        if allSolved && solvedBranches.size == rawBranches.size then
          let anySpec := solvedBranches.any (·.usedSpec)
          let items := solvedBranches.map fun sb =>
            let bExpr := if anySpec then groundLevelParamsToZero sb.rawBranch else sb.rawBranch
            let bPrf := if anySpec && !sb.usedSpec then groundLevelParamsToZero sb.prfNegBr else sb.prfNegBr
            (bExpr, bPrf)
          let (builtTarget, prfNegTarget) ← mkOrElimArray items (Lean.mkConst ``False)
          let expectedTarget := if anySpec then groundLevelParamsToZero targetCon else targetCon
          if ← safeDefEq builtTarget expectedTarget then
            let negGoal := mkApp (Lean.mkConst ``Not) expectedTarget
            if let some kc ← mkKernelCert "exp_b_split_neg_target" negGoal prfNegTarget then
              provedNegT := true
              inDomain := solvedBranches.all (·.inDomain)
              hasConcreteWitness := solvedBranches.all (·.hasConcreteWitness)
              refuteStatus? := some (if inDomain then "REFUTED_IN_DOMAIN" else "REFUTED_OFF_DOMAIN")
              refuteWitness? := some (String.intercalate " ; " details.toList)
              certKind? := some kc.certKind
              certTheorem? := some kc.theoremType
        let t1 ← IO.monoMsNow
        return some ({
          arm, status := "OK", numMatchings := cands.size, alignmentComplete := effComplete,
          rawIffAstNodes := rawSz, targetAstNodes := targetSz,
          provedNegT, inDomain, hasConcreteWitness, refuteStatus?, refuteWitness?, certKind?, certTheorem?,
          targetStmt? := some targetPp, branchDetails := details, setupMs, armMs := t1 - t0
        } : ExpBArmResult)

      else if arm == "residual" then
        IO.println s!"@@ARM_START {sampleId} residual"
        (← IO.getStdout).flush
        let t0 ← IO.monoMsNow
        let exact? ← buildExactContractResidual s1Raw s2Raw h1Canon h2Canon cands effComplete sizeCap rawSz
        let t1 ← IO.monoMsNow
        match exact? with
        | some (rr, _rExpr, _suffPrf) =>
          let provedNegT := rr.exactRefuteCert.isSome
          let inDomain := rr.refuted
          let hasConcreteWitness := provedNegT && !rr.refuteAssignments.isEmpty
          return some ({
            arm, status := "OK", numMatchings := cands.size, alignmentComplete := effComplete,
            rawIffAstNodes := rawSz, targetAstNodes := targetSz,
            residualAstNodes? := rr.residualAstNodes,
            provedNegT, inDomain, hasConcreteWitness,
            allBranchesWitnessed := rr.allBranchesWitnessed,
            refuteStatus? := rr.refuteStatus,
            refuteSource? := rr.refuteSource,
            domainCheck? := rr.domainCheck,
            refuteWitness? := rr.refuteWitness,
            certKind? := rr.exactRefuteCert.map (·.certKind),
            certTheorem? := rr.exactRefuteCert.map (·.theoremType),
            targetStmt? := some targetPp,
            residualStmt? := rr.residualStmt,
            residualOps := rr.opsApplied,
            branchDetails := rr.refuteDetails,
            setupMs, armMs := t1 - t0
          } : ExpBArmResult)
        | none =>
          return some ({
            arm, status := "NO_EXACT_RESIDUAL", numMatchings := cands.size, alignmentComplete := effComplete,
            rawIffAstNodes := rawSz, targetAstNodes := targetSz,
            targetStmt? := some targetPp, setupMs, armMs := t1 - t0
          } : ExpBArmResult)
      else
        return some ({
          arm, status := "UNKNOWN_ARM", error? := some s!"Unknown arm: {arm}", setupMs
        } : ExpBArmResult))

  match res? with
  | some r => return r
  | none =>
    let t1 ← IO.monoMsNow
    return {
      arm, status := "SETUP_FAILED", rawIffAstNodes := rawSz, setupMs := t1 - tSetup0
    }

end LeanStatDiff
