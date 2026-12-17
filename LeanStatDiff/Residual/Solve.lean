import LeanStatDiff.Residual.Rules

namespace LeanStatDiff

open Lean Meta Elab Tactic Term

private def verifyWitnessSatisfiesBindersPre (sharedBinders : Array Expr) (preConj : Expr)
    (wbVals : Array WitnessBinderVal) : TermElabM Bool :=
  safeTryBool do
    let neededBinders ← collectNeededBinders sharedBinders #[preConj]
    let mut neededSet : Std.HashSet FVarId := {}
    for fv in neededBinders do
      neededSet := neededSet.insert fv.fvarId!
    if !neededBinders.isEmpty && wbVals.isEmpty then
      return false
    let mut usedWb := Array.replicate wbVals.size false
    let mut substFrom : Array Expr := #[]
    let mut substTo : Array Expr := #[]
    for fv in sharedBinders do
      if neededSet.contains fv.fvarId! then
        let decl ← fv.fvarId!.getDecl
        let expectedTy := decl.type.replaceFVars substFrom substTo
        if decl.binderInfo == .instImplicit then
          let mut matchedInst? : Option Expr := none
          for j in [0:wbVals.size] do
            if !usedWb[j]! && matchedInst?.isNone && wbVals[j]!.binderInfo == .instImplicit then
              let wTy ← inferType wbVals[j]!.val
              if ← safeDefEq wTy expectedTy then
                usedWb := usedWb.set! j true
                matchedInst? := some wbVals[j]!.val
          match matchedInst? with
          | some instVal =>
            substFrom := substFrom.push fv
            substTo := substTo.push instVal
          | none =>
            match ← withoutModifyingState (trySynthInstance expectedTy) with
            | .some instVal =>
              substFrom := substFrom.push fv
              substTo := substTo.push instVal
            | _ => return false
        else
          let mut matchedVal? : Option Expr := none
          -- Pass 1: exact `userName` + non-instImplicit + defEq instantiated type
          for j in [0:wbVals.size] do
            if !usedWb[j]! && matchedVal?.isNone && wbVals[j]!.binderInfo != .instImplicit &&
               wbVals[j]!.userName == decl.userName then
              let wTy ← inferType wbVals[j]!.val
              if ← safeDefEq wTy expectedTy then
                usedWb := usedWb.set! j true
                matchedVal? := some wbVals[j]!.val
          -- Pass 2 fallback: erased macro scopes on `userName` + non-instImplicit + defEq type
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
          | none => return false
    let preInst := preConj.replaceFVars substFrom substTo
    if preInst.hasFVar || preInst.hasLooseBVars then
      return false
    withLCtx {} {} do
      if let some (prf, _) ← tryProveGoalExpr preInst .full then
        return ← verifyInKernel preInst prf
      return false

private def verifyWitnessSatisfiesBindersPreDetailed (sharedBinders : Array Expr) (preConj : Expr)
    (wbVals : Array WitnessBinderVal) : TermElabM (Bool × String) := do
  let res? ← safeTry do
    let neededBinders ← collectNeededBinders sharedBinders #[preConj]
    let mut neededSet : Std.HashSet FVarId := {}
    for fv in neededBinders do
      neededSet := neededSet.insert fv.fvarId!
    if !neededBinders.isEmpty && wbVals.isEmpty then
      return some (false, "no_assignment")
    let mut usedWb := Array.replicate wbVals.size false
    let mut substFrom : Array Expr := #[]
    let mut substTo : Array Expr := #[]
    for fv in sharedBinders do
      if neededSet.contains fv.fvarId! then
        let decl ← fv.fvarId!.getDecl
        let expectedTy := decl.type.replaceFVars substFrom substTo
        if decl.binderInfo == .instImplicit then
          let mut matchedInst? : Option Expr := none
          for j in [0:wbVals.size] do
            if !usedWb[j]! && matchedInst?.isNone && wbVals[j]!.binderInfo == .instImplicit then
              let wTy ← inferType wbVals[j]!.val
              if ← safeDefEq wTy expectedTy then
                usedWb := usedWb.set! j true
                matchedInst? := some wbVals[j]!.val
          match matchedInst? with
          | some instVal =>
            substFrom := substFrom.push fv
            substTo := substTo.push instVal
          | none =>
            match ← withoutModifyingState (trySynthInstance expectedTy) with
            | .some instVal =>
              substFrom := substFrom.push fv
              substTo := substTo.push instVal
            | _ => return some (false, "incomplete_assignment")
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
          | none => return some (false, "incomplete_assignment")
    let preInst := preConj.replaceFVars substFrom substTo
    if preInst.hasFVar || preInst.hasLooseBVars then
      return some (false, "incomplete_assignment")
    withLCtx {} {} do
      if let some (prf, _) ← tryProveGoalExpr preInst .full then
        if ← verifyInKernel preInst prf then
          return some (true, "verified_shared")
      let negPre := mkApp (Lean.mkConst ``Not) preInst
      if let some (negPrf, _) ← tryProveGoalExpr negPre .full then
        if ← verifyInKernel negPre negPrf then
          return some (false, "proved_outside")
      return some (false, "unproved")
  return res?.getD (false, "unproved")

private def verifyWitnessSatisfiesCandPreDetailed (cand : AlignedCandidate) (wbVals : Array WitnessBinderVal) :
    TermElabM (Bool × String) := do
  if cand.pre1.isConstOf ``True && cand.pre2.isConstOf ``True then
    return (true, "verified_shared")
  let preConj := mkAndExpr cand.pre1 cand.pre2
  let (ok1, tag1) ← verifyWitnessSatisfiesBindersPreDetailed cand.sharedBinders preConj wbVals
  if ok1 then
    return (true, tag1)
  let fallback? ← safeTry do
    let closedPre ← mkForallFVars cand.sharedBinders preConj
    if (collectLevelParams {} closedPre).params.isEmpty then
      return none
    let closedPre0 := groundLevelParamsToZero closedPre
    if closedPre0 == closedPre then
      return none
    forallBoundedTelescope closedPre0 (some cand.sharedBinders.size) fun binders0 preConj0 => do
      if binders0.size != cand.sharedBinders.size then
        return none
      return some (← verifyWitnessSatisfiesBindersPreDetailed binders0 preConj0 wbVals)
  match fallback? with
  | some (ok2, tag2) => if ok2 then return (true, tag2) else return (false, tag2)
  | none => return (false, tag1)

/-- Verify that concrete witness binder values `wbVals` make `cand.pre1 ∧ cand.pre2` kernel-provable (no re-search). -/
def verifyWitnessSatisfiesCandPre (cand : AlignedCandidate) (wbVals : Array WitnessBinderVal) :
    TermElabM Bool :=
  safeTryBool do
    if cand.pre1.isConstOf ``True && cand.pre2.isConstOf ``True then
      return true
    let preConj := mkAndExpr cand.pre1 cand.pre2
    if ← verifyWitnessSatisfiesBindersPre cand.sharedBinders preConj wbVals then
      return true
    let closedPre ← mkForallFVars cand.sharedBinders preConj
    if (collectLevelParams {} closedPre).params.isEmpty then
      return false
    let closedPre0 := groundLevelParamsToZero closedPre
    if closedPre0 == closedPre then
      return false
    forallBoundedTelescope closedPre0 (some cand.sharedBinders.size) fun binders0 preConj0 => do
      if binders0.size != cand.sharedBinders.size then
        return false
      verifyWitnessSatisfiesBindersPre binders0 preConj0 wbVals

private structure ExactBranchRefute where
  rawBranch   : Expr
  prfNegRaw   : Expr
  usedSpec    : Bool
  inDomain    : Bool
  domainTag   : String
  wLbl        : String
  wAssigns    : Array BindingAssignment
  wbVals      : Array WitnessBinderVal
  source      : String
  usedRawFb   : Bool := false

/-- Lift `prfNegSub` (of type `¬rPre` or `¬rConc`) through `hSubEqv : rawSub ↔ rSub` to `¬(rawPre ∧ rawConc)`. -/
private def liftReducedCompNegToRawBranch (rawBranch hSubEqv prfNegSub : Expr) (isLeft : Bool) (usedSpec : Bool) :
    TermElabM (Option Expr) :=
  safeTry do
    let rawBrEff := if usedSpec then groundLevelParamsToZero rawBranch else rawBranch
    let hSubEff := if usedSpec then groundLevelParamsToZero hSubEqv else hSubEqv
    withLocalDeclD `_hBr rawBrEff fun hBr => do
      let hProj ← mkAppM (if isLeft then ``And.left else ``And.right) #[hBr]
      let hSub ← mkAppM ``Iff.mp #[hSubEff, hProj]
      mkLambdaFVars #[hBr] (mkApp prfNegSub hSub)

/-- Lift `prfNegRawSub` (of type `¬rawPre` or `¬rawConc`) directly to `¬(rawPre ∧ rawConc)`. -/
private def liftRawCompNegToRawBranch (rawBranch prfNegRawSub : Expr) (isLeft : Bool) (usedSpec : Bool) :
    TermElabM (Option Expr) :=
  safeTry do
    let rawBrEff := if usedSpec then groundLevelParamsToZero rawBranch else rawBranch
    withLocalDeclD `_hBr rawBrEff fun hBr => do
      let hProj ← mkAppM (if isLeft then ``And.left else ``And.right) #[hBr]
      mkLambdaFVars #[hBr] (mkApp prfNegRawSub hProj)

/-- Assemble `⊢ ¬targetExpr` from per-branch `¬rawBranch` proofs via `Or.elim` and verify in Lean kernel. -/
private def assembleNegTargetConCert (branchRefutes : Array ExactBranchRefute) (targetExpr : Expr)
    (certKind : String) : TermElabM (Option KernelCert) :=
  safeTry do
    if branchRefutes.isEmpty then return none
    let anySpec := branchRefutes.any (·.usedSpec)
    let items := branchRefutes.map fun br =>
      let bExpr := if anySpec then groundLevelParamsToZero br.rawBranch else br.rawBranch
      let bPrf := if anySpec && !br.usedSpec then groundLevelParamsToZero br.prfNegRaw else br.prfNegRaw
      (bExpr, bPrf)
    let (builtTarget, prfNegTarget) ← mkOrElimArray items (Lean.mkConst ``False)
    let expectedTarget := if anySpec then groundLevelParamsToZero targetExpr else targetExpr
    if !(← safeDefEq builtTarget expectedTarget) then
      return none
    let negGoal := mkApp (Lean.mkConst ``Not) expectedTarget
    mkKernelCert certKind negGoal prfNegTarget

/-- Lift single-survivor reduced component refutation directly via `exactPrf : rExpr ↔ targetExpr`. -/
private def liftSingleSurvivorReducedRefutation (rExpr targetExpr exactPrf prfNegComp : Expr)
    (hasPre hasConc isLeft usedSpec : Bool) : TermElabM (Option KernelCert) :=
  safeTry do
    let targetEff := if usedSpec then groundLevelParamsToZero targetExpr else targetExpr
    let exactPrfEff := if usedSpec then groundLevelParamsToZero exactPrf else exactPrf
    let negTargetGoal := mkApp (Lean.mkConst ``Not) targetEff
    let negTargetPrf ← withLocalDeclD `_hT targetEff fun hT => do
      let hR ← mkAppM ``Iff.mpr #[exactPrfEff, hT]
      let hSub ←
        if hasPre && hasConc then
          mkAppM (if isLeft then ``And.left else ``And.right) #[hR]
        else
          pure hR
      mkLambdaFVars #[hT] (mkApp prfNegComp hSub)
    let _ := rExpr
    mkKernelCert "residual_refuted_exact_target" negTargetGoal negTargetPrf

/-- Try to refute one surviving contract branch `b` recursively (reduced pre → raw pre fallback → reduced conc → raw conc fallback → P0 definitional reconstruction → P1 domain-constrained re-search),
    enforcing strict domain validity (`pre1 ∧ pre2`) on conclusion refutations. -/
private def refuteContractBranchRecursive (b : ExactBranchData) (idx : Nat)
    (enablePass2 : Bool) (enableRawFallback : Bool)
    (enableDefReconstruct : Bool := false) (enableDomainResearch : Bool := false) :
    TermElabM (Option ExactBranchRefute) := do
  if let some prf := b.refutePrf? then
    let prReason := b.pruneReason?.getD "pruned_in_domain"
    let dTag := if prReason == "pruned_premise" then "premise_separation" else "verified_shared"
    return some {
      rawBranch := b.rawBranch, prfNegRaw := prf, usedSpec := false,
      inDomain := true, domainTag := dTag, wLbl := s!"m{idx}:{prReason}", wAssigns := #[], wbVals := #[],
      source := prReason, usedRawFb := false
    }

  -- 1. Reduced premise component `rPre` (premise separation is always in-domain)
  if b.hasPreComponent then
    if let (some rPre, some hPreEqv) := (b.rPreExpr?, b.hPreEqv?) then
      if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegRPre) ←
          tryRefuteStatementWithSpecDetailed rPre (enablePass2 := enablePass2) then
        if let some prfNegRaw ← liftReducedCompNegToRawBranch b.rawBranch hPreEqv prfNegRPre true usedSpec then
          return some {
            rawBranch := b.rawBranch, prfNegRaw, usedSpec, inDomain := true,
            domainTag := "premise_separation",
            wLbl, wAssigns, wbVals, source := "residual_pre", usedRawFb := false
          }

  -- 2. Original premise component fallback `rawPre` (only if reduced premise changed it)
  if enableRawFallback && b.hasPreComponent then
    if let some rawPre := b.rawPreExpr? then
      let differs := match b.rPreExpr? with | some rp => rp != rawPre | none => true
      if differs then
        if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegRawPre) ←
            tryRefuteStatementWithSpecDetailed rawPre (enablePass2 := enablePass2) then
          if let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch prfNegRawPre true usedSpec then
            return some {
              rawBranch := b.rawBranch, prfNegRaw, usedSpec, inDomain := true,
              domainTag := "premise_separation",
              wLbl, wAssigns, wbVals, source := "raw_pre_fallback", usedRawFb := true
            }

  let mut bestOffDomain? : Option ExactBranchRefute := none

  -- 3. Reduced conclusion component `rConc` (requires `pre1 ∧ pre2` for in-domain)
  if b.hasConcComponent then
    if let (some rConc, some hConcEqv) := (b.rConcExpr?, b.hConcEqv?) then
      if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegRConc) ←
          tryRefuteStatementWithSpecDetailed rConc (enablePass2 := enablePass2) then
        if let some prfNegRaw ← liftReducedCompNegToRawBranch b.rawBranch hConcEqv prfNegRConc false usedSpec then
          let (okDom, domTag) ← match b.cand? with
            | some c => verifyWitnessSatisfiesCandPreDetailed c wbVals
            | none => pure (false, "unproved")
          let recRes : ExactBranchRefute := {
            rawBranch := b.rawBranch, prfNegRaw, usedSpec, inDomain := okDom,
            domainTag := domTag,
            wLbl, wAssigns, wbVals, source := "residual_conc", usedRawFb := false
          }
          if okDom then
            return some recRes
          else
            bestOffDomain? := some recRes

  -- 4. Original conclusion component fallback `rawConc` (only if reduced conclusion changed it)
  if enableRawFallback && b.hasConcComponent then
    if let some rawConc := b.rawConcExpr? then
      let differs := match b.rConcExpr? with | some rc => rc != rawConc | none => true
      if differs then
        if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegRawConc) ←
            tryRefuteStatementWithSpecDetailed rawConc (enablePass2 := enablePass2) then
          if let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch prfNegRawConc false usedSpec then
            let (okDom, domTag) ← match b.cand? with
              | some c => verifyWitnessSatisfiesCandPreDetailed c wbVals
              | none => pure (false, "unproved")
            let recRes : ExactBranchRefute := {
              rawBranch := b.rawBranch, prfNegRaw, usedSpec, inDomain := okDom,
              domainTag := domTag,
              wLbl, wAssigns, wbVals, source := "raw_conc_fallback", usedRawFb := true
            }
            if okDom then
              return some recRes
            else if bestOffDomain?.isNone then
              bestOffDomain? := some recRes

  -- 5. P0: Definitional witness reconstruction (no new non-definitional search)
  if enableDefReconstruct && b.hasConcComponent then
    if let (some cand, some rawConc) := (b.cand?, b.rawConcExpr?) then
      let seedWb := match bestOffDomain? with | some off => off.wbVals | none => #[]
      if let some rr ← tryReconstructConclusionWithDefs cand rawConc seedWb then
        if let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch rr.prfNegComp false rr.usedSpec then
          return some {
            rawBranch := b.rawBranch, prfNegRaw, usedSpec := rr.usedSpec, inDomain := true,
            domainTag := rr.domainTag, wLbl := rr.wLbl, wAssigns := rr.wAssigns,
            wbVals := rr.wbVals, source := rr.source, usedRawFb := true
          }

  -- 6. P1: Domain-constrained re-search (P1a definitional premise, P1b shared-domain conclusion `G_π`)
  if enableDomainResearch then
    if b.hasPreComponent then
      if let (some cand, some rawPre) := (b.cand?, b.rawPreExpr?) then
        if let some rr ← tryDomainResearchPremise cand rawPre enablePass2 then
          if let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch rr.prfNegComp true rr.usedSpec then
            return some {
              rawBranch := b.rawBranch, prfNegRaw, usedSpec := rr.usedSpec, inDomain := true,
              domainTag := rr.domainTag, wLbl := rr.wLbl, wAssigns := rr.wAssigns,
              wbVals := rr.wbVals, source := rr.source, usedRawFb := true
            }
    if b.hasConcComponent then
      if let (some cand, some rawConc) := (b.cand?, b.rawConcExpr?) then
        if let some rr ← tryDomainResearchConclusion cand rawConc enablePass2 (requireDefs := bestOffDomain?.isNone) then
          if let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch rr.prfNegComp false rr.usedSpec then
            return some {
              rawBranch := b.rawBranch, prfNegRaw, usedSpec := rr.usedSpec, inDomain := true,
              domainTag := rr.domainTag, wLbl := rr.wLbl, wAssigns := rr.wAssigns,
              wbVals := rr.wbVals, source := rr.source, usedRawFb := true
            }

  return bestOffDomain?

/-- Recursive contract-residual refuter with exact `R ↔ T` lifting (single-survivor) and
    multi-matching `Or.elim` disjunction refutation plus optional original-component fallback,
    P0 definitional reconstruction, and P1 domain-constrained re-search. -/
def certifyExactContractRefutationRecursive
    (cleanDatas : Array ExactBranchData) (rExpr targetExpr exactPrf : Expr)
    (enablePass2 : Bool) (enableRawFallback : Bool)
    (enableDefReconstruct : Bool := false) (enableDomainResearch : Bool := false) :
    TermElabM (Bool × Option String × Option String × Option String × Option String × Array BindingAssignment × Bool × Option KernelCert × Array String) := do
  let survivors := cleanDatas.filter (·.refutePrf?.isNone)
  if survivors.isEmpty then
    return (false, none, none, none, none, #[], false, none, #[])

  -- Fast path: single surviving branch (most common: `rPre`, `rConc`, or `rPre ∧ rConc`).
  -- Reduced components lift directly through `exactPrf : rExpr ↔ targetExpr`; raw fallbacks lift via `cleanDatas`.
  if survivors.size == 1 then
    let mut survIdx : Nat := 0
    let mut prunedDetails : Array String := #[]
    for idx in [0:cleanDatas.size] do
      let bd := cleanDatas[idx]!
      if bd.refutePrf?.isSome then
        let prReason := bd.pruneReason?.getD "pruned_in_domain"
        let dTag := if prReason == "pruned_premise" then "premise_separation" else "verified_shared"
        prunedDetails := prunedDetails.push s!"m{idx}:{prReason}({dTag})"
      else
        survIdx := idx
    let b := survivors[0]!
    let mut bestOff? : Option (String × String × String × Array BindingAssignment × Array WitnessBinderVal × KernelCert × Array String) := none

    -- 1. Reduced premise `rPre` via `R ↔ T`
    if b.hasPreComponent then
      if let some rPre := b.rPreExpr? then
        if let some (_, usedSpec, wLbl, wAssigns, _wbVals, prfNegRPre) ←
            tryRefuteStatementWithSpecDetailed rPre (enablePass2 := enablePass2) then
          if let some kc ← liftSingleSurvivorReducedRefutation rExpr targetExpr exactPrf prfNegRPre
              b.hasPreComponent b.hasConcComponent true usedSpec then
            if let some srcs := extractPass2SourcesFromLabel wLbl then
              recordPass2CertVerified srcs
            let dets := prunedDetails.push s!"m{survIdx}:residual_pre(premise_separation):{wLbl}"
            return (true, some "REFUTED_IN_DOMAIN", some "residual_pre", some "premise_separation",
              some wLbl, wAssigns, !wAssigns.isEmpty, some kc, dets)
          else if (extractPass2SourcesFromLabel wLbl).isSome then
            recordPass2CertLiftFailure

    -- 2. Original premise fallback `rawPre`
    if enableRawFallback && b.hasPreComponent then
      if let some rawPre := b.rawPreExpr? then
        let differs := match b.rPreExpr? with | some rp => rp != rawPre | none => true
        if differs then
          if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegRawPre) ←
              tryRefuteStatementWithSpecDetailed rawPre (enablePass2 := enablePass2) then
            if let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch prfNegRawPre true usedSpec then
              let mut allBr : Array ExactBranchRefute := #[]
              for idx in [0:cleanDatas.size] do
                let bd := cleanDatas[idx]!
                if let some dp := bd.refutePrf? then
                  let prReason := bd.pruneReason?.getD "pruned_in_domain"
                  let dTag := if prReason == "pruned_premise" then "premise_separation" else "verified_shared"
                  allBr := allBr.push {
                    rawBranch := bd.rawBranch, prfNegRaw := dp, usedSpec := false,
                    inDomain := true, domainTag := dTag, wLbl := s!"m{idx}:{prReason}", wAssigns := #[], wbVals := #[],
                    source := prReason, usedRawFb := false
                  }
                else
                  allBr := allBr.push {
                    rawBranch := bd.rawBranch, prfNegRaw, usedSpec, inDomain := true,
                    domainTag := "premise_separation",
                    wLbl, wAssigns, wbVals, source := "raw_pre_fallback", usedRawFb := true
                  }
              if let some kc ← assembleNegTargetConCert allBr targetExpr "residual_refuted_raw_fallback" then
                if let some srcs := extractPass2SourcesFromLabel wLbl then
                  recordPass2CertVerified srcs
                let dets := prunedDetails.push s!"m{survIdx}:raw_pre_fallback(premise_separation):{wLbl}"
                return (true, some "REFUTED_IN_DOMAIN", some "raw_pre_fallback", some "premise_separation",
                  some wLbl, wAssigns, !wAssigns.isEmpty, some kc, dets)

    -- 3. Reduced conclusion `rConc` via `R ↔ T` (strict domain check!)
    if b.hasConcComponent then
      if let some rConc := b.rConcExpr? then
        if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegRConc) ←
            tryRefuteStatementWithSpecDetailed rConc (enablePass2 := enablePass2) then
          if let some kc ← liftSingleSurvivorReducedRefutation rExpr targetExpr exactPrf prfNegRConc
              b.hasPreComponent b.hasConcComponent false usedSpec then
            let (okDom, domTag) ← match b.cand? with
              | some c => verifyWitnessSatisfiesCandPreDetailed c wbVals
              | none => pure (false, "unproved")
            if let some srcs := extractPass2SourcesFromLabel wLbl then
              recordPass2CertVerified srcs
            let dets := prunedDetails.push s!"m{survIdx}:residual_conc({domTag}):{wLbl}"
            if okDom then
              return (true, some "REFUTED_IN_DOMAIN", some "residual_conc", some domTag,
                some wLbl, wAssigns, !wAssigns.isEmpty, some kc, dets)
            else
              bestOff? := some ("residual_conc", domTag, wLbl, wAssigns, wbVals, kc, dets)
          else if (extractPass2SourcesFromLabel wLbl).isSome then
            recordPass2CertLiftFailure

    -- 4. Original conclusion fallback `rawConc` (strict domain check!)
    if enableRawFallback && b.hasConcComponent then
      if let some rawConc := b.rawConcExpr? then
        let differs := match b.rConcExpr? with | some rc => rc != rawConc | none => true
        if differs then
          if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegRawConc) ←
              tryRefuteStatementWithSpecDetailed rawConc (enablePass2 := enablePass2) then
            if let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch prfNegRawConc false usedSpec then
              let mut allBr : Array ExactBranchRefute := #[]
              for idx in [0:cleanDatas.size] do
                let bd := cleanDatas[idx]!
                if let some dp := bd.refutePrf? then
                  let prReason := bd.pruneReason?.getD "pruned_in_domain"
                  let dTag := if prReason == "pruned_premise" then "premise_separation" else "verified_shared"
                  allBr := allBr.push {
                    rawBranch := bd.rawBranch, prfNegRaw := dp, usedSpec := false,
                    inDomain := true, domainTag := dTag, wLbl := s!"m{idx}:{prReason}", wAssigns := #[], wbVals := #[],
                    source := prReason, usedRawFb := false
                  }
                else
                  allBr := allBr.push {
                    rawBranch := bd.rawBranch, prfNegRaw, usedSpec, inDomain := false,
                    domainTag := "unproved",
                    wLbl, wAssigns, wbVals, source := "raw_conc_fallback", usedRawFb := true
                  }
              if let some kc ← assembleNegTargetConCert allBr targetExpr "residual_refuted_raw_fallback" then
                let (okDom, domTag) ← match b.cand? with
                  | some c => verifyWitnessSatisfiesCandPreDetailed c wbVals
                  | none => pure (false, "unproved")
                if let some srcs := extractPass2SourcesFromLabel wLbl then
                  recordPass2CertVerified srcs
                let dets := prunedDetails.push s!"m{survIdx}:raw_conc_fallback({domTag}):{wLbl}"
                if okDom then
                  return (true, some "REFUTED_IN_DOMAIN", some "raw_conc_fallback", some domTag,
                    some wLbl, wAssigns, !wAssigns.isEmpty, some kc, dets)
                else if bestOff?.isNone then
                  bestOff? := some ("raw_conc_fallback", domTag, wLbl, wAssigns, wbVals, kc, dets)

    let liftReconstructedSingle (rr : ReconstructedRefutation) (certKind : String) :
        TermElabM (Option (Bool × Option String × Option String × Option String × Option String × Array BindingAssignment × Bool × Option KernelCert × Array String)) := do
      let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch rr.prfNegComp rr.isPremise rr.usedSpec
        | return none
      let mut allBr : Array ExactBranchRefute := #[]
      for idx in [0:cleanDatas.size] do
        let bd := cleanDatas[idx]!
        if let some dp := bd.refutePrf? then
          let prReason := bd.pruneReason?.getD "pruned_in_domain"
          let dTag := if prReason == "pruned_premise" then "premise_separation" else "verified_shared"
          allBr := allBr.push {
            rawBranch := bd.rawBranch, prfNegRaw := dp, usedSpec := false,
            inDomain := true, domainTag := dTag, wLbl := s!"m{idx}:{prReason}", wAssigns := #[], wbVals := #[],
            source := prReason, usedRawFb := false
          }
        else
          allBr := allBr.push {
            rawBranch := bd.rawBranch, prfNegRaw, usedSpec := rr.usedSpec, inDomain := true,
            domainTag := rr.domainTag, wLbl := rr.wLbl, wAssigns := rr.wAssigns,
            wbVals := rr.wbVals, source := rr.source, usedRawFb := true
          }
      let some kc ← assembleNegTargetConCert allBr targetExpr certKind | return none
      let dets := prunedDetails.push s!"m{survIdx}:{rr.source}({rr.domainTag}):{rr.wLbl}"
      return some (true, some "REFUTED_IN_DOMAIN", some rr.source, some rr.domainTag,
        some rr.wLbl, rr.wAssigns, !rr.wAssigns.isEmpty, some kc, dets)

    -- 5. P0: Definitional witness reconstruction (no new non-definitional search)
    if enableDefReconstruct && b.hasConcComponent then
      if let (some cand, some rawConc) := (b.cand?, b.rawConcExpr?) then
        let seedWb := match bestOff? with | some (_, _, _, _, wb, _, _) => wb | none => #[]
        if let some rr ← tryReconstructConclusionWithDefs cand rawConc seedWb then
          if let some lifted ← liftReconstructedSingle rr "residual_refuted_reconstructed" then
            return lifted

    -- 6. P1: Domain-constrained re-search (P1a definitional premise, P1b shared-domain conclusion `G_π`)
    if enableDomainResearch then
      if b.hasPreComponent then
        if let (some cand, some rawPre) := (b.cand?, b.rawPreExpr?) then
          if let some rr ← tryDomainResearchPremise cand rawPre enablePass2 then
            if let some lifted ← liftReconstructedSingle rr "residual_refuted_domain_research" then
              return lifted
      if b.hasConcComponent then
        if let (some cand, some rawConc) := (b.cand?, b.rawConcExpr?) then
          if let some rr ← tryDomainResearchConclusion cand rawConc enablePass2 (requireDefs := bestOff?.isNone) then
            if let some lifted ← liftReconstructedSingle rr "residual_refuted_domain_research" then
              return lifted

    match bestOff? with
    | some (src, domTag, wLbl, wAssigns, _wbVals, kc, details) =>
      return (false, some "REFUTED_OFF_DOMAIN", some src, some domTag, some wLbl, wAssigns, !wAssigns.isEmpty, some kc, details)
    | none =>
      return (false, none, none, none, none, #[], false, none, prunedDetails.push s!"m{survIdx}:open")

  -- Multi-survivor disjunction path: every branch must be refuted; in-domain iff EVERY branch is in-domain.
  let mut allRefutes : Array ExactBranchRefute := #[]
  let mut details : Array String := #[]
  let mut allSolved := true
  for idx in [0:cleanDatas.size] do
    let bd := cleanDatas[idx]!
    match ← refuteContractBranchRecursive bd idx enablePass2 enableRawFallback enableDefReconstruct enableDomainResearch with
    | some br =>
      allRefutes := allRefutes.push br
      details := details.push s!"m{idx}:{br.source}({br.domainTag}):{br.wLbl}"
    | none =>
      details := details.push s!"m{idx}:open"
      allSolved := false
      break

  if !allSolved || allRefutes.size != cleanDatas.size then
    return (false, none, none, none, none, #[], false, none, details)

  let usedAnyRawFb := allRefutes.any (·.usedRawFb)
  let certKind := if usedAnyRawFb then "residual_refuted_raw_fallback" else "residual_refuted_exact_target"
  let some kc ← assembleNegTargetConCert allRefutes targetExpr certKind
    | return (false, none, none, none, none, #[], false, none, details)
  let allInDomain := allRefutes.all (·.inDomain)
  let allBrWitnessed := allRefutes.all fun br => !br.wAssigns.isEmpty || br.source.startsWith "pruned_"
  let mut allAssigns : Array BindingAssignment := #[]
  for br in allRefutes do
    allAssigns := allAssigns ++ br.wAssigns
    if let some srcs := extractPass2SourcesFromLabel br.wLbl then
      recordPass2CertVerified srcs
  let refStatus := if allInDomain then "REFUTED_IN_DOMAIN" else "REFUTED_OFF_DOMAIN"
  let domSummary := if allInDomain then "multi_branch_verified" else "multi_branch_unverified"
  let refSource := if usedAnyRawFb then "residual_disj_raw_fallback" else "residual_disj"
  let refWit := String.intercalate " ; " details.toList
  return (allInDomain, some refStatus, some refSource, some domSummary, some refWit, allAssigns, allBrWitnessed, some kc, details)

/-- Try symmetric refutation of `EXACT` `rExpr` (`⊢ ¬R`) and certify `⊢ ¬Target` via `exactPrf : R ↔ Target`. -/
def certifyExactRefutation (rExpr targetExpr exactPrf : Expr) (enablePass2 : Bool := false) :
    TermElabM (Bool × Option String × Array BindingAssignment × Array WitnessBinderVal × Option KernelCert) := do
  let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegR) ← tryRefuteStatementWithSpecDetailed rExpr (enablePass2 := enablePass2)
    | return (false, none, #[], #[], none)
  let targetEff := if usedSpec then groundLevelParamsToZero targetExpr else targetExpr
  let exactPrfEff := if usedSpec then groundLevelParamsToZero exactPrf else exactPrf
  let negTargetGoal := mkApp (Lean.mkConst ``Not) targetEff
  let refCert? ← safeTry do
    let negTargetPrf ← withLocalDeclD `_hT targetEff fun hT => do
      let hR ← mkAppM ``Iff.mpr #[exactPrfEff, hT]
      mkLambdaFVars #[hT] (mkApp prfNegR hR)
    mkKernelCert "residual_refuted_exact_target" negTargetGoal negTargetPrf
  match refCert? with
  | some rc =>
    if let some srcs := extractPass2SourcesFromLabel wLbl then
      recordPass2CertVerified srcs
    return (true, some wLbl, wAssigns, wbVals, some rc)
  | none =>
    if (extractPass2SourcesFromLabel wLbl).isSome then
      recordPass2CertLiftFailure
    return (false, none, #[], #[], none)

/-- Check whether a certified refutation of a `Target_con` residual counts as in-domain (premise refutations exempt). -/
def isContractRefutationInDomain (cleanDatas : Array ExactBranchData) (wbVals : Array WitnessBinderVal) :
    TermElabM Bool := do
  let survivors := cleanDatas.filter (·.refutePrf?.isNone)
  if survivors.isEmpty then
    return false
  if survivors.size == 1 then
    let b := survivors[0]!
    if b.hasPreComponent && !b.hasConcComponent then
      -- Premise-only refutation (`rPre`): explicitly exempt from `pre1 ∧ pre2` check.
      return true
    if b.hasPreComponent && b.hasConcComponent then
      let preRefuted ←
        match b.rPreExpr? with
        | some rp => pure (← tryRefuteStatementWithSpecDetailed rp).isSome
        | none => pure false
      if preRefuted then
        return true
    match b.cand? with
    | some c => return ← verifyWitnessSatisfiesCandPre c wbVals
    | none => return false
  else
    -- Disjunction of surviving alignment branches: requires every branch to have an in-domain refutation.
    for b in survivors do
      let preOk ←
        if b.hasPreComponent then
          match b.rPreExpr? with
          | some rp => pure (← tryRefuteStatementWithSpecDetailed rp).isSome
          | none => pure false
        else pure false
      if !preOk then
        if !b.hasConcComponent then
          return false
        let concOk ←
          match b.cand?, b.rConcExpr? with
          | some c, some rcExpr =>
            match ← tryRefuteStatementWithSpecDetailed rcExpr with
            | some (_, _, _, _, bWb, _) => verifyWitnessSatisfiesCandPre c bWb
            | none => pure false
          | _, _ => pure false
        if !concOk then
          return false
    return true

end LeanStatDiff
