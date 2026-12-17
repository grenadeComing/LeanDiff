import Lean
import LeanStatDiff.Types
import LeanStatDiff.Canonicalize
import LeanStatDiff.Cert
import LeanStatDiff.Facts
import LeanStatDiff.EnvIndex
import LeanStatDiff.Decompose
import LeanStatDiff.Prover
import LeanStatDiff.Counterexample
import LeanStatDiff.WellDefined
import LeanStatDiff.Skeleton
import LeanStatDiff.Contract
import LeanStatDiff.Residual

namespace LeanStatDiff

open Lean Meta Elab Term

/-- Preserve `maxHeartbeats = 0` (unlimited in CLI/Test) while lifting finite interactive budgets. -/
def withAmpleHeartbeats {α : Type} (act : TermElabM α) (minHb : Nat := 10000000 * 1000) : TermElabM α :=
  withCurrHeartbeats do
    withTheReader Core.Context (fun ctx =>
      { ctx with maxHeartbeats := if ctx.maxHeartbeats == 0 then 0 else max ctx.maxHeartbeats minHb }) act

private partial def mkVacuousContractTruthProof (cRem negRem negPrf : Expr) : MetaM (Option Expr) := do
  match cRem, negRem with
  | .forallE nm d1 b1 bi1, .forallE _ d2 b2 _ =>
    if d1 != d2 then return none
    withLocalDecl nm bi1 d1 fun x => do
      let cInst := b1.instantiate1 x
      let negInst := b2.instantiate1 x
      let negPrfX := mkApp negPrf x
      let some sub ← mkVacuousContractTruthProof cInst negInst negPrfX | return none
      return some (← mkLambdaFVars #[x] sub)
  | .forallE nm pre1 conc1 bi1, negApp =>
    if !negApp.isAppOfArity ``Not 1 then return none
    if pre1 != negApp.getArg! 0 || pre1 == Lean.mkConst ``True then return none
    withLocalDecl nm bi1 pre1 fun hPre => do
      let concInst := conc1.instantiate1 hPre
      let falsePrf := mkApp negPrf hPre
      let elimPrf := mkApp2 (Lean.mkConst ``False.elim [Level.zero]) concInst falsePrf
      return some (← mkLambdaFVars #[hPre] elimPrf)
  | _, _ => return none

private def proveRawTrueFromVacuous (sRaw hCanon cForm hDecomp negPreG negPreP : Expr) :
    MetaM (Option Expr) := do
  tryCatchRuntimeEx
    (do
      let hTotal ← mkIffTrans hCanon hDecomp
      let some prfCForm ← mkVacuousContractTruthProof cForm negPreG negPreP | return none
      let prfRaw ← mkAppM ``Iff.mpr #[hTotal, prfCForm]
      if ← verifyInKernel sRaw prfRaw then
        return some prfRaw
      return none)
    (fun _ => return none)

/-- Return a checked refutation of the canonical statement, possibly at a universe instance. -/
private def secondPassSanityHit? (sCanon : Expr) :
    TermElabM (Option (String × Array BindingAssignment × Expr × Expr)) := do
  unless ← pass2EntryEnabled "LEANDIFF_PASS2_SINGLE" true do return none
  let some (sEff, _, w, assigns, _, p) ← tryRefuteStatementPass2WithSpecDetailed sCanon | return none
  let goal := mkApp (mkConst ``Not) sEff
  if ← verifyInKernel goal p then return some (w, assigns, goal, p)
  recordPass2CertLiftFailure
  return none

/-- Run certified Cedar-style sanity & declarative domain-hazard checks on `s`. -/
def analyzeSanityCert (s : Expr) (allowPass2 : Bool := true) : TermElabM SanityWithCert :=
  withAmpleHeartbeats do
  let (sCanon, _) ← canonicalizeStmtWithProof s
  let (isVac, vacPair?, isAntiValid, antiCert?, antiWit?, hasRedundant, redCert?, hazards, domainHazards, numObj, numHyps) ←
    forallTelescope sCanon fun fvars body => do
      let v ← buildDecomposedView fvars body
      let allBinders := v.bindersInOrder

      let mut vacPair? : Option (Expr × Expr) := none
      let mut isVac := false
      if v.flatHyps.size > 0 && !v.concExpr.isConstOf ``False && !v.hasDepProofFVar then
        let negPre ← mkForallFVars allBinders (mkApp (mkConst ``Not) v.preExpr)
        if let some (prf, _) ← tryProveGoalExpr negPre .full then
          if ← verifyInKernel negPre prf then
            isVac := true
            vacPair? := some (negPre, prf)

      let mut antiCert? : Option (Expr × Expr) := none
      let mut antiWit? : Option (String × Array Expr × Expr × Bool × Array BindingAssignment) := none
      let mut isAntiValid := false
      if !isVac && !v.hasDepProofFVar && (!allBinders.isEmpty || !v.flatHyps.isEmpty) then
        let negConcGoal ←
          if v.flatHyps.isEmpty then
            mkForallFVars allBinders (mkApp (mkConst ``Not) v.concExpr)
          else
            mkForallFVars allBinders (← mkArrow v.preExpr (mkApp (mkConst ``Not) v.concExpr))
        if let some (prf, _) ← tryProveGoalExpr negConcGoal .full then
          if ← verifyInKernel negConcGoal prf then
            let witTarget := if v.flatHyps.isEmpty then Lean.mkConst ``True else v.preExpr
            if let some w ← findSatisfyingWitnessCert allBinders witTarget 0 then
              isAntiValid := true
              antiCert? := some (negConcGoal, prf)
              antiWit? := some (w.label, w.args, w.proofTerm, v.flatHyps.isEmpty, w.assignments)

      let mut redCert? : Option (Expr × Expr) := none
      let mut hasRedundant := false
      if !isVac && v.flatHyps.size > 0 && !v.hasDepProofFVar then
        let rawConcGoal ← mkForallFVars allBinders v.concExpr
        if let some (prf, _) ← tryProveGoalExpr rawConcGoal .full then
          if ← verifyInKernel rawConcGoal prf then
            hasRedundant := true
            redCert? := some (rawConcGoal, prf)

      let (hazards, domainHazards) ←
        if !isVac && !v.hasDepProofFVar then
          checkJunkValueHazardsStructured allBinders v.preExpr (← mkArrow v.preExpr v.concExpr)
        else
          pure (#[], #[])

      return (isVac, vacPair?, isAntiValid, antiCert?, antiWit?, hasRedundant, redCert?, hazards, domainHazards, v.objVars.size, v.flatHyps.size)

  let vacCert? : Option (Expr × Expr × Expr × Expr) ←
    match vacPair? with
    | some (negPreG, negPreP) =>
      let (cForm, hDecomp) ← proveContractDecomp sCanon
      if ← verifyInKernel (mkApp2 (mkConst ``Iff) sCanon cForm) hDecomp then
        pure (some (cForm, hDecomp, negPreG, negPreP))
      else
        pure none
    | none => pure none

  let antiRefute? : Option (String × Array BindingAssignment × Expr) ← do
    match antiCert?, antiWit? with
    | some (_, antiNegConcPrf), some (wLabel, wArgs, wPrePrf, emptyHyps, wAssigns) =>
      tryCatchRuntimeEx
        (do
          let (_cForm, hDecomp) ← proveContractDecomp sCanon
          let prfNegS ← withLocalDeclD `_hS sCanon fun hS => do
            let hC ← mkAppM ``Iff.mp #[hDecomp, hS]
            let hPreAtW := if emptyHyps then Lean.mkConst ``True.intro else wPrePrf
            let hConcAtW := mkApp (mkAppN hC wArgs) hPreAtW
            let hNegConcAtW :=
              if emptyHyps then mkAppN antiNegConcPrf wArgs
              else mkApp (mkAppN antiNegConcPrf wArgs) wPrePrf
            mkLambdaFVars #[hS] (mkApp hNegConcAtW hConcAtW)
          let negS := mkApp (mkConst ``Not) sCanon
          if ← verifyInKernel negS prfNegS then
            return some (wLabel, wAssigns, prfNegS)
          return none)
        (fun _ => pure none)
    | _, _ => pure none

  let tryBuildAntiRefute (sTarget : Expr) : TermElabM (Option (String × Array BindingAssignment × Expr)) := do
    forallTelescope sTarget fun fvars body => do
      let v ← buildDecomposedView fvars body
      let allBinders := v.bindersInOrder
      if v.hasDepProofFVar || (allBinders.isEmpty && v.flatHyps.isEmpty) then
        return none
      let negConcGoal ←
        if v.flatHyps.isEmpty then
          mkForallFVars allBinders (mkApp (mkConst ``Not) v.concExpr)
        else
          mkForallFVars allBinders (← mkArrow v.preExpr (mkApp (mkConst ``Not) v.concExpr))
      let some (antiPrf, _) ← tryProveGoalExpr negConcGoal .full | return none
      if !(← verifyInKernel negConcGoal antiPrf) then
        return none
      let witTarget := if v.flatHyps.isEmpty then Lean.mkConst ``True else v.preExpr
      let some w ← findSatisfyingWitnessCert allBinders witTarget 0 | return none
      tryCatchRuntimeEx
        (do
          let (_cForm, hDecomp) ← proveContractDecomp sTarget
          let prfNegS ← withLocalDeclD `_hS sTarget fun hS => do
            let hC ← mkAppM ``Iff.mp #[hDecomp, hS]
            let hPreAtW := if v.flatHyps.isEmpty then Lean.mkConst ``True.intro else w.proofTerm
            let hConcAtW := mkApp (mkAppN hC w.args) hPreAtW
            let hNegConcAtW :=
              if v.flatHyps.isEmpty then mkAppN antiPrf w.args
              else mkApp (mkAppN antiPrf w.args) w.proofTerm
            mkLambdaFVars #[hS] (mkApp hNegConcAtW hConcAtW)
          let negS := mkApp (mkConst ``Not) sTarget
          if ← verifyInKernel negS prfNegS then
            return some (w.label, w.assignments, prfNegS)
          return none)
        (fun _ => pure none)

  let (truth, truthProof?, ctrexAssigns?) ← do
    if let some (prf, tac) ← tryProveGoalExpr sCanon .full then
      if ← verifyInKernel sCanon prf then
        pure (StmtTruthStatus.provedTrue tac, some (sCanon, prf), none)
      else
        pure (StmtTruthStatus.contingentOrOpen, none, none)
    else if let some (cForm, hDecomp, negPreG, negPreP) := vacCert? then
      if let some prfVac ← proveRawTrueFromVacuous sCanon (mkApp (Lean.mkConst ``Iff.refl) sCanon) cForm hDecomp negPreG negPreP then
        pure (StmtTruthStatus.provedTrue "vacuous", some (sCanon, prfVac), none)
      else
        pure (StmtTruthStatus.contingentOrOpen, none, none)
    else
      if let some (sEff, _, w, assigns, _, prfNeg) ← tryRefuteStatementWithSpecDetailed sCanon then
        let negS := mkApp (mkConst ``Not) sEff
        if ← verifyInKernel negS prfNeg then
          pure (StmtTruthStatus.refutedFalse w, some (negS, prfNeg), some assigns)
        else
          pure (StmtTruthStatus.contingentOrOpen, none, none)
      else if let some (w, assigns, prfNeg) := antiRefute? then
        let negS := mkApp (mkConst ``Not) sCanon
        if ← verifyInKernel negS prfNeg then
          pure (StmtTruthStatus.refutedFalse w, some (negS, prfNeg), some assigns)
        else
          pure (StmtTruthStatus.contingentOrOpen, none, none)
      else if !(collectLevelParams {} sCanon).params.isEmpty && !isVac then
        let sRefute := groundLevelParamsToZero sCanon
        if sRefute != sCanon then
          if let some (w, assigns, prfNeg) ← tryBuildAntiRefute sRefute then
            let negS := mkApp (mkConst ``Not) sRefute
            if ← verifyInKernel negS prfNeg then
              pure (StmtTruthStatus.refutedFalse w, some (negS, prfNeg), some assigns)
            else
              pure (StmtTruthStatus.contingentOrOpen, none, none)
          else
            pure (StmtTruthStatus.contingentOrOpen, none, none)
        else
          pure (StmtTruthStatus.contingentOrOpen, none, none)
      else
        pure (StmtTruthStatus.contingentOrOpen, none, none)

  let extra ← if allowPass2 && truth == .contingentOrOpen then secondPassSanityHit? sCanon else pure none
  let (truth, truthProof?, ctrexAssigns?) := match extra with
    | some (w, assigns, g, prf) => (StmtTruthStatus.refutedFalse w, some (g, prf), some assigns)
    | none => (truth, truthProof?, ctrexAssigns?)

  return {
    report := {
      numBinders := numObj
      numHypotheses := numHyps
      isVacuous := isVac
      isAntiValidOnDomain := isAntiValid
      hasRedundantHyp := hasRedundant
      truthStatus := truth
      junkHazards := hazards
      domainHazards := domainHazards
      counterexample := ctrexAssigns?
    }
    vacuousCert? := vacCert?
    antiValidCert? := antiCert?
    redundantCert? := redCert?
    truthProof? := truthProof?
    counterexample? := ctrexAssigns?
  }

/-- Summary-only wrapper for `analyzeSanityCert`. -/
def analyzeSanity (s : Expr) : TermElabM SanityReport := do
  return (← analyzeSanityCert s).report

private structure PendingDiffResult where
  result                   : DiffResult
  certKind                 : String := "none"
  verdictGoal?             : Option Expr := none
  verdictPrf?              : Option Expr := none
  trivialBothTrueCert?     : Option KernelCert := none
  directEquivCert?         : Option KernelCert := none
  vacuousOverallKind       : String := "none"
  vacuousOverallGoal?      : Option Expr := none
  vacuousOverallPrf?       : Option Expr := none

private def enforceCertifiedResult (s1Raw s2Raw : Expr) (p : PendingDiffResult) : MetaM DiffResult := do
  let r := p.result
  let contractRelSafe :=
    if r.contractCert.isSome then r.contractRel else .none
  let contractCertSafe :=
    if contractRelSafe == .none then none else r.contractCert
  let contractSummary :=
    match r.componentDiff with
    | some comp =>
      some s!"rel={contractRelSafe.toCode}, domain={comp.domainRelation}, sharedConc={comp.conclusionOnSharedDomain}, rawConc={comp.conclusionUnconditional}"
    | none =>
      if r.verdict == .vacuousLeft || r.verdict == .vacuousRight || r.verdict == .vacuousBoth then
        some "vacuous-domain"
      else if r.contractRel != .none then
        some s!"rel={contractRelSafe.toCode}"
      else
        some s!"whole-statement:{r.method}"

  if r.verdict == .unknown then
    return { r with
      kernelCert := none
      contractRel := contractRelSafe
      contractCert := contractCertSafe
      contractRelation := contractSummary
    }

  let verifiedCert? ←
    match p.verdictGoal?, p.verdictPrf? with
    | some vg, some vp => verifyVerdictCert s1Raw s2Raw r.verdict p.certKind vg vp
    | _, _ => pure none

  match verifiedCert? with
  | some cert =>
    return { r with
      kernelCert := some cert
      contractRel := contractRelSafe
      contractCert := contractCertSafe
      contractRelation := contractSummary
    }
  | none =>
    return { r with
      verdict := .unknown
      method := "template-or-kernel-demoted"
      explanation := "Candidate verdict demoted because its proof did not match the exact closed theorem template or synchronous kernel/3-axiom check."
      kernelCert := none
      contractRel := contractRelSafe
      contractCert := contractCertSafe
      contractRelation := contractSummary
    }

private def buildRawVacuousPair (sRaw hCanon cForm hDecomp negPreG negPreP : Expr) :
    MetaM (Option (Expr × Expr)) := do
  tryCatchRuntimeEx
    (do
      let hTotal ← mkIffTrans hCanon hDecomp
      let iffGoal := mkApp2 (Lean.mkConst ``Iff) sRaw cForm
      let goal := mkApp2 (Lean.mkConst ``And) iffGoal negPreG
      let prf ← mkAndIntro hTotal negPreP
      return some (goal, prf))
    (fun _ => return none)

private def verifyVacuousOverallCert (s1Raw s2Raw : Expr) (p : PendingDiffResult) :
    MetaM (Option KernelCert) := do
  let some vg := p.vacuousOverallGoal? | return none
  let some vp := p.vacuousOverallPrf? | return none
  match p.vacuousOverallKind with
  | "left_true_right_false" =>
    verifyVerdictCert s1Raw s2Raw .leftTrueRightFalse "truth_divergence" vg vp
  | "right_true_left_false" =>
    verifyVerdictCert s1Raw s2Raw .rightTrueLeftFalse "truth_divergence" vg vp
  | "both_true" =>
    let s1G ← instantiateMVars s1Raw
    let s2G ← instantiateMVars s2Raw
    let g ← instantiateMVars vg
    if g.isAppOfArity ``And 2 &&
       isBijectiveLevelRenaming s1G (g.getArg! 0) &&
       isBijectiveLevelRenaming s2G (g.getArg! 1) then
      mkKernelCert "trivially_equivalent_both_true" g vp
    else
      return none
  | _ => return none

private def enrichSanityReportCerts (sRaw sCanon hCanon : Expr) (san : SanityWithCert) :
    MetaM SanityReport := do
  let truthCert? ←
    if san.report.isVacuous then
      match san.vacuousCert? with
      | some (cForm, hDecomp, negPreG, negPreP) =>
        match ← buildRawVacuousPair sRaw hCanon cForm hDecomp negPreG negPreP with
        | some (vg, vp) => mkKernelCert "vacuous_assumptions" vg vp
        | none => pure none
      | none => pure none
    else
      match san.report.truthStatus, san.truthProof? with
      | .provedTrue _, some (_, p) =>
        let rp ← liftTrueToRaw sRaw hCanon p
        mkKernelCert "proved_true" sRaw rp
      | .refutedFalse _, some (ng, p) =>
        match ← liftFalseGoalToRaw sRaw sCanon hCanon ng p with
          | some (rg, rp) => mkKernelCert "proved_false" rg rp
          | none => pure none
      | _, _ => pure none
  let vacuousTruthCert ←
    match san.report.isVacuous, san.report.truthStatus, san.truthProof? with
    | true, .provedTrue _, some (_, p) => mkKernelCert "vacuous_true" sRaw (← liftTrueToRaw sRaw hCanon p)
    | _, _, _ => pure none
  let redCert? ←
    match san.redundantCert? with
    | some (rg, rp) => mkKernelCert "redundant_assumptions" rg rp
    | none => pure none
  return {
    san.report with
    truthCert := truthCert?
    vacuousTruthCert := vacuousTruthCert
    redundantCert := redCert?
  }

/--
Core differential analyzer pipeline (`v2.1.0`):
1. Zero-TCB CIC canonicalization (`canonicalizeStmtWithProof`)
2. Certified sanity + advisory domain-guard checks (`analyzeSanityCert`)
3. Layer 1 Vacuity gate (`(sRaw ↔ cForm) ∧ ∀ x⃗, ¬Pre`)
4. Layer 1 Definitional equivalence gate (`s1Raw ↔ s2Raw`)
5. Aligned Two-Layer Contract Core (`evaluateAlignedContract`)
6. Certified uninterpreted first-order skeleton instantiated onto `(s1Raw, s2Raw)` (`checkFirstOrderSkeletonCert`)
7. Truth separation / single-side falsification / one-way relevant implication fallbacks
Invariant: Every non-`UNKNOWN` `Verdict` passes `enforceCertifiedResult` (`verifyVerdictCert`: exact template + `addDeclCore` + 3-axiom whitelist).
-/
private def buildDefEqLevelSpecCert? (s1Raw s2Raw s1 s2 h1Canon h2Canon d1 d2 : Expr) :
    MetaM (Option KernelCert) := do
  if ← safeDefEq d1 d2 then
    let iffG := mkApp2 (mkConst ``Iff) d1 d2
    let iffP := mkApp (mkConst ``Iff.refl) d1
    match ← liftIffGoalToRaw s1Raw s2Raw s1 s2 h1Canon h2Canon iffG iffP with
    | some (rgS, rpS) => verifyLevelSpecializedEquivCert s1Raw s2Raw rgS rpS
    | none => pure none
  else
    pure none

private structure AlignmentTrace where
  left : Expr
  right : Expr
  correspondences : Array AlignmentEvidence := #[]
  exhausted : Option Bool := none

private def searchStatements (facts : IO.Ref (Array WholeFinding))
    (trace : IO.Ref AlignmentTrace) (sink : EvidenceSink) (s1 s2 : Expr) (leftLabel : Option String := none) (rightLabel : Option String := none) :
    TermElabM PendingDiffResult :=
  withAmpleHeartbeats do
  let t0 ← IO.monoMsNow
  let s1Raw ← generalizeUniverseMVars s1
  let s2Raw ← generalizeUniverseMVars s2
  let pp1 ← match leftLabel with | some s => pure s | none => pure s!"{← ppExpr s1Raw}"
  let pp2 ← match rightLabel with | some s => pure s | none => pure s!"{← ppExpr s2Raw}"
  let (s1, h1Canon, fb1) ← canonicalizeStmtWithStatus s1Raw
  let (s2, h2Canon, fb2) ← canonicalizeStmtWithStatus s2Raw

  trace.set { left := s1, right := s2 }
  let san1 ← analyzeSanityCert s1 false
  let san2 ← analyzeSanityCert s2 false
  let san1Rep := { (← enrichSanityReportCerts s1Raw s1 h1Canon san1) with normalizationFallback := fb1 }
  let san2Rep := { (← enrichSanityReportCerts s2Raw s2 h2Canon san2) with normalizationFallback := fb2 }

  let mut wholeWits : Array String := #[]
  if let .refutedFalse w := san1.report.truthStatus then wholeWits := wholeWits.push s!"¬S₁: {w}"
  if let .refutedFalse w := san2.report.truthStatus then wholeWits := wholeWits.push s!"¬S₂: {w}"

  -- 1. Vacuity Alarm (Top Priority, exact template `(sRaw ↔ ∀x⃗, Pre → Conc) ∧ ∀x⃗, ¬Pre`),
  --    while also synthesizing the vacuous side's truth proof and combining it with the other side's evidence.
  if san1.report.isVacuous || san2.report.isVacuous then
    let t1 ← IO.monoMsNow
    let (v, expl, vg?, vp?, vacKind, vacGoal?, vacPrf?) ← do
      if san1.report.isVacuous && san2.report.isVacuous then
        match san1.vacuousCert?, san2.vacuousCert? with
        | some (c1, d1, ng1, np1), some (c2, d2, ng2, np2) =>
          let prf1? ← proveRawTrueFromVacuous s1Raw h1Canon c1 d1 ng1 np1
          let prf2? ← proveRawTrueFromVacuous s2Raw h2Canon c2 d2 ng2 np2
          let (ovKind, ovGoal?, ovPrf?) ←
            match prf1?, prf2? with
            | some p1, some p2 =>
              pure ("both_true", some (mkApp2 (Lean.mkConst ``And) s1Raw s2Raw), some (← mkAndIntro p1 p2))
            | _, _ => pure ("none", none, none)
          match ← buildRawVacuousPair s1Raw h1Canon c1 d1 ng1 np1,
                ← buildRawVacuousPair s2Raw h2Canon c2 d2 ng2 np2 with
          | some (vg1, vp1), some (vg2, vp2) =>
            pure (Verdict.vacuousBoth, "Both S₁ and S₂ have contradictory/unsatisfiable preconditions (vacuously true).",
              some (mkApp2 (Lean.mkConst ``And) vg1 vg2), some (← mkAndIntro vp1 vp2),
              ovKind, ovGoal?, ovPrf?)
          | _, _ =>
            pure (Verdict.unknown, "Vacuity certificate synthesis failed.", none, none, "none", none, none)
        | _, _ => pure (Verdict.unknown, "Vacuity certificate missing.", none, none, "none", none, none)
      else if san1.report.isVacuous then
        match san1.vacuousCert? with
        | some (c1, d1, ng1, np1) =>
          let prf1? ← proveRawTrueFromVacuous s1Raw h1Canon c1 d1 ng1 np1
          let (ovKind, ovGoal?, ovPrf?) ←
            match prf1?, san2.report.truthStatus, san2.truthProof? with
            | some p1, .refutedFalse _, some (g2, p2) =>
              match ← liftFalseGoalToRaw s2Raw s2 h2Canon g2 p2 with
              | some (ng2, rp2) =>
                pure ("left_true_right_false", some (mkApp2 (Lean.mkConst ``And) s1Raw ng2), some (← mkAndIntro p1 rp2))
              | none => pure ("none", none, none)
            | some p1, .provedTrue _, some (_, p2) =>
              let rp2 ← liftTrueToRaw s2Raw h2Canon p2
              pure ("both_true", some (mkApp2 (Lean.mkConst ``And) s1Raw s2Raw), some (← mkAndIntro p1 rp2))
            | _, _, _ => pure ("none", none, none)
          match ← buildRawVacuousPair s1Raw h1Canon c1 d1 ng1 np1 with
          | some (vg1, vp1) =>
            pure (Verdict.vacuousLeft, "S₁ has contradictory/unsatisfiable preconditions (vacuously true trap)!",
              some vg1, some vp1, ovKind, ovGoal?, ovPrf?)
          | none => pure (Verdict.unknown, "Vacuity certificate synthesis failed.", none, none, "none", none, none)
        | none => pure (Verdict.unknown, "Vacuity certificate missing.", none, none, "none", none, none)
      else
        match san2.vacuousCert? with
        | some (c2, d2, ng2, np2) =>
          let prf2? ← proveRawTrueFromVacuous s2Raw h2Canon c2 d2 ng2 np2
          let (ovKind, ovGoal?, ovPrf?) ←
            match prf2?, san1.report.truthStatus, san1.truthProof? with
            | some p2, .refutedFalse _, some (g1, p1) =>
              match ← liftFalseGoalToRaw s1Raw s1 h1Canon g1 p1 with
              | some (ng1, rp1) =>
                pure ("right_true_left_false", some (mkApp2 (Lean.mkConst ``And) ng1 s2Raw), some (← mkAndIntro rp1 p2))
              | none => pure ("none", none, none)
            | some p2, .provedTrue _, some (_, p1) =>
              let rp1 ← liftTrueToRaw s1Raw h1Canon p1
              pure ("both_true", some (mkApp2 (Lean.mkConst ``And) s1Raw s2Raw), some (← mkAndIntro rp1 p2))
            | _, _, _ => pure ("none", none, none)
          match ← buildRawVacuousPair s2Raw h2Canon c2 d2 ng2 np2 with
          | some (vg2, vp2) =>
            pure (Verdict.vacuousRight, "S₂ has contradictory/unsatisfiable preconditions (vacuously true trap)!",
              some vg2, some vp2, ovKind, ovGoal?, ovPrf?)
          | none => pure (Verdict.unknown, "Vacuity certificate synthesis failed.", none, none, "none", none, none)
        | none => pure (Verdict.unknown, "Vacuity certificate missing.", none, none, "none", none, none)
    return {
      result := {
        leftStmt := pp1, rightStmt := pp2, verdict := v,
        method := "vacuity-checker", explanation := expl, witnesses := wholeWits,
        leftSanity := san1Rep, rightSanity := san2Rep, componentDiff := none,
        elapsedMs := t1 - t0, alignment := some "vacuous-domain"
      }
      certKind := "vacuous_domain"
      verdictGoal? := vg?
      verdictPrf? := vp?
      vacuousOverallKind := vacKind
      vacuousOverallGoal? := vacGoal?
      vacuousOverallPrf? := vacPrf?
    }

  let s1Proved := match san1.report.truthStatus with | .provedTrue _ => true | _ => false
  let s2Proved := match san2.report.truthStatus with | .provedTrue _ => true | _ => false
  let s1Refuted := match san1.report.truthStatus with | .refutedFalse _ => true | _ => false
  let s2Refuted := match san2.report.truthStatus with | .refutedFalse _ => true | _ => false

  -- 2. Direct definitional equivalence -> literal `s1Raw ↔ s2Raw'` (up to bijective universe renaming).
  --    When BOTH statements are independently refuted false, `BOTH_FALSIFIED` takes priority so dual
  --    falsehoods are never masked as `EQUIVALENT`, while preserving `directEquivCert?` in Layer 2/3.
  if let some s2DefEq ← findBijectiveLevelDefEq? s1 s2 then
    if let some (iffGoal, iffPrf) ←
        liftIffGoalToRaw s1Raw s2Raw s1 s2 h1Canon h2Canon (mkApp2 (mkConst ``Iff) s1 s2DefEq) (mkApp (mkConst ``Iff.refl) s1) then
      let cert? ← mkKernelCert "definitional_iff" iffGoal iffPrf
      if s1Refuted && s2Refuted then
        if let (some (g1, p1), some (g2, p2)) := (san1.truthProof?, san2.truthProof?) then
          match ← liftFalseGoalToRaw s1Raw s1 h1Canon g1 p1,
                ← liftFalseGoalToRaw s2Raw s2 h2Canon g2 p2 with
          | some (ng1, rp1), some (ng2, rp2) =>
            let g := mkApp2 (mkConst ``And) ng1 ng2
            let t1 ← IO.monoMsNow
            return {
              result := {
                leftStmt := pp1, rightStmt := pp2, verdict := .bothFalsified,
                method := "both-refuted",
                explanation := "Both S₁ and S₂ are refuted false by kernel-verified counterexamples (also definitionally equivalent; BOTH_FALSIFIED takes priority over EQUIVALENT).",
                witnesses := wholeWits, leftSanity := san1Rep, rightSanity := san2Rep, componentDiff := none,
                elapsedMs := t1 - t0,
                contractRel := if cert?.isSome then .alignedEquivalent else .none,
                contractCert := cert?,
                alignment := some "definitional (raw)"
              }
              certKind := "both_refuted"
              verdictGoal? := some g
              verdictPrf? := some (← mkAndIntro rp1 rp2)
              directEquivCert? := cert?
            }
          | _, _ => pure ()
      let t1 ← IO.monoMsNow
      return {
        result := {
          leftStmt := pp1, rightStmt := pp2, verdict := .equivalent,
          method := "definitional-equivalence",
          explanation := "Statements are definitionally equivalent after CIC telescope canonicalization.",
          witnesses := #[], leftSanity := san1Rep, rightSanity := san2Rep, componentDiff := none,
          elapsedMs := t1 - t0,
          contractRel := if cert?.isSome then .alignedEquivalent else .none,
          contractCert := cert?,
          alignment := some "definitional (raw)"
        }
        certKind := "definitional_iff"
        verdictGoal? := some iffGoal
        verdictPrf? := some iffPrf
        directEquivCert? := cert?
      }

  -- 3. Evaluate type-compatible binder alignments under Two-Layer Contract Core
  --    Layer 1 EQUIVALENT/IMPLIES is existential (∃ admissible alignment);
  --    Layer 2 component separation requires ALL complete admissible alignments to be kernel-refuted (∀ π ∈ Π).
  let impCache : IO.Ref (Option (Option (Expr × Expr × String)) × Option (Option (Expr × Expr × String))) ← IO.mkRef (none, none)
  let skippedCorrespondences ← IO.mkRef false
  let enumeration ← enumerateLevelAlignedCandidates s1 s2 true fun cands _ => do
    let mut outs : Array CandidateOutcome := #[]
    let mut seenUnrefuted := false
    let mut stop := false
    for cand in cands do
      let needRefute := !seenUnrefuted
      let fastOnly := cands.size > 2 && seenUnrefuted && !cand.isIdentityOrder && !cand.isNameMatched
      let out ← evaluateAlignedContract s1 s2 cand san1 san2 (some impCache) needRefute fastOnly (some sink)
      outs := outs.push out
      if out.refuteCert?.isNone then
        seenUnrefuted := true
      if out.verdict == Verdict.equivalent && out.verdictPrf?.isSome then
        if outs.size < cands.size then skippedCorrespondences.set true
        stop := true
        break
    return (outs, stop)
  let outcomes := enumeration.outcomes
  let exhausted := enumeration.exhausted && !(← skippedCorrespondences.get)
  let allComplete := enumeration.foundCandidate && exhausted
  trace.modify fun t => { t with exhausted := some exhausted, correspondences := outcomes.map fun o =>
    { mapping := o.alignmentDesc, components := o.compDiff, relation := o.contractRel
      relationCert := o.contractCert?, refutation := o.refuteCert? } }

  let betterLayer1 (a b : CandidateOutcome) : Bool :=
    if a.rank != b.rank then a.rank > b.rank
    else if a.isNameMatched != b.isNameMatched then a.isNameMatched
    else a.isIdentityOrder && !b.isIdentityOrder

  let mut bestAlignedOpt : Option CandidateOutcome := none
  for o in outcomes do
    let hasLayer1 := o.verdict != Verdict.unknown && o.verdictGoal?.isSome && o.verdictPrf?.isSome
    if hasLayer1 then
      match bestAlignedOpt with
      | none => bestAlignedOpt := some o
      | some prev =>
        if betterLayer1 o prev then
          bestAlignedOpt := some o

  let sepScore (o : CandidateOutcome) : Nat :=
    let s0 := if (o.contractRel.isSeparation || o.contractRel.isSubjectTightening) && o.contractCert?.isSome then 1 else 0
    let s1 := if o.verdict != Verdict.unknown && o.verdictPrf?.isSome then 1 else 0
    let s2 := if o.isNameMatched then 1 else 0
    let s3 := if o.isIdentityOrder then 1 else 0
    s0 * 10000000 + s1 * 1000000 + s2 * 100000 + s3 * 10000 + o.rank

  let prefScore (o : CandidateOutcome) : Nat :=
    let s0 := if o.refuteCert?.isNone then 1 else 0
    let s1 := if o.verdict != Verdict.unknown && o.verdictPrf?.isSome then 1 else 0
    let s2 := if o.isNameMatched then 1 else 0
    let s3 := if o.isIdentityOrder then 1 else 0
    s0 * 10000000 + s1 * 1000000 + s2 * 100000 + s3 * 10000 + o.rank

  let allRefuted : Bool := allComplete && !outcomes.isEmpty && outcomes.all (fun (o : CandidateOutcome) => o.refuteCert?.isSome)

  let (alignedComp?, alignedRel, alignedCCert?, alignedWits, alignmentNote?) :
      (Option ComponentDiff × ContractRelation × Option KernelCert × Array String × Option String) :=
    match bestAlignedOpt.filter (fun (o : CandidateOutcome) => o.verdict == Verdict.equivalent) with
    | some eqOut =>
      let rel := if eqOut.contractCert?.isSome then ContractRelation.alignedEquivalent else ContractRelation.none
      (some eqOut.compDiff, rel, eqOut.contractCert?, (#[] : Array String), some eqOut.alignmentDesc)
    | none =>
      if allRefuted then
        let bestSep := outcomes.foldl (fun (acc o : CandidateOutcome) => if sepScore o > sepScore acc then o else acc) outcomes[0]!
        let (rel, cert?) :=
          if (bestSep.contractRel.isSeparation || bestSep.contractRel.isSubjectTightening) && bestSep.contractCert?.isSome then
            (bestSep.contractRel, bestSep.contractCert?)
          else
            (ContractRelation.separatedComponents, bestSep.refuteCert?)
        let wits := if !bestSep.witnesses.isEmpty then bestSep.witnesses else wholeWits
        let note := s!"{bestSep.alignmentDesc} [all {outcomes.size}/{outcomes.size} alignments refuted]"
        (some bestSep.compDiff, rel, cert?, wits, some note)
      else if outcomes.isEmpty then
        (none, ContractRelation.none, none, wholeWits, some "unaligned (incompatible binder signature)")
      else
        let pref := outcomes.foldl (fun (acc o : CandidateOutcome) => if prefScore o > prefScore acc then o else acc) outcomes[0]!
        let cleanComp : ComponentDiff := {
          pref.compDiff with
          domainWitness := none
          conclusionWitness := none
          disjointOnSharedDomain := false
          separationWitnesses := #[]
        }
        let (uRel, uCert?) :=
          if pref.contractRel.isSubjectTightening && pref.contractCert?.isSome then
            (pref.contractRel, pref.contractCert?)
          else
            (ContractRelation.none, none)
        let nUnref := (outcomes.filter fun (o : CandidateOutcome) => o.refuteCert?.isNone).size
        let suffix :=
          if !allComplete then s!" [incomplete alignment enumeration ({outcomes.size} checked)]"
          else s!" [{nUnref}/{outcomes.size} alignments unrefuted]"
        (some cleanComp, uRel, uCert?, wholeWits, some (pref.alignmentDesc ++ suffix))

  let liftCandidateToRaw (v : Verdict) (vgCanon vpCanon : Expr) :
      MetaM (Option (Expr × Expr)) := do
    match v with
    | .equivalent => liftIffGoalToRaw s1Raw s2Raw s1 s2 h1Canon h2Canon vgCanon vpCanon
    | .impliesLeftOnly => liftImp12GoalToRaw s1Raw s2Raw s1 s2 h1Canon h2Canon vgCanon vpCanon
    | .impliesRightOnly => liftImp21GoalToRaw s1Raw s2Raw s1 s2 h1Canon h2Canon vgCanon vpCanon
    | .leftFalsified => liftFalseGoalToRaw s1Raw s1 h1Canon vgCanon vpCanon
    | .rightFalsified => liftFalseGoalToRaw s2Raw s2 h2Canon vgCanon vpCanon
    | .leftTrueRightFalse =>
      if !vgCanon.isAppOfArity ``And 2 then return none
      let p1 ← liftTrueToRaw s1Raw h1Canon (← mkAppM ``And.left #[vpCanon])
      let some (ng2, p2) ← liftFalseGoalToRaw s2Raw s2 h2Canon (vgCanon.getArg! 1) (← mkAppM ``And.right #[vpCanon]) | return none
      pure (some (mkApp2 (mkConst ``And) s1Raw ng2, ← mkAndIntro p1 p2))
    | .rightTrueLeftFalse =>
      if !vgCanon.isAppOfArity ``And 2 then return none
      let some (ng1, p1) ← liftFalseGoalToRaw s1Raw s1 h1Canon (vgCanon.getArg! 0) (← mkAppM ``And.left #[vpCanon]) | return none
      let p2 ← liftTrueToRaw s2Raw h2Canon (← mkAppM ``And.right #[vpCanon])
      pure (some (mkApp2 (mkConst ``And) ng1 s2Raw, ← mkAndIntro p1 p2))
    | .bothFalsified =>
      if !vgCanon.isAppOfArity ``And 2 then return none
      let some (ng1, p1) ← liftFalseGoalToRaw s1Raw s1 h1Canon (vgCanon.getArg! 0) (← mkAppM ``And.left #[vpCanon]) | return none
      let some (ng2, p2) ← liftFalseGoalToRaw s2Raw s2 h2Canon (vgCanon.getArg! 1) (← mkAppM ``And.right #[vpCanon]) | return none
      pure (some (mkApp2 (mkConst ``And) ng1 ng2, ← mkAndIntro p1 p2))
    | _ => pure none

  -- 3a. Priority check for dual falsehood: when BOTH statements are independently refuted false,
  --     `BOTH_FALSIFIED` takes priority over aligned/skeleton `EQUIVALENT`, while preserving any direct
  --     `S₁ ↔ S₂` certificate in Layer 2 (`directEquivCert?`) and Layer 3 (`alignedRel`).
  let record (v : Verdict) (kind : String) (pair : Option (Expr × Expr))
      (wl wr : Option SeparationWitness := none) : MetaM Unit := do
    let some (g, p) := pair | return
    let some (rawG, rawP) ← liftCandidateToRaw v g p | return
    if let some c ← verifyVerdictCert s1Raw s2Raw v kind rawG rawP then
      facts.modify (·.push ⟨v, c, wl, wr⟩)
  for o in outcomes do
    let witness (side : String) := o.compDiff.separationWitnesses.find? fun w =>
      w.target == "CONCLUSIONS_ON_SHARED" && w.failsIn == side
    record .leftFalsified "left_falsified" o.leftRefutation? (witness "A") none
    record .rightFalsified "right_falsified" o.rightRefutation? none (witness "B")
    record .impliesLeftOnly "one_way_aligned_imp" o.directImp12?
    record .impliesRightOnly "one_way_aligned_imp" o.directImp21?
    if let (some g, some p) := (o.verdictGoal?, o.verdictPrf?) then
      record o.verdict o.verdictCertKind (some (g, p))
  let (cache12, cache21) ← impCache.get
  if let some (g, p, _) := cache12.join then record .impliesLeftOnly "one_way_relevant_imp" (some (g, p))
  if let some (g, p, _) := cache21.join then record .impliesRightOnly "one_way_relevant_imp" (some (g, p))
  let alignedEquivRaw? : Option (String × Expr × Expr × Option KernelCert) ←
    match bestAlignedOpt with
    | some best => do
      match best.verdict, best.verdictGoal?, best.verdictPrf? with
      | .equivalent, some vg, some vp =>
        match ← liftCandidateToRaw .equivalent vg vp with
        | some (rg, rp) =>
          let ec := ((← facts.get).find? (fun f => f.verdict == .equivalent)).map (·.cert)
          pure (some (best.verdictCertKind, rg, rp, ec))
        | none => pure none
      | _, _, _ => pure none
    | none => pure none

  let skelOpt ← if alignedEquivRaw?.isSome then pure none else checkFirstOrderSkeletonCert s1 s2
  if let some (v, k, g, p) := skelOpt then record v k (some (g, p))

  if s1Refuted && s2Refuted then
    if let (some (g1, p1), some (g2, p2)) := (san1.truthProof?, san2.truthProof?) then
      match ← liftFalseGoalToRaw s1Raw s1 h1Canon g1 p1,
            ← liftFalseGoalToRaw s2Raw s2 h2Canon g2 p2 with
      | some (ng1, rp1), some (ng2, rp2) =>
        let directEq? : Option KernelCert ← do
          match alignedEquivRaw? with
          | some (_, _, _, some ec) => pure (some ec)
          | _ =>
            match skelOpt with
            | some (.equivalent, ck, _sg, sp) =>
              let (rg, rp) ← liftIffToRaw s1Raw s2Raw h1Canon h2Canon sp
              verifyVerdictCert s1Raw s2Raw .equivalent ck rg rp
            | _ => pure none
        let g := mkApp2 (mkConst ``And) ng1 ng2
        let witsOut := wholeWits ++ alignedWits.filter (fun w => !wholeWits.contains w)
        let expl :=
          if directEq?.isSome then
            "Both S₁ and S₂ are refuted false by kernel-verified counterexamples (direct S₁ ↔ S₂ also certified; BOTH_FALSIFIED takes priority over EQUIVALENT)."
          else
            "Both S₁ and S₂ are refuted false by kernel-verified counterexamples."
        let t1 ← IO.monoMsNow
        return {
          result := {
            leftStmt := pp1, rightStmt := pp2, verdict := .bothFalsified,
            method := "both-refuted",
            explanation := expl,
            witnesses := witsOut, leftSanity := san1Rep, rightSanity := san2Rep,
            componentDiff := alignedComp?, elapsedMs := t1 - t0,
            contractRel := alignedRel, contractCert := alignedCCert?,
            alignment := alignmentNote?, allAlignmentsRefuted := allRefuted,
            alignmentsChecked := outcomes.size, allAlignmentsComplete := allComplete
          }
          certKind := "both_refuted", verdictGoal? := some g, verdictPrf? := some (← mkAndIntro rp1 rp2)
          directEquivCert? := directEq?
        }
      | _, _ => pure ()

  -- 3b. Aligned `EQUIVALENT` (`s1Raw ↔ s2Raw`)
  if let some best := bestAlignedOpt then
    if let some (ck, rg, rp, ec?) := alignedEquivRaw? then
      let t1 ← IO.monoMsNow
      return {
        result := {
          leftStmt := pp1, rightStmt := pp2, verdict := .equivalent,
          method := best.method, explanation := best.explanation,
          witnesses := alignedWits, leftSanity := san1Rep, rightSanity := san2Rep,
          componentDiff := alignedComp?, elapsedMs := t1 - t0,
          contractRel := alignedRel, contractCert := alignedCCert?,
          alignment := alignmentNote?, allAlignmentsRefuted := allRefuted,
          alignmentsChecked := outcomes.size, allAlignmentsComplete := allComplete
        }
        certKind := ck
        verdictGoal? := some rg
        verdictPrf? := some rp
        directEquivCert? := ec?
      }

  -- 4. First-order uninterpreted skeleton instantiated onto concrete `(s1, s2)` and lifted to `(s1Raw, s2Raw)`
  if let some (.equivalent, ck, _sg, sp) := skelOpt then
    let (rg, rp) ← liftIffToRaw s1Raw s2Raw h1Canon h2Canon sp
    let ec? ← verifyVerdictCert s1Raw s2Raw .equivalent ck rg rp
    let t1 ← IO.monoMsNow
    return {
      result := {
        leftStmt := pp1, rightStmt := pp2, verdict := .equivalent,
        method := "first-order-skeleton",
        explanation := "First-order predicate skeletons are logically equivalent (instantiated and kernel-certified on literal statements).",
        witnesses := alignedWits, leftSanity := san1Rep, rightSanity := san2Rep,
        componentDiff := alignedComp?, elapsedMs := t1 - t0,
        contractRel := alignedRel, contractCert := alignedCCert?,
        alignment := alignmentNote?, allAlignmentsRefuted := allRefuted,
        alignmentsChecked := outcomes.size, allAlignmentsComplete := allComplete
      }
      certKind := ck
      verdictGoal? := some rg
      verdictPrf? := some rp
      directEquivCert? := ec?
    }


  -- 5. Truth Separation & Single-Side Falsification (literal `S₁ ∧ ¬S₂'`, `¬S₁' ∧ S₂`, `¬S₁' ∧ ¬S₂'`, `¬S₁'`, `¬S₂'`)
  let truthDivHit? : Option (Verdict × String × String × Expr × Expr) ← do
    if s1Proved && s2Refuted then
      if let (some (_, p1), some (g2, p2)) := (san1.truthProof?, san2.truthProof?) then
        let rp1 ← liftTrueToRaw s1Raw h1Canon p1
        if let some (ng2, rp2) ← liftFalseGoalToRaw s2Raw s2 h2Canon g2 p2 then
          let g := mkApp2 (mkConst ``And) s1Raw ng2
          pure (some (.leftTrueRightFalse, "truth-divergence", "truth_divergence", g, ← mkAndIntro rp1 rp2))
        else pure none
      else pure none
    else if s2Proved && s1Refuted then
      if let (some (g1, p1), some (_, p2)) := (san1.truthProof?, san2.truthProof?) then
        if let some (ng1, rp1) ← liftFalseGoalToRaw s1Raw s1 h1Canon g1 p1 then
          let rp2 ← liftTrueToRaw s2Raw h2Canon p2
          let g := mkApp2 (mkConst ``And) ng1 s2Raw
          pure (some (.rightTrueLeftFalse, "truth-divergence", "truth_divergence", g, ← mkAndIntro rp1 rp2))
        else pure none
      else pure none
    else if s1Refuted && s2Refuted then
      if let (some (g1, p1), some (g2, p2)) := (san1.truthProof?, san2.truthProof?) then
        match ← liftFalseGoalToRaw s1Raw s1 h1Canon g1 p1,
              ← liftFalseGoalToRaw s2Raw s2 h2Canon g2 p2 with
        | some (ng1, rp1), some (ng2, rp2) =>
          let g := mkApp2 (mkConst ``And) ng1 ng2
          pure (some (.bothFalsified, "both-refuted", "both_refuted", g, ← mkAndIntro rp1 rp2))
        | _, _ => pure none
      else pure none
    else pure none

  if let some (v, meth, ck, rg, rp) := truthDivHit? then
    let t1 ← IO.monoMsNow
    return {
      result := {
        leftStmt := pp1, rightStmt := pp2, verdict := v, method := meth,
        explanation := "Statement truth values diverge or both fail with kernel-verified witnesses.",
        witnesses := alignedWits, leftSanity := san1Rep, rightSanity := san2Rep,
        componentDiff := alignedComp?, elapsedMs := t1 - t0,
        contractRel := alignedRel, contractCert := alignedCCert?,
        alignment := alignmentNote?, allAlignmentsRefuted := allRefuted,
        alignmentsChecked := outcomes.size, allAlignmentsComplete := allComplete
      }
      certKind := ck, verdictGoal? := some rg, verdictPrf? := some rp
    }

  if let some best := bestAlignedOpt then
    if best.verdict == Verdict.leftTrueRightFalse || best.verdict == Verdict.rightTrueLeftFalse ||
       best.verdict == Verdict.bothFalsified || best.verdict == Verdict.leftFalsified || best.verdict == Verdict.rightFalsified then
      if let (some vg, some vp) := (best.verdictGoal?, best.verdictPrf?) then
        if let some (rg, rp) ← liftCandidateToRaw best.verdict vg vp then
          let canonMeth :=
            match best.verdict with
            | .leftFalsified => "left-falsified"
            | .rightFalsified => "right-falsified"
            | .bothFalsified => "both-refuted"
            | .leftTrueRightFalse | .rightTrueLeftFalse => "truth-divergence"
            | _ => best.method
          let t1 ← IO.monoMsNow
          let falsWits :=
            if allRefuted then alignedWits
            else if !wholeWits.isEmpty then wholeWits
            else best.witnesses.filter fun w => !w.startsWith "domain:"
          return {
            result := {
              leftStmt := pp1, rightStmt := pp2, verdict := best.verdict,
              method := canonMeth, explanation := best.explanation,
              witnesses := falsWits, leftSanity := san1Rep, rightSanity := san2Rep,
              componentDiff := alignedComp?, elapsedMs := t1 - t0,
              contractRel := alignedRel, contractCert := alignedCCert?,
              alignment := alignmentNote?, allAlignmentsRefuted := allRefuted,
              alignmentsChecked := outcomes.size, allAlignmentsComplete := allComplete
            }
            certKind := best.verdictCertKind, verdictGoal? := some rg, verdictPrf? := some rp
          }

  if s1Refuted then
    if let some (g1, p1) := san1.truthProof? then
      if let some (rg, rp1) ← liftFalseGoalToRaw s1Raw s1 h1Canon g1 p1 then
        let t1 ← IO.monoMsNow
        return {
          result := {
            leftStmt := pp1, rightStmt := pp2, verdict := .leftFalsified,
            method := "left-falsified",
            explanation := "Reference statement S₁ is falsified by a concrete kernel-verified counterexample (S₂ open).",
            witnesses := alignedWits, leftSanity := san1Rep, rightSanity := san2Rep,
            componentDiff := alignedComp?, elapsedMs := t1 - t0,
            contractRel := alignedRel, contractCert := alignedCCert?,
            alignment := alignmentNote?, allAlignmentsRefuted := allRefuted,
            alignmentsChecked := outcomes.size, allAlignmentsComplete := allComplete
          }
          certKind := "left_falsified", verdictGoal? := some rg, verdictPrf? := some rp1
        }

  if s2Refuted then
    if let some (g2, p2) := san2.truthProof? then
      if let some (rg, rp2) ← liftFalseGoalToRaw s2Raw s2 h2Canon g2 p2 then
        let t1 ← IO.monoMsNow
        return {
          result := {
            leftStmt := pp1, rightStmt := pp2, verdict := .rightFalsified,
            method := "right-falsified",
            explanation := "Candidate statement S₂ is falsified by a concrete kernel-verified counterexample (S₁ open).",
            witnesses := alignedWits, leftSanity := san1Rep, rightSanity := san2Rep,
            componentDiff := alignedComp?, elapsedMs := t1 - t0,
            contractRel := alignedRel, contractCert := alignedCCert?,
            alignment := alignmentNote?, allAlignmentsRefuted := allRefuted,
            alignmentsChecked := outcomes.size, allAlignmentsComplete := allComplete
          }
          certKind := "right_falsified", verdictGoal? := some rg, verdictPrf? := some rp2
        }

  -- 6. Relevant Whole-Statement Implication, Aligned Implication, Skeleton Implication & Both-Provably-True UNKNOWN
  let imp12? ← cachedClosedRelevantImp false s1 s2 (some impCache)
  let imp21? ← cachedClosedRelevantImp true s1 s2 (some impCache)

  if let some (g, p, _) := imp12? then record .impliesLeftOnly "one_way_relevant_imp" (some (g, p))
  if let some (g, p, _) := imp21? then record .impliesRightOnly "one_way_relevant_imp" (some (g, p))
  if let (some (g12, p12, _), some (g21, p21, _)) := (imp12?, imp21?) then
    if !s1Proved && !s2Proved && g12 == (← mkArrow s1 s2) && g21 == (← mkArrow s2 s1) then
      let canonIff ← mkAppM ``Iff.intro #[p12, p21]
      let (rg, rp) ← liftIffToRaw s1Raw s2Raw h1Canon h2Canon canonIff
      let ec? ← verifyVerdictCert s1Raw s2Raw .equivalent "oracle_biconditional" rg rp
      let t1 ← IO.monoMsNow
      return {
        result := {
          leftStmt := pp1, rightStmt := pp2, verdict := .equivalent,
          method := "oracle-biconditional",
          explanation := "Neither statement is trivially provable alone, and literal S₁ ↔ S₂ is kernel-certified.",
          witnesses := #[], leftSanity := san1Rep, rightSanity := san2Rep,
          componentDiff := alignedComp?, elapsedMs := t1 - t0,
          contractRel := alignedRel, contractCert := alignedCCert?,
          alignment := alignmentNote?, allAlignmentsRefuted := allRefuted,
          alignmentsChecked := outcomes.size, allAlignmentsComplete := allComplete
        }
        certKind := "oracle_biconditional", verdictGoal? := some rg, verdictPrf? := some rp
        directEquivCert? := ec?
      }

  -- Aligned Contract one-way implication (preserves Layer 2 domain/conclusion/EUF relation!)
  if let some best := bestAlignedOpt then
    if best.verdict == Verdict.impliesLeftOnly || best.verdict == Verdict.impliesRightOnly then
      if let (some vg, some vp) := (best.verdictGoal?, best.verdictPrf?) then
        if let some (rg, rp) ← liftCandidateToRaw best.verdict vg vp then
          let levelSpecCert? ←
            if best.levelSpecializedEquiv then
              match best.levelSpecializedEquivGoal?, best.levelSpecializedEquivPrf? with
              | some lg, some lp =>
                match ← liftIffGoalToRaw s1Raw s2Raw s1 s2 h1Canon h2Canon lg lp with
                | some (rgSpec, rpSpec) => verifyLevelSpecializedEquivCert s1Raw s2Raw rgSpec rpSpec
                | none => pure none
              | _, _ => pure none
            else pure none
          let t1 ← IO.monoMsNow
          return {
            result := {
              leftStmt := pp1, rightStmt := pp2, verdict := best.verdict,
              method := best.method, explanation := best.explanation,
              witnesses := alignedWits, leftSanity := san1Rep, rightSanity := san2Rep,
              componentDiff := alignedComp?, elapsedMs := t1 - t0,
              contractRel := alignedRel, contractCert := alignedCCert?,
              alignment := alignmentNote?, allAlignmentsRefuted := allRefuted,
              alignmentsChecked := outcomes.size, allAlignmentsComplete := allComplete,
              levelSpecializedEquiv := levelSpecCert?.isSome,
              levelSpecializedEquivCert := levelSpecCert?
            }
            certKind := best.verdictCertKind, verdictGoal? := some rg, verdictPrf? := some rp
          }

  -- Concrete instantiated First-Order Skeleton one-way implication (`IMPLIES_LEFT_ONLY` / `IMPLIES_RIGHT_ONLY`)
  if let some (sv, ck, _sg, sp) := skelOpt then
    if sv == Verdict.impliesLeftOnly || sv == Verdict.impliesRightOnly then
      if let some (rg, rp) ← liftCandidateToRaw sv _sg sp then
        let t1 ← IO.monoMsNow
        return {
          result := {
            leftStmt := pp1, rightStmt := pp2, verdict := sv,
            method := "first-order-skeleton",
            explanation := "First-order predicate skeleton establishes one-way closed implication; converse is unresolved.",
            witnesses := alignedWits, leftSanity := san1Rep, rightSanity := san2Rep,
            componentDiff := alignedComp?, elapsedMs := t1 - t0,
            contractRel := alignedRel, contractCert := alignedCCert?,
            alignment := alignmentNote?, allAlignmentsRefuted := allRefuted,
            alignmentsChecked := outcomes.size, allAlignmentsComplete := allComplete
          }
          certKind := ck, verdictGoal? := some rg, verdictPrf? := some rp
        }

  -- Both independently provable truths without aligned/skeleton connection -> honest UNKNOWN (NOT UNRELATED_TRUE!)
  if s1Proved && s2Proved then
    let bothTrueCert? : Option KernelCert ← do
      match san1.truthProof?, san2.truthProof? with
      | some (_, p1), some (_, p2) =>
        let rp1 ← liftTrueToRaw s1Raw h1Canon p1
        let rp2 ← liftTrueToRaw s2Raw h2Canon p2
        let andGoal := mkApp2 (mkConst ``And) s1Raw s2Raw
        let andPrf ← mkAndIntro rp1 rp2
        mkKernelCert "trivially_equivalent_both_true" andGoal andPrf
      | _, _ => pure none
    let t1 ← IO.monoMsNow
    return {
      result := {
        leftStmt := pp1, rightStmt := pp2, verdict := .unknown,
        method := "both-provably-true-unaligned",
        explanation := "Both S₁ and S₂ are independently provable truths; equivalence/implication not established (mapped to UNKNOWN).",
        witnesses := alignedWits, leftSanity := san1Rep, rightSanity := san2Rep,
        componentDiff := alignedComp?, elapsedMs := t1 - t0,
        contractRel := alignedRel, contractCert := alignedCCert?,
        alignment := alignmentNote?, allAlignmentsRefuted := allRefuted,
        alignmentsChecked := outcomes.size, allAlignmentsComplete := allComplete
      }
      trivialBothTrueCert? := bothTrueCert?
    }

  if let (some (g12, p12, _), none) := (imp12?, imp21?) then
    if let some (rg, rp) ← liftImp12GoalToRaw s1Raw s2Raw s1 s2 h1Canon h2Canon g12 p12 then
      let levelSpecCert? ←
        match g12 with
        | .forallE _ d b .default =>
          if d != s1 then buildDefEqLevelSpecCert? s1Raw s2Raw s1 s2 h1Canon h2Canon d b else pure none
        | _ => pure none
      let t1 ← IO.monoMsNow
      return {
        result := {
          leftStmt := pp1, rightStmt := pp2, verdict := .impliesLeftOnly,
          method := "one-way-relevant-implication",
          explanation := "Relevant implication S₁ → S₂ kernel-certified; converse direction unresolved.",
          witnesses := alignedWits, leftSanity := san1Rep, rightSanity := san2Rep,
          componentDiff := alignedComp?, elapsedMs := t1 - t0,
          contractRel := alignedRel, contractCert := alignedCCert?,
          alignment := alignmentNote?, allAlignmentsRefuted := allRefuted,
          alignmentsChecked := outcomes.size, allAlignmentsComplete := allComplete,
          levelSpecializedEquiv := levelSpecCert?.isSome,
          levelSpecializedEquivCert := levelSpecCert?
        }
        certKind := "one_way_relevant_imp", verdictGoal? := some rg, verdictPrf? := some rp
      }

  if let (none, some (g21, p21, _)) := (imp12?, imp21?) then
    if let some (rg, rp) ← liftImp21GoalToRaw s1Raw s2Raw s1 s2 h1Canon h2Canon g21 p21 then
      let levelSpecCert? ←
        match g21 with
        | .forallE _ d b .default =>
          if d != s2 then buildDefEqLevelSpecCert? s1Raw s2Raw s1 s2 h1Canon h2Canon b d else pure none
        | _ => pure none
      let t1 ← IO.monoMsNow
      return {
        result := {
          leftStmt := pp1, rightStmt := pp2, verdict := .impliesRightOnly,
          method := "one-way-relevant-implication",
          explanation := "Relevant implication S₂ → S₁ kernel-certified; converse direction unresolved.",
          witnesses := alignedWits, leftSanity := san1Rep, rightSanity := san2Rep,
          componentDiff := alignedComp?, elapsedMs := t1 - t0,
          contractRel := alignedRel, contractCert := alignedCCert?,
          alignment := alignmentNote?, allAlignmentsRefuted := allRefuted,
          alignmentsChecked := outcomes.size, allAlignmentsComplete := allComplete,
          levelSpecializedEquiv := levelSpecCert?.isSome,
          levelSpecializedEquivCert := levelSpecCert?
        }
        certKind := "one_way_relevant_imp", verdictGoal? := some rg, verdictPrf? := some rp
      }

  let t1 ← IO.monoMsNow
  return {
    result := {
      leftStmt := pp1, rightStmt := pp2, verdict := .unknown,
      method := "exhausted",
      explanation := "Honest UNKNOWN: could not certify any closed-proposition theorem template within pure kernel/language mechanisms.",
      witnesses := alignedWits, leftSanity := san1Rep, rightSanity := san2Rep,
      componentDiff := alignedComp?, elapsedMs := t1 - t0,
      contractRel := alignedRel, contractCert := alignedCCert?,
      alignment := alignmentNote?, allAlignmentsRefuted := allRefuted,
      alignmentsChecked := outcomes.size, allAlignmentsComplete := allComplete
    }
  }


/--
Build Layer 2 (`LogicalRelationLayer`) and synced `OverallRelationV1` projection:
- Syncs `status` and `certificate` for `LEFT_FALSIFIED`, `RIGHT_FALSIFIED`, `VACUOUS_LEFT`, `VACUOUS_RIGHT`.
- Preserves directly proved `S₁ → S₂`, `S₂ → S₁`, and `S₁ ↔ S₂` facts even alongside falsification/vacuity.
- Explicitly distinguishes "both true but structurally different" vs "both false (including masked direct equivalence)".
-/
private def buildLogicalRelationAndOverall (res : DiffResult) (resRed : ResidualReduction)
    (summary : WholeSummary) (vacOverallCert? : Option KernelCert) :
    LogicalRelationLayer × OverallRelationV1 := Id.run do
  let l := summary.truth.left
  let r := summary.truth.right
  let lt := l.status == .provedTrue || l.isVacuous
  let rt := r.status == .provedTrue || r.isVacuous
  let lf := l.status == .refutedFalse
  let rf := r.status == .refutedFalse
  let abTriv := lf || rt
  let baTriv := rf || lt
  let tier := summary.iffCert.map (fun c => classifyEquivalenceTier c.certKind)
  let dir (counterexample : Bool) (cert : Option KernelCert) (byTruth : Bool) :=
    if counterexample then "DISPROVED"
    else if cert.isSome then "PROVED"
    else if byTruth then "PROVED_TRIVIALLY"
    else "UNPROVED"
  let exactNeg := resRed.status == .reduced && resRed.refuted &&
    resRed.targetKind == some .closedIff && resRed.exactRefuteCert.isSome
  let (status, cert) :=
    if (lt && rf) || (lf && rt) then ("INEQUIVALENT", vacOverallCert? <|> res.kernelCert)
    else if lf && rf then ("TRIVIALLY_EQUIVALENT_BOTH_FALSE",
      res.kernelCert.map fun c => { c with certKind := "trivially_equivalent_both_false" })
    else if summary.iffCert.isSome then ("EQUIVALENT", summary.iffCert)
    else if lt && rt then ("TRIVIALLY_EQUIVALENT_BOTH_TRUE", vacOverallCert? <|> res.kernelCert)
    else if exactNeg then ("INEQUIVALENT", resRed.exactRefuteCert)
    else match res.verdict with
      | .vacuousLeft => ("VACUOUS_LEFT", res.kernelCert)
      | .vacuousRight => ("VACUOUS_RIGHT", res.kernelCert)
      | .leftFalsified => ("LEFT_FALSIFIED", res.kernelCert)
      | .rightFalsified => ("RIGHT_FALSIFIED", res.kernelCert)
      | .bothDirections => ("BOTH_DIRECTIONS_PROVED", res.kernelCert)
      | .impliesLeftOnly => ("A_IMPLIES_B_REVERSE_OPEN", summary.forward)
      | .impliesRightOnly => ("B_IMPLIES_A_REVERSE_OPEN", summary.backward)
      | _ => if lt then ("LEFT_PROVED_TRUE", l.certificate)
             else if rt then ("RIGHT_PROVED_TRUE", r.certificate)
             else ("NEITHER_PROVED", none)
  let warning : Option String :=
    if lf && rf && summary.iffCert.isSome then
      some "Both statements have refutation certificates and a direct equivalence proof."
    else if lt && rt && res.allAlignmentsRefuted then
      some "Both statements hold. The structural layer records a witness for each admissible correspondence."
    else if tier == some "ALIGNED_COMPONENT_SEARCH" then some "Equivalence uses proofs of aligned components."
    else if tier == some "CLOSED_LOGIC_ONLY" then some "The equivalence certificate compares the closed propositions."
    else none
  let layer : LogicalRelationLayer := {
    status, equivalenceTier := tier, advisoryWarning := warning, certificate := cert
    aImpliesB := dir (lt && rf) summary.forward abTriv
    bImpliesA := dir (rt && lf) summary.backward baTriv
    aImpliesBByTruth := abTriv, bImpliesAByTruth := baTriv
    aImpliesBProvedDirectly := summary.forward.isSome, bImpliesAProvedDirectly := summary.backward.isSome
    aImpliesBCert := summary.forward, bImpliesACert := summary.backward
    equivProvedDirectly := summary.iffCert.isSome, equivCert := summary.iffCert
    equivCertKind := summary.iffCert.map (·.certKind) }
  return (layer, { status, equivalenceTier := tier, advisoryWarning := warning,
                   aImpliesB := layer.aImpliesB, bImpliesA := layer.bImpliesA, certificate := cert })

/-- Build Layer 3 (`StructuralDiffLayer`) preserving alignment, component diff, and residual independently. -/
private def buildStructuralDiffLayer (res : DiffResult) (resRed : ResidualReduction) : StructuralDiffLayer :=
  let isAligned := res.componentDiff.isSome || res.alignmentsChecked > 0 || res.contractRel == .alignedEquivalent
  {
    aligned := isAligned
    alignmentNote := res.alignment
    alignmentsChecked := res.alignmentsChecked
    allAlignmentsComplete := res.allAlignmentsComplete
    allAlignmentsRefuted := res.allAlignmentsRefuted
    contractRel := res.contractRel
    hasContractCert := res.contractCert.isSome
    contractCertKind := res.contractCert.map (·.certKind)
    componentDiff := res.componentDiff
    residual := some resRed
  }

private def formatSidePrefix (sideLabel? : Option String) : String :=
  match sideLabel? with
  | some side => s!"[{side}] "
  | none      => ""

/--
Validate that an elaborated expression is a valid, closed-error-free `Prop` statement
containing no `sorry` (including elaboration error recovery `sorry`) and no unresolved metavariables.
-/
def validatePropExpr (e : Expr) (sideLabel? : Option String := none) (src? : Option String := none) :
    MetaM Expr := do
  let e ← instantiateMVars e
  let pfx := formatSidePrefix sideLabel?
  let srcDesc ←
    match src? with
    | some s => pure s!"`{s}`"
    | none   => pure s!"{← ppExpr e}"
  if e.hasSorry then
    throwError "{pfx}Invalid proposition {srcDesc}: contains `sorry` (or recovery `sorry` from an elaboration error)"
  if e.hasExprMVar then
    throwError "{pfx}Invalid proposition {srcDesc}: contains unresolved metavariables: {← ppExpr e}"
  let ty ← inferType e
  if !(← isProp e <||> withoutModifyingState (isDefEq ty (mkSort .zero))) then
    throwError "{pfx}Invalid proposition {srcDesc}: has type `{← ppExpr ty}`, expected `Prop`"
  return e

/-- Enrich an unresolved side after the original comparison has collected direct and
universe-specialized facts. New refutations cannot short-circuit those searches. -/
private def augmentSideWithPass2 (sRaw : Expr) (side : SanityReport) :
    TermElabM (SanityReport × Option String) := do
  if side.truthStatus != .contingentOrOpen || side.isVacuous then return (side, none)
  let (canon, hCanon) ← canonicalizeStmtWithProof sRaw
  let some (w, assigns, g, p) ← secondPassSanityHit? canon | return (side, none)
  let cert? ← match ← liftFalseGoalToRaw sRaw canon hCanon g p with
    | some (rg, rp) => mkKernelCert "proved_false" rg rp
    | none => pure none
  let some c := cert? | do
    recordPass2CertLiftFailure
    return (side, none)
  if let some sources := extractPass2SourcesFromLabel w then recordPass2CertVerified sources
  return ({ side with truthStatus := .refutedFalse w, truthCert := some c, counterexample := some assigns }, some w)

/--
Main Cedar-style differential analyzer between two elaborated Lean propositions `s1` and `s2`,
enforcing the Zero-TCB invariant that every non-`UNKNOWN` verdict carries a synchronous C++ kernel
`KernelCert` whose theorem type matches `(s1Raw, s2Raw)`'s exact template and uses only `{propext, Classical.choice, Quot.sound}`.
Runs `Residual R` reduction strictly post-decision and returns `(DiffResult, some (rExpr, suffPrf))` when reduced.
-/
private def compareExprsCollecting (s1 s2 : Expr) (leftLabel : Option String := none) (rightLabel : Option String := none) :
    TermElabM (DiffResult × Option (Expr × Expr)) := do
  let s1 ← validatePropExpr s1 (some "left") leftLabel
  let s2 ← validatePropExpr s2 (some "right") rightLabel
  let s1RawOrig ← generalizeUniverseMVars s1
  let s2RawOrig ← generalizeUniverseMVars s2
  let lLbl ← match leftLabel with | some s => pure s | none => pure s!"{← ppExpr s1RawOrig}"
  let rLbl ← match rightLabel with | some s => pure s | none => pure s!"{← ppExpr s2RawOrig}"
  let (s1Raw, s2Raw) := alignEntrypointUniverseParams s1RawOrig s2RawOrig
  let facts ← IO.mkRef #[]
  let trace ← IO.mkRef ({ left := s1Raw, right := s2Raw } : AlignmentTrace)
  let evidence : EvidenceSink ← IO.mkRef #[]
  let pending ← searchStatements facts trace evidence s1Raw s2Raw (some lLbl) (some rLbl)
  let baseRes ← enforceCertifiedResult s1RawOrig s2RawOrig pending
  let (s1RawRes, s1Canon, h1Canon, s2RawRes, s2Canon, h2Canon, lvlAlignComplete) ← do
    if baseRes.verdict == .unknown || baseRes.verdict == .impliesLeftOnly || baseRes.verdict == .impliesRightOnly then
      let (c1, p1) ← canonicalizeStmtWithProof s1Raw
      let (c2, p2) ← canonicalizeStmtWithProof s2Raw
      let (bijs, substTrunc) ← discoverBinderLevelSubstsWithStatus c1 c2 false
      let lvlComp := !substTrunc
      match bijs[0]? with
      | some (_, c2Ren, .exactOrBijective) =>
        if c2Ren != c2 then
          match instantiateRawAndCanon s2Raw c2 p2 c2Ren with
          | some (s2RR, h2CR) => pure (s1Raw, c1, p1, s2RR, c2Ren, h2CR, lvlComp)
          | none => pure (s1Raw, c1, p1, s2Raw, c2, p2, lvlComp)
        else
          pure (s1Raw, c1, p1, s2Raw, c2, p2, lvlComp)
      | _ => pure (s1Raw, c1, p1, s2Raw, c2, p2, lvlComp)
    else
      let r1 := mkApp (Lean.mkConst ``Iff.refl) s1Raw
      let r2 := mkApp (Lean.mkConst ``Iff.refl) s2Raw
      pure (s1Raw, s1Raw, r1, s2Raw, s2Raw, r2, true)
  let closedImp? : Option (Bool × Expr) ← do
    if baseRes.kernelCert.isSome then
      match baseRes.verdict, pending.verdictGoal?, pending.verdictPrf? with
      | .impliesLeftOnly, some vg, some vp =>
        if vg == (← mkArrow s1RawRes s2RawRes) then pure (some (true, vp)) else pure none
      | .impliesRightOnly, some vg, some vp =>
        if vg == (← mkArrow s2RawRes s1RawRes) then pure (some (false, vp)) else pure none
      | _, _, _ => pure none
    else pure none
  let (resRed, rPair?) ← computeResidualReduction s1RawRes s2RawRes s1Canon s2Canon h1Canon h2Canon baseRes closedImp? lvlAlignComplete (← evidence.get)
  let vacOverallCert? ← verifyVacuousOverallCert s1RawOrig s2RawOrig pending
  let mut allFacts := ← facts.get
  for (v, c?) in #[(baseRes.verdict, baseRes.kernelCert), (.bothTrue, pending.trivialBothTrueCert?),
      (.equivalent, pending.directEquivCert?)] do
    if let some c := c? then allFacts := allFacts.push ⟨v, c, none, none⟩
  let baseRes ← if ← pass2EntryEnabled "LEANDIFF_PASS2_SINGLE" true then do
    let (left, lw) ← augmentSideWithPass2 s1Raw baseRes.leftSanity
    let (right, rw) ← augmentSideWithPass2 s2Raw baseRes.rightSanity
    let mut witnesses := baseRes.witnesses
    if let some w := lw then witnesses := witnesses.push s!"¬S₁: {w}"
    if let some w := rw then witnesses := witnesses.push s!"¬S₂: {w}"
    pure { baseRes with leftSanity := left, rightSanity := right, witnesses }
  else pure baseRes
  let summary ← summarizeWholeFacts s1Raw s2Raw baseRes.leftSanity baseRes.rightSanity allFacts
  let stmtTruth := summary.truth
  let method := match summary.verdict with
    | .bothTrue => "both-proved-true"
    | .bothFalsified => "both-refuted"
    | .leftFalsified => "left-falsified"
    | .rightFalsified => "right-falsified"
    | .leftTrueRightFalse | .rightTrueLeftFalse => "truth-divergence"
    | _ => if summary.verdict == baseRes.verdict then baseRes.method else "certified-relation"
  let explanation := if summary.verdict == baseRes.verdict then baseRes.explanation else
    s!"Certified whole-statement result {summary.verdict}. A: {stmtTruth.left.status}, B: {stmtTruth.right.status}."
  let baseRes := { baseRes with verdict := summary.verdict, kernelCert := summary.certificate, method, explanation }
  let (logRel, relV1) := buildLogicalRelationAndOverall baseRes resRed summary vacOverallCert?
  let trace ← trace.get
  let structDiff := buildStructuralDiffLayer baseRes resRed
  -- Additive-only 10-A metadata: record independent single-statement provability from already-computed sanity reports
  -- without altering any verdict, certificate, certKind, residual computation, or downstream prover behavior.
  let s1Proved := stmtTruth.left.status == .provedTrue || stmtTruth.left.isVacuous
  let s2Proved := stmtTruth.right.status == .provedTrue || stmtTruth.right.isVacuous
  let leftElab? ← inspectElaboratedStmt s1RawOrig none none
  let rightElab? ← inspectElaboratedStmt s2RawOrig none none
  -- Reporting is deliberately last. No inference or coverage calculation consumes this data.
  let structDiff ← withoutModifyingState do
    let checked := fun (s : Expr) (fallback : Bool) => do
      if fallback then pure false else pure (← checkedContractDecomp? s).isSome
    let observation ← if structDiff.aligned then pure none else do
      let left ← observeStatementStructure trace.left
      let right ← observeStatementStructure trace.right
      pure (some { left, right, enumerationExhausted := trace.exhausted,
                   reason := classifyAlignmentObservation left right trace.exhausted } : Option StructuralObservation)
    pure { structDiff with
      correspondences := trace.correspondences
      observation := observation
      leftDecompositionVerified := ← checked trace.left baseRes.leftSanity.normalizationFallback
      rightDecompositionVerified := ← checked trace.right baseRes.rightSanity.normalizationFallback }
  return ({
    baseRes with
    residual := some resRed
    overallRelationV1 := some relV1
    universeMismatchInferences := summary.universeMismatchInferences
    statementTruth := some stmtTruth
    logicalRelation := some logRel
    structuralDiff := some structDiff
    s1Proved := s1Proved
    s2Proved := s2Proved
    anySideProved := s1Proved || s2Proved
    leftElaborated := leftElab?
    rightElaborated := rightElab?
  }, rPair?)

def compareExprsWithResidualProof (s1 s2 : Expr) (leftLabel : Option String := none) (rightLabel : Option String := none)
    (diagnostics? : Option (IO.Ref Pass2Diag) := none) :
    TermElabM (DiffResult × Option (Expr × Expr)) := do
  let ref ← match diagnostics? with
    | some existing => pure existing
    | none => IO.mkRef {}
  let (result, residual) ← withPass2Diagnostics ref (compareExprsCollecting s1 s2 leftLabel rightLabel)
  return ({ result with pass2Diag := some (← ref.get) }, residual)

/-- Standard differential analyzer entrypoint returning `DiffResult`. -/
def compareExprs (s1 s2 : Expr) (leftLabel : Option String := none) (rightLabel : Option String := none) :
    TermElabM DiffResult := do
  return (← compareExprsWithResidualProof s1 s2 leftLabel rightLabel).1

private def collectErrorMessages (msgs : MessageLog) : IO (Array String) := do
  let mut errs : Array String := #[]
  for m in msgs.toList do
    if m.severity == .error then
      errs := errs.push (← m.toString)
  return errs

/-- Parse and elaborate a string into a valid Lean `Prop` expression, propagating any error with optional side attribution. -/
def parsePropStringWithSide (code : String) (sideLabel? : Option String := none) : TermElabM Expr := do
  let env ← getEnv
  let pfx := formatSidePrefix sideLabel?
  let wrapped := s!"open scoped BigOperators Topology in ({code})"
  let stx ← match Parser.runParserCategory env `term wrapped with
    | .ok s => pure s
    | .error _ =>
      match Parser.runParserCategory env `term code with
      | .ok s => pure s
      | .error err => throwError "{pfx}Parse error in `{code}`: {err}"
  let prevMsgs ← Core.getMessageLog
  Core.resetMessageLog
  let elabRes : Except Exception (Expr × Array String) ←
    try
      let e ← Term.withoutErrToSorry do
        let e0 ← elabType stx
        synthesizeSyntheticMVarsNoPostponing
        return e0
      let errs ← collectErrorMessages (← Core.getMessageLog)
      Core.setMessageLog prevMsgs
      pure (.ok (e, errs))
    catch ex =>
      let errs ← collectErrorMessages (← Core.getMessageLog)
      Core.setMessageLog prevMsgs
      let exMsg ← ex.toMessageData.toString
      let msg :=
        if errs.isEmpty then exMsg
        else String.intercalate "\n" (errs.push exMsg).toList
      pure (.error (Exception.error stx m!"{pfx}Elaboration error in `{code}`: {msg}"))
  let e ←
    match elabRes with
    | .error ex => throw ex
    | .ok (e, errs) =>
      if !errs.isEmpty then
        throwError "{pfx}Elaboration error in `{code}`: {String.intercalate "\n" errs.toList}"
      pure e
  let e ← generalizeUniverseMVars e
  validatePropExpr e sideLabel? (some code)

/-- Parse a string into a Lean `Prop` expression (with `BigOperators` and `Topology` scopes active). -/
def parsePropString (code : String) : TermElabM Expr :=
  parsePropStringWithSide code none

/-- Compare two statement strings in `TermElabM`. -/
def compareStmtStrings (s1Code s2Code : String) : TermElabM DiffResult := do
  let e1 ← parsePropStringWithSide s1Code (some "left")
  let e2 ← parsePropStringWithSide s2Code (some "right")
  compareExprs e1 e2 (some s1Code) (some s2Code)

end LeanStatDiff