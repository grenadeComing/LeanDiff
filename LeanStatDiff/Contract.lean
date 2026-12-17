import Lean
import LeanStatDiff.Types
import LeanStatDiff.Cert
import LeanStatDiff.Decompose
import LeanStatDiff.Prover
import LeanStatDiff.Counterexample

namespace LeanStatDiff

open Lean Meta Elab Term

/-- Per-statement sanity report coupled with exact verified closed kernel proof terms. -/
structure SanityWithCert where
  report          : SanityReport
  vacuousCert?    : Option (Expr × Expr × Expr × Expr) := none  -- `(cForm, sCanonIffCForm, negPreGoal, negPrePrf)`
  antiValidCert?  : Option (Expr × Expr) := none  -- `(∀ x⃗, (pre → ¬conc), prf)`
  redundantCert?  : Option (Expr × Expr) := none  -- `(∀ x⃗, conc, prf)`
  truthProof?     : Option (Expr × Expr) := none  -- `(S, prf)` or `(¬S, prf)`
  counterexample? : Option (Array BindingAssignment) := none
  deriving Inhabited

/-- Outcome of evaluating a single aligned binder candidate across Layer 1 (closed prop) and Layer 2 (contract diff). -/
structure CandidateOutcome where
  verdict         : Verdict
  method          : String
  explanation     : String
  witnesses       : Array String
  compDiff        : ComponentDiff
  rank            : Nat
  verdictCertKind : String := "none"
  verdictGoal?    : Option Expr := none  -- Literal goal over `(s1Canon, s2Canon)`
  verdictPrf?     : Option Expr := none  -- Proof term for `verdictGoal?`
  contractRel     : ContractRelation := .none
  contractCert?   : Option KernelCert := none
  alignmentDesc   : String := ""
  isIdentityOrder            : Bool := false
  isNameMatched              : Bool := false
  refuteCert?                : Option KernelCert := none
  levelSpecializedEquiv      : Bool := false
  levelSpecializedEquivGoal? : Option Expr := none
  levelSpecializedEquivPrf?  : Option Expr := none
  leftRefutation?            : Option (Expr × Expr) := none
  rightRefutation?           : Option (Expr × Expr) := none
  directImp12?               : Option (Expr × Expr) := none
  directImp21?               : Option (Expr × Expr) := none
  deriving Inhabited

/-- Canonical hyphenated method name so falsification/divergence outcomes never leak underscore certKinds or subsumption labels. -/
private def canonicalOutcomeMethod (v : Verdict) (fallback : String) : String :=
  match v with
  | .leftFalsified      => "left-falsified"
  | .rightFalsified     => "right-falsified"
  | .bothFalsified      => "both-refuted"
  | .leftTrueRightFalse => "truth-divergence"
  | .rightTrueLeftFalse => "truth-divergence"
  | _                   => fallback

/-- Result of comparing two predicates `P(vars)` and `Q(vars)` with actual proof/witness artifacts. -/
structure PredDiff where
  status   : String  -- "equivalent" | "left_stronger" | "right_stronger" | "incomparable" | "unknown"
  pTaut    : Bool
  qTaut    : Bool
  pqImp?   : Option (Expr × Expr) := none   -- `(∀ x⃗, p → q, prf)`
  qpImp?   : Option (Expr × Expr) := none   -- `(∀ x⃗, q → p, prf)`
  pointPQ? : Option WitnessPoint := none
  pointQP? : Option WitnessPoint := none
  witPQ?   : Option (String × Array BindingAssignment × Expr × Expr) := none -- `(label, assigns, ¬(∀ x⃗, p → q), prf)`
  witQP?   : Option (String × Array BindingAssignment × Expr × Expr) := none -- `(label, assigns, ¬(∀ x⃗, q → p), prf)`
  deriving Inhabited

inductive EvidenceComponent where
  | premise | unconditional | shared
  deriving BEq, Inhabited, ToJson, FromJson

/-- Only closed terms cross the alignment boundary. A consumer rebuilds the type and
    rechecks the proof in its own environment before using any of the fields. -/
structure DirectionProof where
  component : EvidenceComponent
  reverse : Bool
  negative : Bool
  goal : Expr
  proof : Expr
  label : String := ""
  point? : Option WitnessPoint := none
  pointAxioms : Array String := #[]
  assignments : Array BindingAssignment := #[]
  specialized : Bool := false
  axioms : Array String := #[]
  deriving Inhabited

structure CandidateEvidence where
  facts : Array DirectionProof := #[]
  deriving Inhabited

abbrev EvidenceSink := IO.Ref (Array CandidateEvidence)

private def PredDiff.closedFacts (d : PredDiff) (part : EvidenceComponent) : MetaM (Array DirectionProof) := do
  let mut facts := #[]
  for reverse in #[false,true] do
    let keep (neg : Bool) (g p : Expr) (label : String) (assignments : Array BindingAssignment) :
        MetaM (Option DirectionProof) := do
      let g ← instantiateMVars g
      let p ← instantiateMVars p
      if g.hasFVar || g.hasMVar || g.hasLooseBVars || p.hasFVar || p.hasMVar || p.hasLooseBVars then return none
      let some axs ← verifyInKernelWithAxioms g p | return none
      return some { component := part, reverse, negative := neg, goal := g, proof := p, label, assignments, axioms := axs }
    if let some (g,p) := (if reverse then d.qpImp? else d.pqImp?) then
      if let some f ← keep false g p "" #[] then facts := facts.push f
    if let some (lbl,xs,g,p) := (if reverse then d.witQP? else d.witPQ?) then
      if let some f ← keep true g p lbl xs then
        facts := facts.push {f with point? := if reverse then d.pointQP? else d.pointPQ?}
  return facts

private def isArithGlueHead (n : Name) : Bool :=
  n == ``HAdd.hAdd || n == ``HSub.hSub || n == ``HMul.hMul || n == ``HDiv.hDiv ||
  n == ``HPow.hPow || n == ``HMod.hMod || n == ``Neg.neg || n == ``OfNat.ofNat ||
  n == ``Nat.cast || n == ``Int.cast || n == ``Rat.cast ||
  n == ``Eq || n == ``Ne || n == ``LT.lt || n == ``LE.le || n == ``GT.gt || n == ``GE.ge ||
  n == ``And || n == ``Or || n == ``Not || n == ``Iff || n == ``Exists

private partial def astSize : Expr → Nat
  | .app f a => 1 + astSize f + astSize a
  | _ => 1

/-- Collect non-Prop, non-Sort, non-Typeclass compound subterms eligible for EUF subject abstraction. -/
private partial def collectEufSubjects (e : Expr) (inRelArg : Bool) (accRef : IO.Ref (Array (Expr × Nat))) : MetaM Unit := do
  if e.hasLooseBVars then return
  let tryAdd (sub : Expr) : MetaM Unit := do
    if sub.isApp && !sub.hasLooseBVars && !sub.hasExprMVar then
      let isArith := match sub.getAppFn with | .const c _ => isArithGlueHead c | _ => false
      if inRelArg || !isArith then
        let tyOk ← tryCatchRuntimeEx (do
          let ty ← inferType sub
          if ty.isSort || (← isProp sub) || (← isProp ty) then return false
          match ty.getAppFn with
          | .const tc _ => return !(isClass (← getEnv) tc)
          | _ => return true) (fun _ => pure false)
        if tyOk then
          let sz := astSize sub
          if sz >= 3 then
            let cur ← accRef.get
            if cur.size < 16 then
              accRef.modify (·.push (sub, sz))

  if e.isAppOfArity ``LT.lt 4 || e.isAppOfArity ``LE.le 4 ||
     e.isAppOfArity ``GT.gt 4 || e.isAppOfArity ``GE.ge 4 then
    let lhs := e.getArg! 2
    let rhs := e.getArg! 3
    collectEufSubjects lhs true accRef
    collectEufSubjects rhs true accRef
    return
  if e.isAppOfArity ``Eq 3 then
    let lhs := e.getArg! 1
    let rhs := e.getArg! 2
    collectEufSubjects lhs true accRef
    collectEufSubjects rhs true accRef
    return
  tryAdd e
  match e with
  | .app f a =>
    collectEufSubjects f false accRef
    collectEufSubjects a false accRef
  | .mdata _ b => collectEufSubjects b inRelArg accRef
  | _ => pure ()

/-- Replace occurrences structurally isomorphic to `target` in `e` with `y`. -/
private def replaceSubjectWithVar (e target y : Expr) : MetaM Expr := do
  let tgtTy ← inferType target
  Core.transform e (post := fun sub => do
    if sub.hasLooseBVars || sub.hasExprMVar then
      return .continue
    let tyOk ← tryCatchRuntimeEx (do
      let ty ← inferType sub
      safeDefEq ty tgtTy) (fun _ => pure false)
    if tyOk then
      if ← checkStructuralIso sub target then
        return .done y
    return .continue)

/-- Build `¬(∀ x⃗, pre → lhs → rhs)` from `wit` proving `(pre ∧ lhs) ∧ ¬rhs`. -/
private def mkNegPreTwoImpProof (vars : Array Expr) (pre lhs rhs : Expr) (wArgs : Array Expr) (prfWit : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let impGoal ← mkForallFVars vars (← mkArrow pre (← mkArrow lhs rhs))
  let negGoal := mkApp (mkConst ``Not) impGoal
  let prfOpt ← tryCatchRuntimeEx
    (withLocalDeclD `_hImp impGoal fun hImp => do
      let hPreAndLhs ← mkAppM ``And.left #[prfWit]
      let hNotRhs ← mkAppM ``And.right #[prfWit]
      let hPre ← mkAppM ``And.left #[hPreAndLhs]
      let hLhs ← mkAppM ``And.right #[hPreAndLhs]
      let applied := mkApp (mkApp (mkAppN hImp wArgs) hPre) hLhs
      let abs := mkApp hNotRhs applied
      let lam ← mkLambdaFVars #[hImp] abs
      if ← verifyInKernel negGoal lam then
        return some lam
      return none)
    (fun _ => return none)
  return prfOpt.map fun p => (negGoal, p)

/--
Refute universal implication `∀ vars, lhs → rhs` via the unified concrete-level witness search.
-/
private def refuteUniversalOneImpWithSpec (vars : Array Expr) (lhs rhs : Expr)
    (point? : Option PointSink := none) :
    TermElabM (Option (String × Array BindingAssignment × Expr × Expr)) := do
  let enableP2 ← pass2EntryEnabled "LEANDIFF_PASS2_COMPONENT" true
  let witTarget := mkApp2 (mkConst ``And) lhs (mkApp (mkConst ``Not) rhs)
  withConcreteWitnessSearch vars witTarget 0 (fun _ varsEff witEff wc => do
    if !witEff.isAppOfArity ``And 2 || !(witEff.getArg! 1).isAppOfArity ``Not 1 then
      return none
    let lhsEff := witEff.getArg! 0
    let rhsEff := (witEff.getArg! 1).getArg! 0
    let some (g, p) ← mkNegUniversalProof varsEff lhsEff rhsEff true wc.args wc.proofTerm | return none
    if wc.fromPass2 && !(← verifyInKernel g p) then return none
    rememberPoint point? wc
    return some (wc.label, wc.assignments, g, p)) (enablePass2 := enableP2)

/--
Refute universal guarded implication `∀ vars, ctx → lhs → rhs` via the unified concrete-level witness search.
-/
private def refuteUniversalPreTwoImpWithSpec (vars : Array Expr) (ctx lhs rhs : Expr)
    (point? : Option PointSink := none) :
    TermElabM (Option (String × Array BindingAssignment × Expr × Expr)) := do
  let enableP2 ← pass2EntryEnabled "LEANDIFF_PASS2_COMPONENT" true
  let witTarget := mkApp2 (mkConst ``And) (mkApp2 (mkConst ``And) ctx lhs) (mkApp (mkConst ``Not) rhs)
  withConcreteWitnessSearch vars witTarget 0 (fun _ varsEff witEff wc => do
    if !witEff.isAppOfArity ``And 2 || !(witEff.getArg! 0).isAppOfArity ``And 2 ||
       !(witEff.getArg! 1).isAppOfArity ``Not 1 then
      return none
    let ctxEff := (witEff.getArg! 0).getArg! 0
    let lhsEff := (witEff.getArg! 0).getArg! 1
    let rhsEff := (witEff.getArg! 1).getArg! 0
    let some (g, p) ← mkNegPreTwoImpProof varsEff ctxEff lhsEff rhsEff wc.args wc.proofTerm | return none
    if wc.fromPass2 && !(← verifyInKernel g p) then return none
    rememberPoint point? wc
    return some (wc.label, wc.assignments, g, p)) (enablePass2 := enableP2)

structure SubjectAbstractionHit where
  rel            : ContractRelation
  instConcImp    : Expr
  cert           : KernelCert
  subjectStr     : String
  absWitLabel    : String
  absAssigns     : Array BindingAssignment
  origRefute?    : Option (String × Array BindingAssignment × Expr × Expr) := none

/--
EUF common-subject abstraction refinement:
Prevents truth collapse on valid mathematical theorems bounding a shared subject expression `t`
(e.g. `Real.exp x ≥ 1 + x + x^2/2` vs `Real.exp x ≥ 1 + x`, or `n + 1 ≥ 2` vs `n + 1 ≥ 1`) by
replacing `t` with a fresh free variable `y` and certifying strict refinement over `(x⃗, y)`.
Also tests whether substituting the witness's original `x⃗` coordinates back into the un-abstracted
conclusions produces a genuine original-component refutation proof.
-/
def trySubjectAbstractionSubsumption (vars : Array Expr) (sharedPre conc1 conc2 : Expr) :
    TermElabM (Option SubjectAbstractionHit) := do
  let r1 ← IO.mkRef (#[] : Array (Expr × Nat))
  let r2 ← IO.mkRef (#[] : Array (Expr × Nat))
  collectEufSubjects conc1 false r1
  collectEufSubjects conc2 false r2
  let cands1 := (← r1.get).qsort (fun a b => a.2 > b.2)
  let cands2 := ← r2.get

  let mut sharedSubjects : Array (Expr × Expr) := #[]
  for (t1, _) in cands1 do
    if sharedSubjects.size >= 3 then break
    let ty1 ← inferType t1
    for (t2, _) in cands2 do
      let ty2 ← inferType t2
      if ← safeDefEq ty1 ty2 then
        if ← checkStructuralIso t1 t2 then
          let dup ← sharedSubjects.anyM (fun (s, _) => checkStructuralIso s t1)
          if !dup then
            sharedSubjects := sharedSubjects.push (t1, t2)
            break

  let checkAbstractAndOrig (extVars : Array Expr) (lhsAbs rhsAbs lhsOrig rhsOrig : Expr) :
      TermElabM (Option (String × Array BindingAssignment × Expr × Expr × Option (String × Array BindingAssignment × Expr × Expr))) := do
    let witTarget := mkApp2 (mkConst ``And) (mkApp2 (mkConst ``And) sharedPre lhsAbs) (mkApp (mkConst ``Not) rhsAbs)
    withConcreteWitnessSearch extVars witTarget 0 fun usedSpec extVarsEff witEff wc => do
      if !witEff.isAppOfArity ``And 2 || !(witEff.getArg! 0).isAppOfArity ``And 2 ||
         !(witEff.getArg! 1).isAppOfArity ``Not 1 then
        return none
      let ctxEff := (witEff.getArg! 0).getArg! 0
      let lhsAbsEff := (witEff.getArg! 0).getArg! 1
      let rhsAbsEff := (witEff.getArg! 1).getArg! 0
      let some (gAbs, pAbs) ← mkNegPreTwoImpProof extVarsEff ctxEff lhsAbsEff rhsAbsEff wc.args wc.proofTerm | return none
      let origRef? : Option (String × Array BindingAssignment × Expr × Expr) ← do
        if extVarsEff.size != vars.size + 1 || wc.args.size != vars.size + 1 || wc.assignments.size < vars.size then
          pure none
        else
          let varsOrigEff := extVarsEff.extract 0 vars.size
          let origArgs := wc.args.extract 0 vars.size
          let origAssigns := wc.assignments.extract 0 vars.size
          let origLbl :=
            if origAssigns.isEmpty then "(closed proposition)"
            else String.intercalate ", " (origAssigns.toList.map fun a => s!"{a.varName} := {a.value}")
          let origImp ← mkForallFVars vars (← mkArrow sharedPre (← mkArrow lhsOrig rhsOrig))
          let origImpEff := if usedSpec then groundLevelParamsToZero origImp else origImp
          forallBoundedTelescope origImpEff (some vars.size) fun varsT bodyT => do
            if varsT.size != vars.size then return none
            match bodyT with
            | .forallE _ shT (.forallE _ lhsT rhsT _) _ =>
              if rhsT.hasLooseBVars then return none
              let origConj := mkApp2 (mkConst ``And) (mkApp2 (mkConst ``And) shT lhsT) (mkApp (mkConst ``Not) rhsT)
              let instOrig := origConj.replaceFVars varsT origArgs
              if instOrig.hasFVar || instOrig.hasLooseBVars then return none
              let some prfOrig ← tryProveGroundExpr instOrig 0 | return none
              let some (gOrig, pOrig) ← mkNegPreTwoImpProof varsT shT lhsT rhsT origArgs prfOrig | return none
              let _ := varsOrigEff
              return some (origLbl, origAssigns, gOrig, pOrig)
            | _ => return none
      return some (wc.label, wc.assignments, gAbs, pAbs, origRef?)

  for (t1, _) in sharedSubjects do
    let subjectStr := toString (← ppExpr t1)
    let tTy ← inferType t1
    let res? ← withLocalDeclD `y tTy fun y => do
      let phi1 ← replaceSubjectWithVar conc1 t1 y
      let phi2 ← replaceSubjectWithVar conc2 t1 y
      if !phi1.containsFVar y.fvarId! || !phi2.containsFVar y.fvarId! then
        return none
      let extVars := vars.push y
      let imp12? ← tryProveRelevantImp extVars #[sharedPre] phi1 phi2 .fast
      let imp21? ← tryProveRelevantImp extVars #[sharedPre] phi2 phi1 .fast
      match imp12?, imp21? with
      | some (prf12, _), none =>
        let g12 ← mkForallFVars extVars (← mkArrow sharedPre (← mkArrow phi1 phi2))
        if let some (wLbl, wAssigns, gNot21, prfNot21, origRef?) ← checkAbstractAndOrig extVars phi2 phi1 conc2 conc1 then
          let combGoal := mkApp2 (mkConst ``And) g12 gNot21
          let combPrf ← mkAndIntro prf12 prfNot21
          let instConcImp ← withLocalDeclD `_hs sharedPre fun hs =>
            withLocalDeclD `_hc1 conc1 fun hc1 => do
              let body := mkApp (mkApp (mkApp (mkAppN prf12 vars) t1) hs) hc1
              mkLambdaFVars (vars ++ #[hs, hc1]) body
          if let some cert ← mkKernelCert "euf_subject_subsumes" combGoal combPrf then
            return some {
              rel := .leftTighterSubjectBound, instConcImp := instConcImp, cert := cert,
              subjectStr := subjectStr, absWitLabel := wLbl, absAssigns := wAssigns, origRefute? := origRef?
            }
        return none
      | none, some (prf21, _) =>
        let g21 ← mkForallFVars extVars (← mkArrow sharedPre (← mkArrow phi2 phi1))
        if let some (wLbl, wAssigns, gNot12, prfNot12, origRef?) ← checkAbstractAndOrig extVars phi1 phi2 conc1 conc2 then
          let combGoal := mkApp2 (mkConst ``And) g21 gNot12
          let combPrf ← mkAndIntro prf21 prfNot12
          let instConcImp ← withLocalDeclD `_hs sharedPre fun hs =>
            withLocalDeclD `_hc2 conc2 fun hc2 => do
              let body := mkApp (mkApp (mkApp (mkAppN prf21 vars) t1) hs) hc2
              mkLambdaFVars (vars ++ #[hs, hc2]) body
          if let some cert ← mkKernelCert "euf_subject_subsumes" combGoal combPrf then
            return some {
              rel := .rightTighterSubjectBound, instConcImp := instConcImp, cert := cert,
              subjectStr := subjectStr, absWitLabel := wLbl, absAssigns := wAssigns, origRefute? := origRef?
            }
        return none
      | _, _ => return none
    if let some hit := res? then
      return some hit

  return none

/-- Prove `∀ vars, p → q` inside `sharedBinders` (always returning closed `Expr` proof term). -/
private def proveClosedImp (vars : Array Expr) (p q : Expr) (relevant : Bool)
    (ctxHyps : Array Expr := #[]) (profile : ProveProfile := .full) :
    TermElabM (Option (Expr × Expr)) := do
  if relevant then
    match ← tryProveRelevantImp vars ctxHyps p q profile with
    | none => return none
    | some (prf, _) =>
      let mut body ← mkArrow p q
      for h in ctxHyps.reverse do
        body ← mkArrow h body
      let goal ← mkForallFVars vars body
      if ← verifyInKernel goal prf then
        return some (goal, prf)
      return none
  else
    let mut body ← mkArrow p q
    for h in ctxHyps.reverse do
      body ← mkArrow h body
    let goal ← mkForallFVars vars body
    match ← tryProveGoalExpr goal profile with
    | none => return none
    | some (prf, _) =>
      if ← verifyInKernel goal prf then
        return some (goal, prf)
      return none

/-- Prove `∀ vars, p ↔ q` cleanly for structurally or semantically equivalent formulas. -/
private def proveClosedIff (vars : Array Expr) (p q : Expr) (profile : ProveProfile := .full) :
    TermElabM (Option (Expr × Expr)) := do
  let iffGoal ← mkForallFVars vars (mkApp2 (mkConst ``Iff) p q)
  if ← safeDefEq p q then
    let reflBody := mkApp (mkConst ``Iff.refl) p
    let prf ← mkLambdaFVars vars reflBody
    if ← verifyInKernel iffGoal prf then
      return some (iffGoal, prf)
  if profile == .full then
    let eqvTac ← `(tactic| intros; constructor <;> (intro h; first | exact h | exact h.symm | tauto | aesop (config := { enableSimp := false }) | ring | group | abel | linarith | safe_omega))
    if let some prf ← tryProveWithTacticExpr iffGoal eqvTac (25000 * 1000) then
      if ← verifyInKernel iffGoal prf then
        return some (iffGoal, prf)
  if let some (prf, _) ← tryProveGoalExpr iffGoal profile then
    if ← verifyInKernel iffGoal prf then
      return some (iffGoal, prf)
  return none

/-- Compare predicates `P(vars)` and `Q(vars)` with proof-carrying & separation-witness results. -/
private def comparePredicatesCert (vars : Array Expr) (p q : Expr) (relevantImp : Bool)
    (ctxHyps : Array Expr := #[]) (profile : ProveProfile := .full) (searchWitness : Bool := true) :
    TermElabM PredDiff := do
  let mut pGoalBody := p
  let mut qGoalBody := q
  for h in ctxHyps.reverse do
    pGoalBody ← mkArrow h pGoalBody
    qGoalBody ← mkArrow h qGoalBody
  let pForall ← mkForallFVars vars pGoalBody
  let qForall ← mkForallFVars vars qGoalBody
  let pTaut := (← tryProveGoalExpr pForall .fast).isSome
  let qTaut := (← tryProveGoalExpr qForall .fast).isSome

  let pqImp? ← proveClosedImp vars p q relevantImp ctxHyps profile
  let qpImp? ← proveClosedImp vars q p relevantImp ctxHyps profile

  if pqImp?.isSome && qpImp?.isSome then
    return { status := "equivalent", pTaut, qTaut, pqImp?, qpImp? }

  let buildSepWitness (lhs rhs : Expr) (point : PointSink) :
      TermElabM (Option (String × Array BindingAssignment × Expr × Expr)) := do
    if !searchWitness then return none
    if ctxHyps.isEmpty then
      refuteUniversalOneImpWithSpec vars lhs rhs (some point)
    else
      refuteUniversalPreTwoImpWithSpec vars (mkAndArray ctxHyps) lhs rhs (some point)

  let pq ← IO.mkRef none
  let qp ← IO.mkRef none
  let witPQ? ← if pqImp?.isSome then pure none else buildSepWitness p q pq
  let witQP? ← if qpImp?.isSome then pure none else buildSepWitness q p qp
  let status :=
    if pqImp?.isSome && witQP?.isSome then "left_stronger"
    else if qpImp?.isSome && witPQ?.isSome then "right_stronger"
    else if witPQ?.isSome && witQP?.isSome then "incomparable"
    else "unknown"
  return { status, pTaut, qTaut, pqImp?, qpImp?, witPQ?, witQP?,
           pointPQ? := ← pq.get, pointQP? := ← qp.get }

/-- Both the full engine and the isolated experiment call this comparison exactly
    once for an alignment. In the engine this replaces the three existing calls. -/
private def compareComponents (c : AlignedCandidate) (concIso : Bool) (prof : ProveProfile)
    (doWit : Bool) : TermElabM (PredDiff × PredDiff × PredDiff) := do
  let vars := c.sharedBinders
  let dom ← comparePredicatesCert vars c.pre1 c.pre2 false #[] prof doWit
  let raw ← comparePredicatesCert vars c.conc1 c.conc2 (!concIso) #[] prof doWit
  let shared ← comparePredicatesCert vars c.conc1 c.conc2 (!concIso) #[mkAndArray #[c.pre1,c.pre2]] prof doWit
  return (dom,raw,shared)

private def packComponents (dom raw shared : PredDiff) : MetaM CandidateEvidence := do
  return { facts := (← dom.closedFacts .premise) ++ (← raw.closedFacts .unconditional) ++
    (← shared.closedFacts .shared) }

def collectCandidateEvidence (c : AlignedCandidate) : TermElabM CandidateEvidence := do
  let iso ← checkStructuralIso c.conc1 c.conc2
  let (dom,raw,shared) ← compareComponents c iso .full true
  packComponents dom raw shared

/-- Assemble closed literal `S₁ → S₂` from `S₁ → c1Form`, domain `Pre₂ → Pre₁`, `conc1 → conc2`, and `S₂ ↔ c2Form`. -/
private def assembleAlignedImp12 (s1 s2 : Expr) (cand : AlignedCandidate)
    (pre2Imp1Prf conc1Imp2Prf : Expr) (isSharedConc : Bool) : MetaM (Option (Expr × Expr)) := do
  let s1Arrow? := cand.s1ToC1?.orElse fun _ => cand.s1IffC1?
  let (some s1Fwd, some h2Iff) := (s1Arrow?, cand.s2IffC2?) | return none
  tryCatchRuntimeEx
    (do
      let goal ← mkArrow s1 s2
      let prf ← withLocalDeclD `_hS1 s1 fun hS1 => do
        let vars := cand.sharedBinders
        let c1Prf ←
          if cand.s1ToC1?.isSome then
            pure (mkApp s1Fwd hS1)
          else
            mkAppM ``Iff.mp #[s1Fwd, hS1]
        let bodyFn ← withLocalDeclD `_hPre2 cand.pre2 fun hPre2 => do
          let hPre1 := mkApp (mkAppN pre2Imp1Prf vars) hPre2
          let hConc1 := mkApp (mkAppN c1Prf vars) hPre1
          let hConc2 ←
            if isSharedConc then
              let hSharedPre ← mkAppM ``And.intro #[hPre1, hPre2]
              pure (mkApp (mkApp (mkAppN conc1Imp2Prf vars) hSharedPre) hConc1)
            else
              pure (mkApp (mkAppN conc1Imp2Prf vars) hConc1)
          mkLambdaFVars (vars.push hPre2) hConc2
        let s2Prf ← mkAppM ``Iff.mpr #[h2Iff, bodyFn]
        mkLambdaFVars #[hS1] s2Prf
      if ← verifyInKernel goal prf then
        return some (goal, prf)
      return none)
    (fun _ => return none)

/-- Symmetric assembly of closed literal `S₂ → S₁`. -/
private def assembleAlignedImp21 (s1 s2 : Expr) (cand : AlignedCandidate)
    (pre1Imp2Prf conc2Imp1Prf : Expr) (isSharedConc : Bool) : MetaM (Option (Expr × Expr)) := do
  let s2Arrow? := cand.s2ToC2?.orElse fun _ => cand.s2IffC2?
  let (some s2Fwd, some h1Iff) := (s2Arrow?, cand.s1IffC1?) | return none
  tryCatchRuntimeEx
    (do
      let goal ← mkArrow s2 s1
      let prf ← withLocalDeclD `_hS2 s2 fun hS2 => do
        let vars := cand.sharedBinders
        let c2Prf ←
          if cand.s2ToC2?.isSome then
            pure (mkApp s2Fwd hS2)
          else
            mkAppM ``Iff.mp #[s2Fwd, hS2]
        let bodyFn ← withLocalDeclD `_hPre1 cand.pre1 fun hPre1 => do
          let hPre2 := mkApp (mkAppN pre1Imp2Prf vars) hPre1
          let hConc2 := mkApp (mkAppN c2Prf vars) hPre2
          let hConc1 ←
            if isSharedConc then
              let hSharedPre ← mkAppM ``And.intro #[hPre1, hPre2]
              pure (mkApp (mkApp (mkAppN conc2Imp1Prf vars) hSharedPre) hConc2)
            else
              pure (mkApp (mkAppN conc2Imp1Prf vars) hConc2)
          mkLambdaFVars (vars.push hPre1) hConc1
        let s1Prf ← mkAppM ``Iff.mpr #[h1Iff, bodyFn]
        mkLambdaFVars #[hS2] s1Prf
      if ← verifyInKernel goal prf then
        return some (goal, prf)
      return none)
    (fun _ => return none)

/-- Assemble closed literal `S₁ ↔ S₂` from aligned domain & conclusion equivalences. -/
private def assembleAlignedIff (s1 s2 : Expr) (cand : AlignedCandidate)
    (pre2Imp1Prf pre1Imp2Prf conc1Imp2Prf conc2Imp1Prf : Expr) (isSharedConc : Bool) :
    MetaM (Option (Expr × Expr)) := do
  let some (_, mp) ← assembleAlignedImp12 s1 s2 cand pre2Imp1Prf conc1Imp2Prf isSharedConc | return none
  let some (_, mpr) ← assembleAlignedImp21 s1 s2 cand pre1Imp2Prf conc2Imp1Prf isSharedConc | return none
  tryCatchRuntimeEx
    (do
      let goal := mkApp2 (mkConst ``Iff) s1 s2
      let prf ← mkAppM ``Iff.intro #[mp, mpr]
      if ← verifyInKernel goal prf then
        return some (goal, prf)
      return none)
    (fun _ => return none)

/-- Build `¬sTarget'` from `¬(∀ vars', (pre1' ∧ pre2') → concOther' → concTarget')` cleanly using domain projection. -/
private def liftSharedNegToStmt (sTarget : Expr) (hTargetIff : Expr) (cand : AlignedCandidate)
    (negSharedPrf : Expr) (targetIsRight : Bool) : MetaM (Option (Expr × Expr)) := do
  let tryDirect ← tryCatchRuntimeEx
    (do
      let vars := cand.sharedBinders
      let sharedPre := mkApp2 (mkConst ``And) cand.pre1 cand.pre2
      let concOther := if targetIsRight then cand.conc1 else cand.conc2
      let goal := mkApp (mkConst ``Not) sTarget
      let prf ← withLocalDeclD `_hT sTarget fun hT => do
        let hC ← mkAppM ``Iff.mp #[hTargetIff, hT]
        let weakened ← withLocalDeclD `_hSh sharedPre fun hSh =>
          withLocalDeclD `_hOth concOther fun _hOth => do
            let hPre ← if targetIsRight then mkAppM ``And.right #[hSh] else mkAppM ``And.left #[hSh]
            let cBody := mkApp (mkAppN hC vars) hPre
            mkLambdaFVars (vars ++ #[hSh, _hOth]) cBody
        mkLambdaFVars #[hT] (mkApp negSharedPrf weakened)
      if ← verifyInKernel goal prf then
        return some (goal, prf)
      return none)
    (fun _ => return none)
  if tryDirect.isSome then
    return tryDirect
  if (collectLevelParams {} sTarget).params.isEmpty then
    return none
  let sTarget0 := groundLevelParamsToZero sTarget
  if sTarget0 == sTarget then
    return none
  let hTargetIff0 := groundLevelParamsToZero hTargetIff
  let vars := cand.sharedBinders
  let sharedPre := mkApp2 (mkConst ``And) cand.pre1 cand.pre2
  let concOther := if targetIsRight then cand.conc1 else cand.conc2
  let concTarget := if targetIsRight then cand.conc2 else cand.conc1
  let univBody ← mkForallFVars vars (← mkArrow sharedPre (← mkArrow concOther concTarget))
  let univBody0 := groundLevelParamsToZero univBody
  tryCatchRuntimeEx
    (forallBoundedTelescope univBody0 (some vars.size) fun vars0 body0 => do
      if vars0.size != vars.size then
        return none
      match body0 with
      | .forallE _ sharedPre0 (.forallE _ concOther0 _ _) _ =>
        let goal0 := mkApp (mkConst ``Not) sTarget0
        let prf0 ← withLocalDeclD `_hT sTarget0 fun hT => do
          let hC ← mkAppM ``Iff.mp #[hTargetIff0, hT]
          let weakened ← withLocalDeclD `_hSh sharedPre0 fun hSh =>
            withLocalDeclD `_hOth concOther0 fun _hOth => do
              let hPre ← if targetIsRight then mkAppM ``And.right #[hSh] else mkAppM ``And.left #[hSh]
              let cBody := mkApp (mkAppN hC vars0) hPre
              mkLambdaFVars (vars0 ++ #[hSh, _hOth]) cBody
          mkLambdaFVars #[hT] (mkApp negSharedPrf weakened)
        if ← verifyInKernel goal0 prf0 then
          return some (goal0, prf0)
        return none
      | _ => return none)
    (fun _ => return none)

/--
Resolve the faithful Layer 1 `Verdict` + literal `(goal, prf)` over `(s1, s2)` from truth/refutation
evidence and aligned one-way implications, never inflating an unproven converse into strict subsumption.
-/
private def resolveLayer1Verdict (s1 s2 : Expr) (san1 san2 : SanityWithCert)
    (imp12? imp21? : Option (Expr × Expr))
    (neg1Extra? neg2Extra? : Option (Expr × Expr) := none) :
    MetaM (Verdict × String × Option Expr × Option Expr) := do
  let s1Prf? :=
    match san1.report.truthStatus, san1.truthProof? with
    | .provedTrue _, some (_, p) => some p
    | _, _ => none
  let s2Prf? :=
    match san2.report.truthStatus, san2.truthProof? with
    | .provedTrue _, some (_, p) => some p
    | _, _ => none
  let n1Pair? : Option (Expr × Expr) :=
    match san1.report.truthStatus, san1.truthProof? with
    | .refutedFalse _, some (g, p) => some (g, p)
    | _, _ => neg1Extra?
  let n2Pair? : Option (Expr × Expr) :=
    match san2.report.truthStatus, san2.truthProof? with
    | .refutedFalse _, some (g, p) => some (g, p)
    | _, _ => neg2Extra?

  if let (some p1, some (g2, n2)) := (s1Prf?, n2Pair?) then
    let g := mkApp2 (mkConst ``And) s1 g2
    let p ← mkAndIntro p1 n2
    if ← verifyInKernel g p then
      return (.leftTrueRightFalse, "truth_divergence", some g, some p)
  if let (some (g1, n1), some p2) := (n1Pair?, s2Prf?) then
    let g := mkApp2 (mkConst ``And) g1 s2
    let p ← mkAndIntro n1 p2
    if ← verifyInKernel g p then
      return (.rightTrueLeftFalse, "truth_divergence", some g, some p)
  if let (some (g1, n1), some (g2, n2)) := (n1Pair?, n2Pair?) then
    let g := mkApp2 (mkConst ``And) g1 g2
    let p ← mkAndIntro n1 n2
    if ← verifyInKernel g p then
      return (.bothFalsified, "both_refuted", some g, some p)
  if let some (g1, n1) := n1Pair? then
    if ← verifyInKernel g1 n1 then
      return (.leftFalsified, "left_falsified", some g1, some n1)
  if let some (g2, n2) := n2Pair? then
    if ← verifyInKernel g2 n2 then
      return (.rightFalsified, "right_falsified", some g2, some n2)
  if let some (g12, p12) := imp12? then
    return (.impliesLeftOnly, "one_way_aligned_imp", some g12, some p12)
  if let some (g21, p21) := imp21? then
    return (.impliesRightOnly, "one_way_aligned_imp", some g21, some p21)
  return (.unknown, "none", none, none)

private def proveDefEqImp (vars : Array Expr) (a b : Expr) : MetaM (Option (Expr × Expr)) := do
  if ← safeDefEq a b then
    let goal ← mkForallFVars vars (← mkArrow a b)
    let prf ← withLocalDeclD `_ha a fun ha => mkLambdaFVars (vars.push ha) ha
    if ← verifyInKernel goal prf then
      return some (goal, prf)
  return none

private def proveDefEqSharedConcImp (vars : Array Expr) (sharedPre a b : Expr) :
    MetaM (Option (Expr × Expr)) := do
  if ← safeDefEq a b then
    let goal ← mkForallFVars vars (← mkArrow sharedPre (← mkArrow a b))
    let prf ← withLocalDeclD `_hs sharedPre fun hs =>
      withLocalDeclD `_ha a fun ha => mkLambdaFVars (vars ++ #[hs, ha]) ha
    if ← verifyInKernel goal prf then
      return some (goal, prf)
  return none

private def proveRelevantImpWithPremiseSpec (prem conc : Expr) :
    TermElabM (Option (Expr × Expr × String)) := do
  if let some (prf, tac) ← tryProveRelevantImp #[] #[] prem conc .full then
    let goal ← mkArrow prem conc
    return some (goal, prf, tac)
  let psPrem := (collectLevelParams {} prem).params
  if !psPrem.isEmpty then
    let premZero := groundLevelParamsToZero prem
    if premZero != prem then
      if let some (prf, tac) ← tryProveRelevantImp #[] #[] premZero conc .full then
        let goal ← mkArrow premZero conc
        return some (goal, prf, tac)
  return none

/--
Two-Layer, Zero-TCB Contract Core (`v2.1.0`):
- Layer 1 (`verdict`, `verdictGoal?`, `verdictPrf?`): strict closed-proposition claim over `(s1Orig, s2Orig)`.
- Layer 2 (`contractRel`, `contractCert?`): non-collapsing aligned `(Binders, Pre, Conc)` relation.
-/
def cachedClosedRelevantImp (dir2to1 : Bool) (s1Orig s2Orig : Expr)
    (cache? : Option (IO.Ref (Option (Option (Expr × Expr × String)) × Option (Option (Expr × Expr × String))))) :
    TermElabM (Option (Expr × Expr × String)) := do
  match cache? with
  | none =>
    if dir2to1 then proveRelevantImpWithPremiseSpec s2Orig s1Orig
    else proveRelevantImpWithPremiseSpec s1Orig s2Orig
  | some ref =>
    let (c12?, c21?) ← ref.get
    if dir2to1 then
      match c21? with
      | some v => return v
      | none =>
        let v ← proveRelevantImpWithPremiseSpec s2Orig s1Orig
        ref.set (c12?, some v)
        return v
    else
      match c12? with
      | some v => return v
      | none =>
        let v ← proveRelevantImpWithPremiseSpec s1Orig s2Orig
        ref.set (some v, c21?)
        return v

private def findAxisARefuteCert? (vars : Array Expr) (cand : AlignedCandidate) : TermElabM (Option KernelCert) := do
  if let (some bPre, some narrowDom) := (cand.broadPre, cand.narrowDomInBroad?) then
    if let some (_, _, ngGoal, ngPrf) ← refuteUniversalOneImpWithSpec cand.broadBinders bPre narrowDom then
      if let some rc ← mkKernelCert "refuted_typeclass_domain" ngGoal ngPrf then
        return some rc
  let domDiff ← comparePredicatesCert vars cand.pre1 cand.pre2 false #[]
  for wit? in #[domDiff.witPQ?, domDiff.witQP?] do
    if let some (_, _, ng, np) := wit? then
      if let some rc ← mkKernelCert "refuted_alignment_domain" ng np then
        return some rc
  let sharedPre := mkAndArray #[cand.pre1, cand.pre2]
  let sharedConcDiff ← comparePredicatesCert vars cand.conc1 cand.conc2 false #[sharedPre]
  for wit? in #[sharedConcDiff.witPQ?, sharedConcDiff.witQP?] do
    if let some (_, _, ng, np) := wit? then
      if let some rc ← mkKernelCert "refuted_alignment_component" ng np then
        return some rc
  return none

private def evaluateAlignedContractCore (negatives : IO.Ref (Option (Expr × Expr) × Option (Expr × Expr)))
    (s1Orig s2Orig : Expr) (cand : AlignedCandidate)
    (san1 san2 : SanityWithCert)
    (closedImpCache? : Option (IO.Ref (Option (Option (Expr × Expr × String)) × Option (Option (Expr × Expr × String)))) := none)
    (needRefute : Bool := true) (fastOnly : Bool := false) (sink? : Option EvidenceSink := none) :
    TermElabM CandidateOutcome := do
  let prof : ProveProfile := if fastOnly then .fast else .full
  let doWit : Bool := needRefute && !fastOnly
  let preIso ← checkStructuralIso cand.pre1 cand.pre2
  let concIso ← checkStructuralIso cand.conc1 cand.conc2

  let s1Proved := match san1.report.truthStatus with | .provedTrue _ => true | _ => false
  let s2Proved := match san2.report.truthStatus with | .provedTrue _ => true | _ => false
  let s1Refuted := match san1.report.truthStatus with | .refutedFalse _ => true | _ => false
  let s2Refuted := match san2.report.truthStatus with | .refutedFalse _ => true | _ => false

  let mut baseWits : Array String := #[]
  if let .refutedFalse w := san1.report.truthStatus then baseWits := baseWits.push s!"¬S₁: {w}"
  if let .refutedFalse w := san2.report.truthStatus then baseWits := baseWits.push s!"¬S₂: {w}"

  let vars := cand.sharedBinders
  let sharedPre := mkAndArray #[cand.pre1, cand.pre2]

  -- =========================================================================
  -- Axis A: Asymmetric Mathlib Typeclass Hierarchy
  -- =========================================================================
  if cand.tcRel == .leftBroader then
    let pre2Imp1? ←
      if let some p ← proveDefEqImp vars cand.pre2 cand.pre1 then pure (some p)
      else proveClosedImp vars cand.pre2 cand.pre1 false #[] prof
    let conc1Imp2? ←
      if let some p ← proveDefEqSharedConcImp vars sharedPre cand.conc1 cand.conc2 then pure (some p)
      else if concIso then
        match ← proveClosedIff vars cand.conc1 cand.conc2 prof with
        | some (_, iffP) =>
          let g ← mkForallFVars vars (← mkArrow sharedPre (← mkArrow cand.conc1 cand.conc2))
          let p ← withLocalDeclD `_hs sharedPre fun hs =>
            withLocalDeclD `_hc1 cand.conc1 fun hc1 => do
              let body ← mkAppM ``Iff.mp #[mkAppN iffP vars, hc1]
              mkLambdaFVars (vars ++ #[hs, hc1]) body
          if ← verifyInKernel g p then pure (some (g, p)) else pure none
        | none => proveClosedImp vars cand.conc1 cand.conc2 true #[sharedPre] prof
      else
        proveClosedImp vars cand.conc1 cand.conc2 true #[sharedPre] prof
    let conc1Imp2Proved := concIso || conc1Imp2?.isSome
    let mut comp : ComponentDiff := {
      alignmentNote := cand.permDesc
      domainRelation := "left_broader_typeclass"
      domainWitness := none
      conclusionOnSharedDomain := if concIso then "equivalent" else if conc1Imp2?.isSome then "left_sharper_or_eq" else "incomparable"
      conclusionUnconditional := if concIso then "equivalent" else "unknown"
      conclusionWitness := none
      variableMap := cand.varPairs
      bAssumptionsImplyA := if pre2Imp1?.isSome then "PROVED" else "UNPROVED"
      aConclusionImpliesBOnShared := if conc1Imp2Proved then "PROVED" else "UNPROVED"
      bConclusionImpliesAOnShared := if concIso then "PROVED" else "UNPROVED"
      aConclusionImpliesBUnconditional := if concIso then "PROVED" else "UNPROVED"
      bConclusionImpliesAUnconditional := if concIso then "PROVED" else "UNPROVED"
    }
    if let (some (_, prePrf), some (_, concPrf)) := (pre2Imp1?, conc1Imp2?) then
      if !san1.report.isAntiValidOnDomain then
        if let some (impGoal, impPrf) ← assembleAlignedImp12 s1Orig s2Orig cand prePrf concPrf true then
          -- Test converse implication (`S₂ → S₁`); `[Finite G]` ↔ `[Fintype G]` collapses to EQUIVALENT here when provable.
          if let some (revGoal, revPrf, _) ← cachedClosedRelevantImp true s1Orig s2Orig closedImpCache? then
            if revGoal == (← mkArrow s2Orig s1Orig) then
              let iffGoal := mkApp2 (mkConst ``Iff) s1Orig s2Orig
              let iffPrf ← mkAppM ``Iff.intro #[impPrf, revPrf]
              if let some eqCert ← mkKernelCert "aligned_iff" iffGoal iffPrf then
                return {
                  verdict := .equivalent
                  method := "typeclass-bidirectional-equivalence"
                  explanation := s!"Statements are logically equivalent across typeclass presentation ({cand.permDesc})."
                  witnesses := #[]
                  compDiff := { comp with
                    domainRelation := "equivalent"
                    aAssumptionsImplyB := "PROVED"
                    bAssumptionsImplyA := "PROVED"
                    bConclusionImpliesAOnShared := "PROVED"
                  }
                  rank := 94
                  verdictCertKind := "aligned_iff"
                  verdictGoal? := some iffGoal
                  verdictPrf? := some iffPrf
                  contractRel := .alignedEquivalent
                  contractCert? := some eqCert
                }
          -- Only claim Layer 2 strict typeclass domain separation with an explicit full-assumption witness
          let mut witsOut := baseWits
          let mut tcContractRel := ContractRelation.none
          let mut tcContractCert? : Option KernelCert := none
          if doWit then
            if let (some bPre, some narrowDom) := (cand.broadPre, cand.narrowDomInBroad?) then
              if let some (wLbl, wAssigns, ngGoal, ngPrf) ← refuteUniversalOneImpWithSpec cand.broadBinders bPre narrowDom then
                let domSepG := mkApp2 (mkConst ``And) impGoal ngGoal
                let domSepP ← mkAndIntro impPrf ngPrf
                if let some cCert ← mkKernelCert "typeclass_domain_subsumes" domSepG domSepP then
                  tcContractRel := .leftBroaderDomain
                  tcContractCert? := some cCert
                  witsOut := #[s!"domain: {wLbl}"] ++ witsOut
                  let sepWitCert? ← mkKernelCert "domain_witness" ngGoal ngPrf
                  let sepWits := match sepWitCert? with
                    | some wc => #[{
                        target := "ASSUMPTIONS"
                        assignment := wAssigns
                        label := wLbl
                        holdsIn := "A"
                        failsIn := "B"
                        certificate := wc
                      }]
                    | none => #[]
                  comp := { comp with
                    domainWitness := some wLbl
                    aAssumptionsImplyB := "DISPROVED"
                    separationWitnesses := sepWits
                  }
          let (v, ck, vg?, vp?) ← resolveLayer1Verdict s1Orig s2Orig san1 san2 (some (impGoal, impPrf)) none
          if v != .unknown then
            let refCert? ←
              if !needRefute then pure none
              else if tcContractCert?.isSome then pure tcContractCert?
              else findAxisARefuteCert? vars cand
            return {
              verdict := v
              method := canonicalOutcomeMethod v (if v == .impliesLeftOnly then "typeclass-implication" else ck)
              explanation :=
                if tcContractRel == .leftBroaderDomain then
                  s!"S₁ → S₂ certified, with full-assumption witness separating narrow typeclass context."
                else
                  s!"One-way implication S₁ → S₂ certified across typeclass hierarchy; converse unresolved."
              witnesses := witsOut
              compDiff := comp
              rank := 86
              verdictCertKind := ck
              verdictGoal? := vg?
              verdictPrf? := vp?
              contractRel := tcContractRel
              contractCert? := tcContractCert?
              refuteCert? := refCert?
              directImp12? := some (impGoal, impPrf)
            }
    let refCertFail? ← if needRefute then findAxisARefuteCert? vars cand else pure none
    let (vFail, ckFail, vgFail?, vpFail?) ← resolveLayer1Verdict s1Orig s2Orig san1 san2 none none
    return {
      verdict := vFail
      method := canonicalOutcomeMethod vFail (if vFail == .unknown then "unresolved-typeclass" else ckFail)
      explanation :=
        if vFail == .unknown then "Typeclass hierarchy differs, and neither closed implication nor falsification was certified."
        else "Statement truth/refutation certified directly despite typeclass mismatch."
      witnesses := baseWits
      compDiff := comp
      rank := if vFail == .unknown then 20 else 78
      verdictCertKind := ckFail
      verdictGoal? := vgFail?
      verdictPrf? := vpFail?
      refuteCert? := refCertFail?
    }

  if cand.tcRel == .rightBroader then
    let pre1Imp2? ←
      if let some p ← proveDefEqImp vars cand.pre1 cand.pre2 then pure (some p)
      else proveClosedImp vars cand.pre1 cand.pre2 false #[] prof
    let conc2Imp1? ←
      if let some p ← proveDefEqSharedConcImp vars sharedPre cand.conc2 cand.conc1 then pure (some p)
      else if concIso then
        match ← proveClosedIff vars cand.conc2 cand.conc1 prof with
        | some (_, iffP) =>
          let g ← mkForallFVars vars (← mkArrow sharedPre (← mkArrow cand.conc2 cand.conc1))
          let p ← withLocalDeclD `_hs sharedPre fun hs =>
            withLocalDeclD `_hc2 cand.conc2 fun hc2 => do
              let body ← mkAppM ``Iff.mp #[mkAppN iffP vars, hc2]
              mkLambdaFVars (vars ++ #[hs, hc2]) body
          if ← verifyInKernel g p then pure (some (g, p)) else pure none
        | none => proveClosedImp vars cand.conc2 cand.conc1 true #[sharedPre] prof
      else
        proveClosedImp vars cand.conc2 cand.conc1 true #[sharedPre] prof
    let conc2Imp1Proved := concIso || conc2Imp1?.isSome
    let mut comp : ComponentDiff := {
      alignmentNote := cand.permDesc
      domainRelation := "right_broader_typeclass"
      domainWitness := none
      conclusionOnSharedDomain := if concIso then "equivalent" else if conc2Imp1?.isSome then "right_sharper_or_eq" else "incomparable"
      conclusionUnconditional := if concIso then "equivalent" else "unknown"
      conclusionWitness := none
      variableMap := cand.varPairs
      aAssumptionsImplyB := if pre1Imp2?.isSome then "PROVED" else "UNPROVED"
      aConclusionImpliesBOnShared := if concIso then "PROVED" else "UNPROVED"
      bConclusionImpliesAOnShared := if conc2Imp1Proved then "PROVED" else "UNPROVED"
      aConclusionImpliesBUnconditional := if concIso then "PROVED" else "UNPROVED"
      bConclusionImpliesAUnconditional := if concIso then "PROVED" else "UNPROVED"
    }
    if let (some (_, prePrf), some (_, concPrf)) := (pre1Imp2?, conc2Imp1?) then
      if !san2.report.isAntiValidOnDomain then
        if let some (impGoal, impPrf) ← assembleAlignedImp21 s1Orig s2Orig cand prePrf concPrf true then
          if let some (revGoal, revPrf, _) ← cachedClosedRelevantImp false s1Orig s2Orig closedImpCache? then
            if revGoal == (← mkArrow s1Orig s2Orig) then
              let iffGoal := mkApp2 (mkConst ``Iff) s1Orig s2Orig
              let iffPrf ← mkAppM ``Iff.intro #[revPrf, impPrf]
              if let some eqCert ← mkKernelCert "aligned_iff" iffGoal iffPrf then
                return {
                  verdict := .equivalent
                  method := "typeclass-bidirectional-equivalence"
                  explanation := s!"Statements are logically equivalent across typeclass presentation ({cand.permDesc})."
                  witnesses := #[]
                  compDiff := { comp with
                    domainRelation := "equivalent"
                    aAssumptionsImplyB := "PROVED"
                    bAssumptionsImplyA := "PROVED"
                    aConclusionImpliesBOnShared := "PROVED"
                  }
                  rank := 94
                  verdictCertKind := "aligned_iff"
                  verdictGoal? := some iffGoal
                  verdictPrf? := some iffPrf
                  contractRel := .alignedEquivalent
                  contractCert? := some eqCert
                }
          let mut witsOut := baseWits
          let mut tcContractRel := ContractRelation.none
          let mut tcContractCert? : Option KernelCert := none
          if doWit then
            if let (some bPre, some narrowDom) := (cand.broadPre, cand.narrowDomInBroad?) then
              if let some (wLbl, wAssigns, ngGoal, ngPrf) ← refuteUniversalOneImpWithSpec cand.broadBinders bPre narrowDom then
                let domSepG := mkApp2 (mkConst ``And) impGoal ngGoal
                let domSepP ← mkAndIntro impPrf ngPrf
                if let some cCert ← mkKernelCert "typeclass_domain_subsumes" domSepG domSepP then
                  tcContractRel := .rightBroaderDomain
                  tcContractCert? := some cCert
                  witsOut := #[s!"domain: {wLbl}"] ++ witsOut
                  let sepWitCert? ← mkKernelCert "domain_witness" ngGoal ngPrf
                  let sepWits := match sepWitCert? with
                    | some wc => #[{
                        target := "ASSUMPTIONS"
                        assignment := wAssigns
                        label := wLbl
                        holdsIn := "B"
                        failsIn := "A"
                        certificate := wc
                      }]
                    | none => #[]
                  comp := { comp with
                    domainWitness := some wLbl
                    bAssumptionsImplyA := "DISPROVED"
                    separationWitnesses := sepWits
                  }
          let (v, ck, vg?, vp?) ← resolveLayer1Verdict s1Orig s2Orig san1 san2 none (some (impGoal, impPrf))
          if v != .unknown then
            let refCert? ←
              if !needRefute then pure none
              else if tcContractCert?.isSome then pure tcContractCert?
              else findAxisARefuteCert? vars cand
            return {
              verdict := v
              method := canonicalOutcomeMethod v (if v == .impliesRightOnly then "typeclass-implication" else ck)
              explanation :=
                if tcContractRel == .rightBroaderDomain then
                  s!"S₂ → S₁ certified, with full-assumption witness separating narrow typeclass context."
                else
                  s!"One-way implication S₂ → S₁ certified across typeclass hierarchy; converse unresolved."
              witnesses := witsOut
              compDiff := comp
              rank := 86
              verdictCertKind := ck
              verdictGoal? := vg?
              verdictPrf? := vp?
              contractRel := tcContractRel
              contractCert? := tcContractCert?
              refuteCert? := refCert?
              directImp21? := some (impGoal, impPrf)
            }
    let refCertFail? ← if needRefute then findAxisARefuteCert? vars cand else pure none
    let (vFail, ckFail, vgFail?, vpFail?) ← resolveLayer1Verdict s1Orig s2Orig san1 san2 none none
    return {
      verdict := vFail
      method := canonicalOutcomeMethod vFail (if vFail == .unknown then "unresolved-typeclass" else ckFail)
      explanation :=
        if vFail == .unknown then "Typeclass hierarchy differs, and neither closed implication nor falsification was certified."
        else "Statement truth/refutation certified directly despite typeclass mismatch."
      witnesses := baseWits
      compDiff := comp
      rank := if vFail == .unknown then 20 else 78
      verdictCertKind := ckFail
      verdictGoal? := vgFail?
      verdictPrf? := vpFail?
      refuteCert? := refCertFail?
    }

  -- =========================================================================
  -- Axis B: Equivalent Typeclass Context — Non-Collapsing Domain & Conclusion Diff
  -- =========================================================================
  if preIso && concIso then
    if let (some (_, preIffPrf), some (_, concIffPrf)) :=
        (← proveClosedIff vars cand.pre1 cand.pre2 prof, ← proveClosedIff vars cand.conc1 cand.conc2 prof) then
      if let (some h1Iff, some h2Iff) := (cand.s1IffC1?, cand.s2IffC2?) then
        let cIff? ← tryCatchRuntimeEx (do
          let mp ← withLocalDeclD `_hc1 cand.c1Form fun hc1 =>
            withLocalDeclD `_hp2 cand.pre2 fun hp2 => do
              let hp1 ← mkAppM ``Iff.mpr #[mkAppN preIffPrf vars, hp2]
              let hc1b := mkApp (mkAppN hc1 vars) hp1
              let hc2b ← mkAppM ``Iff.mp #[mkAppN concIffPrf vars, hc1b]
              mkLambdaFVars (#[hc1] ++ vars ++ #[hp2]) hc2b
          let mpr ← withLocalDeclD `_hc2 cand.c2Form fun hc2 =>
            withLocalDeclD `_hp1 cand.pre1 fun hp1 => do
              let hp2 ← mkAppM ``Iff.mp #[mkAppN preIffPrf vars, hp1]
              let hc2b := mkApp (mkAppN hc2 vars) hp2
              let hc1b ← mkAppM ``Iff.mpr #[mkAppN concIffPrf vars, hc2b]
              mkLambdaFVars (#[hc2] ++ vars ++ #[hp1]) hc1b
          let cIff ← mkAppM ``Iff.intro #[mp, mpr]
          let total ← mkIffTrans h1Iff (← mkIffTrans cIff (← mkIffSymm h2Iff))
          let sIffGoal := mkApp2 (mkConst ``Iff) s1Orig s2Orig
          if ← verifyInKernel sIffGoal total then
            return some (sIffGoal, total)
          return none) (fun _ => return none)
        if let some (sIffGoal, total) := cIff? then
          if let some cert ← mkKernelCert "structural_iso_equiv" sIffGoal total then
            return {
              verdict := .equivalent
              method := "structural-isomorphism"
              explanation := s!"Statements are structurally isomorphic with verified kernel Iff under {cand.permDesc}."
              witnesses := #[]
              compDiff := {
                alignmentNote := cand.permDesc
                domainRelation := "equivalent"
                domainWitness := none
                conclusionOnSharedDomain := "equivalent"
                conclusionUnconditional := "equivalent"
                conclusionWitness := none
                variableMap := cand.varPairs
                aAssumptionsImplyB := "PROVED"
                bAssumptionsImplyA := "PROVED"
                aConclusionImpliesBOnShared := "PROVED"
                bConclusionImpliesAOnShared := "PROVED"
                aConclusionImpliesBUnconditional := "PROVED"
                bConclusionImpliesAUnconditional := "PROVED"
              }
              rank := 100
              verdictCertKind := "structural_iso_equiv"
              verdictGoal? := some sIffGoal
              verdictPrf? := some total
              contractRel := .alignedEquivalent
              contractCert? := some cert
            }

  let (domDiff,rawConcDiff,sharedConcDiff) ← compareComponents cand concIso prof doWit
  if let some sink := sink? then
    let evidence ← packComponents domDiff rawConcDiff sharedConcDiff
    sink.modify (·.push evidence)

  let domStr :=
    match domDiff.status with
    | "equivalent" => "equivalent"
    | "right_stronger" => "left_broader"
    | "left_stronger" => "right_broader"
    | "incomparable" => "incomparable"
    | _ => "unknown"

  let domWit := domDiff.witPQ?.map (·.1) |>.orElse fun _ => domDiff.witQP?.map (·.1)
  let sharedWit := sharedConcDiff.witPQ?.map (·.1) |>.orElse fun _ => sharedConcDiff.witQP?.map (·.1)
  let rawWit := rawConcDiff.witPQ?.map (·.1) |>.orElse fun _ => rawConcDiff.witQP?.map (·.1)
  let concWit := sharedWit.orElse fun _ => rawWit

  let dirAtoB (pd : PredDiff) : String :=
    if pd.pqImp?.isSome then "PROVED" else if pd.witPQ?.isSome then "DISPROVED" else "UNPROVED"
  let dirBtoA (pd : PredDiff) : String :=
    if pd.qpImp?.isSome then "PROVED" else if pd.witQP?.isSome then "DISPROVED" else "UNPROVED"

  let mut sepWits : Array SeparationWitness := #[]
  let pushWit (target holdsIn failsIn certKind : String)
      (wit? : Option (String × Array BindingAssignment × Expr × Expr))
      (acc : Array SeparationWitness) : MetaM (Array SeparationWitness) := do
    match wit? with
    | some (lbl, assigns, ng, np) =>
      if let some wc ← mkKernelCert certKind ng np then
        return acc.push {
          target := target
          assignment := assigns
          label := lbl
          holdsIn := holdsIn
          failsIn := failsIn
          certificate := wc
        }
      return acc
    | none => return acc

  sepWits ← pushWit "ASSUMPTIONS" "A" "B" "domain_witness" domDiff.witPQ? sepWits
  sepWits ← pushWit "ASSUMPTIONS" "B" "A" "domain_witness" domDiff.witQP? sepWits
  sepWits ← pushWit "CONCLUSIONS_ON_SHARED" "A" "B" "conclusion_witness" sharedConcDiff.witPQ? sepWits
  sepWits ← pushWit "CONCLUSIONS_ON_SHARED" "B" "A" "conclusion_witness" sharedConcDiff.witQP? sepWits
  sepWits ← pushWit "CONCLUSIONS_UNCONDITIONAL" "A" "B" "conclusion_witness" rawConcDiff.witPQ? sepWits
  sepWits ← pushWit "CONCLUSIONS_UNCONDITIONAL" "B" "A" "conclusion_witness" rawConcDiff.witQP? sepWits

  let comp : ComponentDiff := {
    alignmentNote := cand.permDesc
    domainRelation := domStr
    domainWitness := domWit
    conclusionOnSharedDomain := sharedConcDiff.status
    conclusionUnconditional := rawConcDiff.status
    conclusionWitness := concWit
    variableMap := cand.varPairs
    aAssumptionsImplyB := dirAtoB domDiff
    bAssumptionsImplyA := dirBtoA domDiff
    aConclusionImpliesBOnShared := dirAtoB sharedConcDiff
    bConclusionImpliesAOnShared := dirBtoA sharedConcDiff
    aConclusionImpliesBUnconditional := dirAtoB rawConcDiff
    bConclusionImpliesAUnconditional := dirBtoA rawConcDiff
    separationWitnesses := sepWits
  }

  let mut wits : Array String := #[]
  if let some w := domWit then wits := wits.push s!"domain: {w}"
  if let some w := concWit then wits := wits.push s!"conclusion: {w}"
  wits := wits ++ baseWits

  let neg2FromShared? : Option (Expr × Expr) ← do
    if let (some h2, some (_, _, _, np12)) := (cand.s2IffC2?, sharedConcDiff.witPQ?) then
      liftSharedNegToStmt s2Orig h2 cand np12 true
    else pure none
  let neg1FromShared? : Option (Expr × Expr) ← do
    if let (some h1, some (_, _, _, np21)) := (cand.s1IffC1?, sharedConcDiff.witQP?) then
      liftSharedNegToStmt s1Orig h1 cand np21 false
    else pure none

  negatives.set (neg1FromShared?, neg2FromShared?)
  let checkDisjointCert : TermElabM (Option (Expr × Expr)) := do
    if !doWit || san1.report.isVacuous || san2.report.isVacuous || (s1Proved && s2Proved) then
      return none
    let sharedUnsatGoal ← mkForallFVars vars (mkApp (mkConst ``Not) sharedPre)
    if (← tryProveGoalExpr sharedUnsatGoal .fast).isSome then
      return none
    let disjGoal ← mkForallFVars vars (← mkArrow sharedPre (mkApp (mkConst ``Not) (mkApp2 (mkConst ``And) cand.conc1 cand.conc2)))
    if let some (prf, _) ← tryProveGoalExpr disjGoal .full then
      if ← verifyInKernel disjGoal prf then
        return some (disjGoal, prf)
    return none

  let buildContractOutcome (method expl : String) (rank : Nat) (cRel : ContractRelation)
      (cKind : String) (cGoal cPrf : Expr)
      (imp12? imp21? : Option (Expr × Expr))
      (witOverride? : Option (Array String) := none)
      (compOverride? : Option ComponentDiff := none) : TermElabM CandidateOutcome := do
    let disjOpt ← checkDisjointCert
    let (finalRel, finalKind, finalCG, finalCP, finalDisj) ←
      match disjOpt with
      | some (dg, dp) =>
        pure (ContractRelation.disjointConclusions, "disjoint_shared", mkApp2 (mkConst ``And) cGoal dg, ← mkAndIntro cPrf dp, true)
      | none =>
        pure (cRel, cKind, cGoal, cPrf, false)
    let cCert? ← mkKernelCert finalKind finalCG finalCP
    -- Disjoint conclusions alone do not certify alignment refutation (e.g. sharedPre may be unsatisfiable
    -- or both conclusions identically false); preserve `refuteCert?` only when the base relation carried a witness.
    let witRefuteCert? := (comp.separationWitnesses.find? fun w =>
      w.target == "ASSUMPTIONS" || w.target == "CONCLUSIONS_ON_SHARED").map (·.certificate)
    let (v, ck, vg?, vp?) ← resolveLayer1Verdict s1Orig s2Orig san1 san2 imp12? imp21? neg1FromShared? neg2FromShared?
    return {
      verdict := v
      method := canonicalOutcomeMethod v method
      explanation := if finalDisj then expl ++ " (Conclusions are mutually disjoint on shared valid inputs.)" else expl
      witnesses := witOverride?.getD wits
      compDiff := compOverride?.map (fun cd => { cd with disjointOnSharedDomain := finalDisj })
                    |>.getD { comp with disjointOnSharedDomain := finalDisj }
      rank := rank
      verdictCertKind := ck
      verdictGoal? := vg?
      verdictPrf? := vp?
      contractRel := if cCert?.isSome then finalRel else .none
      contractCert? := cCert?
      refuteCert? := witRefuteCert?
      directImp12? := imp12?
      directImp21? := imp21?
    }

  -- Case 1: Equivalent Domains (`Pre₁ ↔ Pre₂`)
  if domStr == "equivalent" then
    if let (some (d12G, d12P), some (d21G, d21P)) := (domDiff.pqImp?, domDiff.qpImp?) then
      let domPairG := mkApp2 (mkConst ``And) d12G d21G
      let domPairP ← mkAndIntro d12P d21P

      -- 1a. Mutually relevant-equivalent conclusions -> literal `s1Orig ↔ s2Orig`
      let eqConcOpt? :=
        if rawConcDiff.status == "equivalent" then
          match rawConcDiff.pqImp?, rawConcDiff.qpImp? with
          | some p12, some p21 => some (p12, p21, false)
          | _, _ => none
        else if sharedConcDiff.status == "equivalent" then
          match sharedConcDiff.pqImp?, sharedConcDiff.qpImp? with
          | some p12, some p21 => some (p12, p21, true)
          | _, _ => none
        else none

      if let some ((c12G, c12P), (c21G, c21P), isSharedConc) := eqConcOpt? then
        if rawConcDiff.pTaut && rawConcDiff.qTaut && !concIso then
          return {
            verdict := .unknown
            method := "both-provably-true-unaligned"
            explanation := "Both conclusions hold unconditionally as distinct tautologies (mapped to UNKNOWN without claiming unrelatedness)."
            witnesses := wits
            compDiff := comp
            rank := 30
            verdictCertKind := "none"
            contractRel := .none
            contractCert? := none
          }
        else if let some (sIffG, sIffP) ← assembleAlignedIff s1Orig s2Orig cand d21P d12P c12P c21P isSharedConc then
          let coreG := mkApp2 (mkConst ``And) domPairG (mkApp2 (mkConst ``And) c12G c21G)
          let coreP ← mkAndIntro domPairP (← mkAndIntro c12P c21P)
          let cCert? ← mkKernelCert "contract_equiv" coreG coreP
          return {
            verdict := .equivalent
            method := if !isSharedConc then "component-equivalence" else "contextual-equivalence"
            explanation := s!"Preconditions and conclusions are relevantly mutually equivalent ({cand.permDesc})."
            witnesses := #[]
            compDiff := comp
            rank := 95
            verdictCertKind := "contract_equiv"
            verdictGoal? := some sIffG
            verdictPrf? := some sIffP
            contractRel := if cCert?.isSome then .alignedEquivalent else .none
            contractCert? := cCert?
          }

      -- 1b. Asymmetric sharper conclusion (`conclusion_subsumes` in Layer 2, faithful truth/imp in Layer 1)
      -- Soundness guard: unconditional `rawConcDiff` separation witnesses are only valid when both statements
      -- carry no propositional preconditions; otherwise `sharedConcDiff` (conditioned on `sharedPre`) is required.
      let noPropositionalPre := cand.pre1.isConstOf ``True && cand.pre2.isConstOf ``True
      let leftSharp? :=
        if noPropositionalPre && rawConcDiff.status == "left_stronger" then
          match rawConcDiff.pqImp?, rawConcDiff.witQP? with
          | some p12, some (_, _, ng21, np21) => some (p12, ng21, np21, false)
          | _, _ => none
        else if sharedConcDiff.status == "left_stronger" then
          match sharedConcDiff.pqImp?, sharedConcDiff.witQP? with
          | some p12, some (_, _, ng21, np21) => some (p12, ng21, np21, true)
          | _, _ => none
        else none

      if let some ((c12G, c12P), ng21, np21, isSharedConc) := leftSharp? then
        if !san1.report.isAntiValidOnDomain && !(s1Refuted && s2Proved) then
          let gSub := mkApp2 (mkConst ``And) domPairG (mkApp2 (mkConst ``And) c12G ng21)
          let pSub ← mkAndIntro domPairP (← mkAndIntro c12P np21)
          let imp12? ← assembleAlignedImp12 s1Orig s2Orig cand d21P c12P isSharedConc
          return ← buildContractOutcome "conclusion-subsumption"
            "Equivalent domain, and S₁ asserts a strictly sharper conclusion than S₂."
            85 .leftSharperConclusion "conclusion_subsumes" gSub pSub imp12? none

      let rightSharp? :=
        if noPropositionalPre && rawConcDiff.status == "right_stronger" then
          match rawConcDiff.qpImp?, rawConcDiff.witPQ? with
          | some p21, some (_, _, ng12, np12) => some (p21, ng12, np12, false)
          | _, _ => none
        else if sharedConcDiff.status == "right_stronger" then
          match sharedConcDiff.qpImp?, sharedConcDiff.witPQ? with
          | some p21, some (_, _, ng12, np12) => some (p21, ng12, np12, true)
          | _, _ => none
        else none

      if let some ((c21G, c21P), ng12, np12, isSharedConc) := rightSharp? then
        if !san2.report.isAntiValidOnDomain && !(s2Refuted && s1Proved) then
          let gSub := mkApp2 (mkConst ``And) domPairG (mkApp2 (mkConst ``And) c21G ng12)
          let pSub ← mkAndIntro domPairP (← mkAndIntro c21P np12)
          let imp21? ← assembleAlignedImp21 s1Orig s2Orig cand d12P c21P isSharedConc
          return ← buildContractOutcome "conclusion-subsumption"
            "Equivalent domain, and S₂ asserts a strictly sharper conclusion than S₁."
            85 .rightSharperConclusion "conclusion_subsumes" gSub pSub none imp21?

      -- 1c. EUF common-subject abstraction (`euf_subject_subsumes` in Layer 2, closed imp in Layer 1)
      if !fastOnly && !(s1Refuted && !s2Refuted) && !(s2Refuted && !s1Refuted) then
        if let some hit ← trySubjectAbstractionSubsumption vars sharedPre cand.conc1 cand.conc2 then
          let eufRel := hit.rel
          let eufAbsWit : SeparationWitness := {
            target := "ABSTRACT_SUBJECT_BOUND"
            assignment := hit.absAssigns
            label := hit.absWitLabel
            holdsIn := if eufRel == .leftTighterSubjectBound then "B" else "A"
            failsIn := if eufRel == .leftTighterSubjectBound then "A" else "B"
            certificate := hit.cert
            abstractedTerm := some hit.subjectStr
          }
          let existingOrigWit? :=
            if eufRel == .leftTighterSubjectBound then sharedConcDiff.witQP? else sharedConcDiff.witPQ?
          let effOrigWit? := existingOrigWit?.orElse fun _ => hit.origRefute?
          let (witsEuf, compEuf, eufRefuteCert?) ← do
            match effOrigWit? with
            | some (oLbl, _oAssigns, oNegG, oNegP) =>
              let rCert? ← mkKernelCert "refuted_alignment_component" oNegG oNegP
              let mut sepEuf := comp.separationWitnesses
              if existingOrigWit?.isNone then
                sepEuf ← pushWit "CONCLUSIONS_ON_SHARED"
                  (if eufRel == .leftTighterSubjectBound then "B" else "A")
                  (if eufRel == .leftTighterSubjectBound then "A" else "B")
                  "conclusion_witness" hit.origRefute? sepEuf
              let wArr :=
                if concWit.isSome then wits
                else #[s!"conclusion: {oLbl}"] ++ wits
              let compUpd : ComponentDiff := {
                comp with
                conclusionWitness := comp.conclusionWitness.orElse fun _ => some oLbl
                bConclusionImpliesAOnShared :=
                  if eufRel == .leftTighterSubjectBound then "DISPROVED" else comp.bConclusionImpliesAOnShared
                aConclusionImpliesBOnShared :=
                  if eufRel == .rightTighterSubjectBound then "DISPROVED" else comp.aConclusionImpliesBOnShared
                separationWitnesses := sepEuf
                abstractSubjectWitness := some eufAbsWit
              }
              pure (wArr, compUpd, rCert?)
            | none =>
              let compUpd : ComponentDiff := {
                comp with
                abstractSubjectWitness := some eufAbsWit
              }
              pure (wits, compUpd, none)
          let (imp12?, imp21?) ← do
            if eufRel == .leftTighterSubjectBound then
              let i12? ← assembleAlignedImp12 s1Orig s2Orig cand d21P hit.instConcImp true
              let i12Fallback? ← match i12? with
                | some x => pure (some x)
                | none =>
                  if let some (g, p, _) ← cachedClosedRelevantImp false s1Orig s2Orig closedImpCache? then
                    pure (some (g, p))
                  else pure none
              pure (i12Fallback?, none)
            else
              let i21? ← assembleAlignedImp21 s1Orig s2Orig cand d12P hit.instConcImp true
              let i21Fallback? ← match i21? with
                | some x => pure (some x)
                | none =>
                  if let some (g, p, _) ← cachedClosedRelevantImp true s1Orig s2Orig closedImpCache? then
                    pure (some (g, p))
                  else pure none
              pure (none, i21Fallback?)
          let (v, ck, vg?, vp?) ← resolveLayer1Verdict s1Orig s2Orig san1 san2 imp12? imp21? neg1FromShared? neg2FromShared?
          return {
            verdict := v
            method := canonicalOutcomeMethod v "euf-subject-abstraction"
            explanation := "Equivalent domain, and under uninterpreted shared subject abstraction one conclusion strictly tightens the other."
            witnesses := witsEuf
            compDiff := compEuf
            rank := 84
            verdictCertKind := ck
            verdictGoal? := vg?
            verdictPrf? := vp?
            contractRel := eufRel
            contractCert? := some hit.cert
            refuteCert? := eufRefuteCert?
            directImp12? := imp12?
            directImp21? := imp21?
          }

      -- 1d. True divergence / separated components / disjoint conclusions
      if let (some (_, _, ng12, np12), some (_, _, ng21, np21)) := (sharedConcDiff.witPQ?, sharedConcDiff.witQP?) then
        return ← buildContractOutcome "incomparable-conclusions"
          "Equivalent preconditions, and both conclusions fail to imply the other at concrete witnesses."
          78 .separatedComponents "refuted_separation"
          (mkApp2 (mkConst ``And) ng12 ng21) (← mkAndIntro np12 np21) none none

      if let some (dG, dP) ← checkDisjointCert then
        return ← buildContractOutcome "disjoint-conclusions"
          "Equivalent preconditions, and conclusions are mutually disjoint on valid inputs."
          78 .disjointConclusions "disjoint_shared" dG dP none none

      -- Whole-statement truth values are collected by the engine. A component
      -- separation requires one of the directional witnesses above.

  -- Case 2: S₁ has Strictly Broader Domain (`Pre₂ → Pre₁` strictly, with `Pre₁ ∧ ¬Pre₂` witness)
  if domStr == "left_broader" then
    if let (some (d21G, d21P), some (_, _, ng12, np12)) := (domDiff.qpImp?, domDiff.witPQ?) then
      let concPreserved? : Option (Expr × Expr) ← do
        if let some p ← proveDefEqSharedConcImp vars sharedPre cand.conc1 cand.conc2 then pure (some p)
        else if concIso then
          match ← proveClosedIff vars cand.conc1 cand.conc2 with
          | some (_, iffP) =>
            let g ← mkForallFVars vars (← mkArrow sharedPre (← mkArrow cand.conc1 cand.conc2))
            let p ← withLocalDeclD `_hs sharedPre fun hs =>
              withLocalDeclD `_hc1 cand.conc1 fun hc1 => do
                let body ← mkAppM ``Iff.mp #[mkAppN iffP vars, hc1]
                mkLambdaFVars (vars ++ #[hs, hc1]) body
            if ← verifyInKernel g p then pure (some (g, p)) else pure none
          | none => pure none
        else
          match sharedConcDiff.pqImp? with
          | some p12 => pure (some p12)
          | none => pure none
      if let some (c12G, c12P) := concPreserved? then
        if !san1.report.isAntiValidOnDomain then
          let gDom := mkApp2 (mkConst ``And) d21G (mkApp2 (mkConst ``And) ng12 c12G)
          let pDom ← mkAndIntro d21P (← mkAndIntro np12 c12P)
          let imp12? ← assembleAlignedImp12 s1Orig s2Orig cand d21P c12P true
          return ← buildContractOutcome "domain-subsumption"
            "S₁ applies to a strictly broader precondition domain than S₂ while preserving the conclusion."
            85 .leftBroaderDomain "domain_subsumes" gDom pDom imp12? none
      if let some (_, _, nc21, npc21) := sharedConcDiff.witQP? then
        return ← buildContractOutcome "domain-conclusion-tradeoff"
          "S₁ has a broader domain than S₂, but fails to preserve S₂'s conclusion on shared inputs."
          70 .separatedComponents "refuted_separation"
          (mkApp2 (mkConst ``And) ng12 nc21) (← mkAndIntro np12 npc21) none none

  -- Case 3: S₂ has Strictly Broader Domain (`Pre₁ → Pre₂` strictly, with `Pre₂ ∧ ¬Pre₁` witness)
  if domStr == "right_broader" then
    if let (some (d12G, d12P), some (_, _, ng21, np21)) := (domDiff.pqImp?, domDiff.witQP?) then
      let concPreserved? : Option (Expr × Expr) ← do
        if let some p ← proveDefEqSharedConcImp vars sharedPre cand.conc2 cand.conc1 then pure (some p)
        else if concIso then
          match ← proveClosedIff vars cand.conc2 cand.conc1 with
          | some (_, iffP) =>
            let g ← mkForallFVars vars (← mkArrow sharedPre (← mkArrow cand.conc2 cand.conc1))
            let p ← withLocalDeclD `_hs sharedPre fun hs =>
              withLocalDeclD `_hc2 cand.conc2 fun hc2 => do
                let body ← mkAppM ``Iff.mp #[mkAppN iffP vars, hc2]
                mkLambdaFVars (vars ++ #[hs, hc2]) body
            if ← verifyInKernel g p then pure (some (g, p)) else pure none
          | none => pure none
        else
          match sharedConcDiff.qpImp? with
          | some p21 => pure (some p21)
          | none => pure none
      if let some (c21G, c21P) := concPreserved? then
        if !san2.report.isAntiValidOnDomain then
          let gDom := mkApp2 (mkConst ``And) d12G (mkApp2 (mkConst ``And) ng21 c21G)
          let pDom ← mkAndIntro d12P (← mkAndIntro np21 c21P)
          let imp21? ← assembleAlignedImp21 s1Orig s2Orig cand d12P c21P true
          return ← buildContractOutcome "domain-subsumption"
            "S₂ applies to a strictly broader precondition domain than S₁ while preserving the conclusion."
            85 .rightBroaderDomain "domain_subsumes" gDom pDom none imp21?
      if let some (_, _, nc12, npc12) := sharedConcDiff.witPQ? then
        return ← buildContractOutcome "domain-conclusion-tradeoff"
          "S₂ has a broader domain than S₁, but fails to preserve S₁'s conclusion on shared inputs."
          70 .separatedComponents "refuted_separation"
          (mkApp2 (mkConst ``And) ng21 nc12) (← mkAndIntro np21 npc12) none none

  -- Case 4: Contrapositive / Pointwise Equivalence -> literal `s1Orig ↔ s2Orig`
  let body1 ← mkArrow cand.pre1 cand.conc1
  let body2 ← mkArrow cand.pre2 cand.conc2
  let notConc1 := mkApp (mkConst ``Not) cand.conc1
  let notPre1 := mkApp (mkConst ``Not) cand.pre1
  let liftBodyIff (biP : Expr) : MetaM (Option (Expr × Expr)) := do
    let (some h1Iff, some h2Iff) := (cand.s1IffC1?, cand.s2IffC2?) | return none
    tryCatchRuntimeEx
      (do
        let mp ← withLocalDeclD `_hS1 s1Orig fun hS1 => do
          let hC1 ← mkAppM ``Iff.mp #[h1Iff, hS1]
          let fn ← withLocalDeclD `_dummy (mkConst ``True) fun _ => pure hC1
          let _ := fn
          let inner ←
            (do
              let mut args := vars
              let bodyTerm ← mkAppM ``Iff.mp #[mkAppN biP args, mkAppN hC1 args]
              mkLambdaFVars args bodyTerm)
          let s2Prf ← mkAppM ``Iff.mpr #[h2Iff, inner]
          mkLambdaFVars #[hS1] s2Prf
        let mpr ← withLocalDeclD `_hS2 s2Orig fun hS2 => do
          let hC2 ← mkAppM ``Iff.mp #[h2Iff, hS2]
          let inner ←
            (do
              let args := vars
              let bodyTerm ← mkAppM ``Iff.mpr #[mkAppN biP args, mkAppN hC2 args]
              mkLambdaFVars args bodyTerm)
          let s1Prf ← mkAppM ``Iff.mpr #[h1Iff, inner]
          mkLambdaFVars #[hS2] s1Prf
        let iffGoal := mkApp2 (mkConst ``Iff) s1Orig s2Orig
        let iffPrf ← mkAppM ``Iff.intro #[mp, mpr]
        if ← verifyInKernel iffGoal iffPrf then
          return some (iffGoal, iffPrf)
        return none)
      (fun _ => return none)

  let contraCheck? ←
    if !cand.pre1.isConstOf ``True && !cand.pre2.isConstOf ``True then
      match ← proveClosedIff vars cand.pre2 notConc1 prof, ← proveClosedIff vars cand.conc2 notPre1 prof with
      | some (eg1, ep1), some (eg2, ep2) =>
        match ← proveClosedIff vars body1 body2 prof with
        | some (biG, biP) =>
          if let some (sIffG, sIffP) ← liftBodyIff biP then
            let cG := mkApp2 (mkConst ``And) biG (mkApp2 (mkConst ``And) eg1 eg2)
            let cP ← mkAndIntro biP (← mkAndIntro ep1 ep2)
            pure (some (sIffG, sIffP, cG, cP))
          else pure none
        | none => pure none
      | _, _ => pure none
    else pure none
  if let some (sIffG, sIffP, cG, cP) := contraCheck? then
    let cCert? ← mkKernelCert "contrapositive_equiv" cG cP
    return {
      verdict := .equivalent
      method := "contrapositive-equivalence"
      explanation := s!"Statements are kernel-certified contrapositives ({cand.permDesc})."
      witnesses := #[]
      compDiff := comp
      rank := 93
      verdictCertKind := "contrapositive_equiv"
      verdictGoal? := some sIffG
      verdictPrf? := some sIffP
      contractRel := if cCert?.isSome then .alignedEquivalent else .none
      contractCert? := cCert?
    }

  if !s1Proved && !s2Proved then
    if let (some (_, pw12), some (_, pw21)) :=
        (← proveClosedImp vars body1 body2 true #[] prof, ← proveClosedImp vars body2 body1 true #[] prof) then
      let pwGoal := mkApp2 (mkConst ``And) (← mkForallFVars vars (← mkArrow body1 body2)) (← mkForallFVars vars (← mkArrow body2 body1))
      let pwPrf ← mkAndIntro pw12 pw21
      if let (some h1Iff, some h2Iff) := (cand.s1IffC1?, cand.s2IffC2?) then
        let sIff? ← tryCatchRuntimeEx (do
          let mp ← withLocalDeclD `_hS1 s1Orig fun hS1 => do
            let hC1 ← mkAppM ``Iff.mp #[h1Iff, hS1]
            let inner ← mkLambdaFVars vars (mkApp (mkAppN pw12 vars) (mkAppN hC1 vars))
            mkLambdaFVars #[hS1] (← mkAppM ``Iff.mpr #[h2Iff, inner])
          let mpr ← withLocalDeclD `_hS2 s2Orig fun hS2 => do
            let hC2 ← mkAppM ``Iff.mp #[h2Iff, hS2]
            let inner ← mkLambdaFVars vars (mkApp (mkAppN pw21 vars) (mkAppN hC2 vars))
            mkLambdaFVars #[hS2] (← mkAppM ``Iff.mpr #[h1Iff, inner])
          let iffGoal := mkApp2 (mkConst ``Iff) s1Orig s2Orig
          let iffPrf ← mkAppM ``Iff.intro #[mp, mpr]
          if ← verifyInKernel iffGoal iffPrf then
            return some (iffGoal, iffPrf)
          return none) (fun _ => return none)
        if let some (sIffG, sIffP) := sIff? then
          let cCert? ← mkKernelCert "pointwise_equiv" pwGoal pwPrf
          return {
            verdict := .equivalent
            method := "pointwise-logical-equivalence"
            explanation := s!"Point-wise relevantly logically equivalent ({cand.permDesc})."
            witnesses := #[]
            compDiff := comp
            rank := 90
            verdictCertKind := "pointwise_equiv"
            verdictGoal? := some sIffG
            verdictPrf? := some sIffP
            contractRel := if cCert?.isSome then .alignedEquivalent else .none
            contractCert? := cCert?
          }

  if domStr == "incomparable" then
    if let (some (_, _, ng12, np12), some (_, _, ng21, np21)) := (domDiff.witPQ?, domDiff.witQP?) then
      return ← buildContractOutcome "incomparable-domains"
        "Precondition domains diverge cleanly at concrete witnesses without one subsuming the other."
        72 .separatedComponents "refuted_separation"
        (mkApp2 (mkConst ``And) ng12 ng21) (← mkAndIntro np12 np21) none none

  let mut fallbackRefuteCert? : Option KernelCert := none
  if needRefute then
    for candWit? in #[domDiff.witPQ?, domDiff.witQP?, sharedConcDiff.witPQ?, sharedConcDiff.witQP?] do
      if fallbackRefuteCert?.isNone then
        if let some (_, _, ng, np) := candWit? then
          fallbackRefuteCert? ← mkKernelCert "refuted_alignment_component" ng np

  let (vFin, ckFin, vgFin?, vpFin?) ← resolveLayer1Verdict s1Orig s2Orig san1 san2 none none neg1FromShared? neg2FromShared?
  return {
    verdict := vFin
    method := canonicalOutcomeMethod vFin (if vFin == .unknown then "unresolved-components" else ckFin)
    explanation :=
      if vFin == .unknown then "Aligned binders, but solver could not certify equivalence, implication, or falsification."
      else "Truth/refutation certified directly on aligned statements."
    witnesses := wits
    compDiff := comp
    rank := if vFin == .unknown then 10 else 76
    verdictCertKind := ckFin
    verdictGoal? := vgFin?
    verdictPrf? := vpFin?
    refuteCert? := fallbackRefuteCert?
  }

/--
Two-Layer, Zero-TCB Contract Core (`v2.1.1`):
Evaluates `cand`, attaches explicit alignment provenance and `refuteCert?` whenever any component
or typeclass constraint of `cand` is kernel-refuted.
-/
def evaluateAlignedContract (s1Orig s2Orig : Expr) (cand : AlignedCandidate)
    (san1 san2 : SanityWithCert)
    (closedImpCache? : Option (IO.Ref (Option (Option (Expr × Expr × String)) × Option (Option (Expr × Expr × String)))) := none)
    (needRefute : Bool := true) (fastOnly : Bool := false) (sink? : Option EvidenceSink := none) :
    TermElabM CandidateOutcome := do
  let cacheForCand := if cand.levelAlignKind == .exactOrBijective then closedImpCache? else none
  let negatives ← IO.mkRef (none, none)
  let out ← evaluateAlignedContractCore negatives cand.s1Eff cand.s2Eff cand san1 san2 cacheForCand needRefute fastOnly sink?
  let outNorm ←
    match cand.levelAlignKind with
    | .exactOrBijective => pure out
    | .rightSpecialized =>
      if out.verdict == .equivalent then
        match out.verdictGoal?, out.verdictPrf? with
        | some iffG, some iffP =>
          let mprG ← mkArrow cand.s2Eff cand.s1Eff
          let mprP ← mkAppM ``Iff.mpr #[iffP]
          if ← verifyInKernel mprG mprP then
            let allowSpecEq := !collapsesNonPropSortToProp s2Orig cand.s2Eff
            pure {
              out with
              verdict := .impliesRightOnly
              method := "level-specialized-implication"
              explanation := s!"Statements are equivalent after specializing S₂'s universe levels to match S₁ ({cand.permDesc}); reporting certified one-way implication S₂ → S₁."
              rank := 88
              verdictCertKind := "one_way_level_specialized_imp"
              verdictGoal? := some mprG
              verdictPrf? := some mprP
              contractRel := .none
              contractCert? := none
              levelSpecializedEquiv := allowSpecEq
              levelSpecializedEquivGoal? := if allowSpecEq then some iffG else none
              levelSpecializedEquivPrf? := if allowSpecEq then some iffP else none
            }
          else
            pure {
              out with
              verdict := .unknown
              method := "level-specialization-unresolved"
              verdictCertKind := "none"
              verdictGoal? := none
              verdictPrf? := none
              contractRel := .none
              contractCert? := none
              rank := 20
            }
        | _, _ =>
          pure { out with verdict := .unknown, verdictCertKind := "none", verdictGoal? := none, verdictPrf? := none, contractRel := .none, contractCert? := none, rank := 20 }
      else if out.verdict == .impliesLeftOnly then
        -- Conclusion S₂[σ] was specialized, which is forbidden under ∀ u⃗, S(u⃗)
        pure { out with verdict := .unknown, method := "level-conclusion-specialized-demoted", verdictCertKind := "none", verdictGoal? := none, verdictPrf? := none, contractRel := .none, contractCert? := none, rank := 20 }
      else
        pure out
    | .leftSpecialized =>
      if out.verdict == .equivalent then
        match out.verdictGoal?, out.verdictPrf? with
        | some iffG, some iffP =>
          let mpG ← mkArrow cand.s1Eff cand.s2Eff
          let mpP ← mkAppM ``Iff.mp #[iffP]
          if ← verifyInKernel mpG mpP then
            let allowSpecEq := !collapsesNonPropSortToProp s1Orig cand.s1Eff
            pure {
              out with
              verdict := .impliesLeftOnly
              method := "level-specialized-implication"
              explanation := s!"Statements are equivalent after specializing S₁'s universe levels to match S₂ ({cand.permDesc}); reporting certified one-way implication S₁ → S₂."
              rank := 88
              verdictCertKind := "one_way_level_specialized_imp"
              verdictGoal? := some mpG
              verdictPrf? := some mpP
              contractRel := .none
              contractCert? := none
              levelSpecializedEquiv := allowSpecEq
              levelSpecializedEquivGoal? := if allowSpecEq then some iffG else none
              levelSpecializedEquivPrf? := if allowSpecEq then some iffP else none
            }
          else
            pure {
              out with
              verdict := .unknown
              method := "level-specialization-unresolved"
              verdictCertKind := "none"
              verdictGoal? := none
              verdictPrf? := none
              contractRel := .none
              contractCert? := none
              rank := 20
            }
        | _, _ =>
          pure { out with verdict := .unknown, verdictCertKind := "none", verdictGoal? := none, verdictPrf? := none, contractRel := .none, contractCert? := none, rank := 20 }
      else if out.verdict == .impliesRightOnly then
        -- Conclusion S₁[σ] was specialized, which is forbidden under ∀ u⃗, S(u⃗)
        pure { out with verdict := .unknown, method := "level-conclusion-specialized-demoted", verdictCertKind := "none", verdictGoal? := none, verdictPrf? := none, contractRel := .none, contractCert? := none, rank := 20 }
      else
        pure out
  return {
    outNorm with
    alignmentDesc := cand.permDesc
    isIdentityOrder := cand.isIdentityOrder
    isNameMatched := cand.isNameMatched
    leftRefutation? := (← negatives.get).1
    rightRefutation? := (← negatives.get).2
  }

end LeanStatDiff