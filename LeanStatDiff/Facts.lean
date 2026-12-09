import LeanStatDiff.Cert

namespace LeanStatDiff

open Lean Meta

/-- A checked theorem on the original pair, together with any concrete witness
which yielded its side refutation. A derived negation never inherits a witness. -/
structure WholeFinding where
  verdict : Verdict
  cert : KernelCert
  witnessLeft : Option SeparationWitness := none
  witnessRight : Option SeparationWitness := none
  deriving Inhabited

private def sideInfo (raw : Expr) (c : KernelCert) (truth : Bool) (source : TruthSource)
    (witness : Option String := none) (assignments : Array BindingAssignment := #[]) : SideTruthInfo :=
  let specialized := match c.theoremExpr with
    | some g => !truth && g.isAppOfArity ``Not 1 && !isBijectiveLevelRenaming raw (g.getArg! 0)
    | none => false
  { status := if truth then .provedTrue else .refutedFalse
    hasCert := true, certKind := some c.certKind, certTheorem := some c.theoremType
    source := some source, certificate := some c, witness, assignments, specialized }

private def fromSanity (raw : Expr) (s : SanityReport) : SideTruthInfo := Id.run do
  let some cert := s.truthCert | return { status := .unresolved }
  if s.isVacuous then
    return { (sideInfo raw (s.vacuousTruthCert.getD cert) true .vacuity) with
      status := .vacuousTrue, isVacuous := true, vacuityCertificate := some cert }
  match s.truthStatus with
  | .provedTrue tac => return { (sideInfo raw cert true .standalone) with tactic := some tac }
  | .refutedFalse w => return sideInfo raw cert false .standalone (some w) (s.counterexample.getD #[])
  | .contingentOrOpen => return { status := .unresolved }

private def absorbSide (raw : Expr) (previous : SideTruthInfo) (goal proof : Expr)
    (positive : Bool) (w : Option SeparationWitness) : MetaM SideTruthInfo := do
  if previous.hasCert then return previous
  let templateMatches := if positive then isBijectiveLevelRenaming raw goal
    else goal.isAppOfArity ``Not 1 && isLevelSpecialization raw (goal.getArg! 0)
  if !templateMatches then return previous
  let some cert ← mkKernelCert (if positive then "proved_true" else "proved_false") goal proof
    | return previous
  return sideInfo raw cert positive .wholeStatement (w.map (·.label)) ((w.map (·.assignment)).getD #[])

private def absorbFinding (a b : Expr) (s : StatementTruthLayer) (f : WholeFinding) :
    MetaM StatementTruthLayer := do
  let (some g, some p) := (f.cert.theoremExpr, f.cert.proofExpr) | return s
  match f.verdict with
  | .leftFalsified => return { s with left := ← absorbSide a s.left g p false f.witnessLeft }
  | .rightFalsified => return { s with right := ← absorbSide b s.right g p false f.witnessRight }
  | .bothTrue | .bothFalsified | .leftTrueRightFalse | .rightTrueLeftFalse =>
    if !g.isAppOfArity ``And 2 || (s.left.hasCert && s.right.hasCert) then return s
    let l ← absorbSide a s.left (g.getArg! 0) (← mkAppM ``And.left #[p])
      (f.verdict == .bothTrue || f.verdict == .leftTrueRightFalse) f.witnessLeft
    let r ← absorbSide b s.right (g.getArg! 1) (← mkAppM ``And.right #[p])
      (f.verdict == .bothTrue || f.verdict == .rightTrueLeftFalse) f.witnessRight
    return ⟨l, r⟩
  | _ => return s

/-- Erase just universe arguments when attributing a rejected inference. This diagnostic
does not participate in matching, proof construction, or kernel checking. -/
private def withoutUniverseLevels (e : Expr) : Expr :=
  e.replace fun
    | .sort _ => some (mkSort .zero)
    | .const name levels => some (.const name (levels.map fun _ => .zero))
    | _ => none

private abbrev FailedInferences := IO.Ref (Std.HashSet (Bool × Expr × Expr))

/-- Close one checked direction under modus ponens and modus tollens. Matching
universe substitutions are applied to the proof itself before kernel checking. -/
private def propagate (failed : FailedInferences) (forward : Bool) (src dst : Expr) (l r : SideTruthInfo) (imp : KernelCert) :
    MetaM (SideTruthInfo × SideTruthInfo) := do
  let (some (.forallE _ d b _), some p) := (imp.theoremExpr, imp.proofExpr) | return (l, r)
  let mismatch (x y known : Expr) : MetaM (SideTruthInfo × SideTruthInfo) := do
    if x != y && withoutUniverseLevels x == withoutUniverseLevels y then
      failed.modify (·.insert (forward, imp.theoremExpr.get!, known))
    return (l, r)
  if (l.status == .provedTrue || l.isVacuous) && !r.hasCert then
    let some c := l.certificate | return (l, r)
    let (some g, some pr) := (c.theoremExpr, c.proofExpr) | return (l, r)
    let some (ps, us) := matchLevelSpecialization g d | return ← mismatch g d g
    if !isBijectiveLevelRenaming dst b then return ← mismatch dst b g
    let some out ← mkKernelCert "true_from_implication" b (mkApp p (pr.instantiateLevelParams ps us))
      | return (l, r)
    return (l, sideInfo dst out true .derivedFromImplication)
  if !l.hasCert && r.status == .refutedFalse then
    let some c := r.certificate | return (l, r)
    let (some g, some pr) := (c.theoremExpr, c.proofExpr) | return (l, r)
    if !g.isAppOfArity ``Not 1 then return (l, r)
    let some (ps, us) := matchLevelSpecialization b (g.getArg! 0) | return ← mismatch b (g.getArg! 0) g
    let premise := d.instantiateLevelParams ps us
    if !isLevelSpecialization src premise then return ← mismatch src premise g
    let proof ← withLocalDeclD `h premise fun h =>
      mkLambdaFVars #[h] (mkApp pr (mkApp (p.instantiateLevelParams ps us) h))
    let some out ← mkKernelCert "false_from_implication" (mkApp (mkConst ``Not) premise) proof
      | return (l, r)
    return (sideInfo src out false .derivedFromImplication, r)
  return (l, r)

structure WholeSummary where
  truth : StatementTruthLayer
  verdict : Verdict
  certificate : Option KernelCert
  iffCert : Option KernelCert
  forward : Option KernelCert
  backward : Option KernelCert
  universeMismatchInferences : Nat

/-- Availability of checked templates. pairedTruth is the certificate for this specific
pair of side states. pairedDirections is a checked conjunction of the two directions. -/
structure VerdictEvidence where
  vacuousBoth : Bool
  vacuousLeft : Bool
  vacuousRight : Bool
  pairedTruth : Bool
  directIff : Bool
  leftNegative : Bool
  rightNegative : Bool
  forward : Bool
  backward : Bool
  pairedDirections : Bool
  deriving Inhabited

private def pairedVerdict (left right : SideTruthStatus) : Verdict :=
  match left, right with
  | .provedTrue, .refutedFalse => .leftTrueRightFalse
  | .refutedFalse, .provedTrue => .rightTrueLeftFalse
  | .refutedFalse, .refutedFalse => .bothFalsified
  | .provedTrue, .provedTrue => .bothTrue
  | _, _ => .unknown

/-- Pure top-level decision. The independently specified rows in docs/VERDICT_PRIORITY.tsv
are exercised on every combination of the two states and the certificate bits. -/
def selectWholeVerdict (left right : SideTruthStatus) (e : VerdictEvidence) : Verdict := Id.run do
  if e.vacuousBoth then return .vacuousBoth
  if e.vacuousLeft then return .vacuousLeft
  if e.vacuousRight then return .vacuousRight
  let pair := pairedVerdict left right
  if e.pairedTruth && pair != .unknown && pair != .bothTrue then return pair
  if e.directIff then return .equivalent
  if e.pairedTruth && pair == .bothTrue then return .bothTrue
  if left == .refutedFalse && e.leftNegative then return .leftFalsified
  if right == .refutedFalse && e.rightNegative then return .rightFalsified
  if e.forward && e.backward && e.pairedDirections then return .bothDirections
  if e.forward then return .impliesLeftOnly
  if e.backward then return .impliesRightOnly
  return .unknown

private def findingKey (f : WholeFinding) : String :=
  let wit := (f.witnessLeft.map (·.label)).getD "" ++ (f.witnessRight.map (·.label)).getD ""
  (if wit.isEmpty then "1" else "0") ++ f.verdict.toCode ++ "|" ++ f.cert.certKind ++
    "|" ++ f.cert.theoremType ++ "|" ++ wit

def summarizeWholeFacts (a b : Expr) (left right : SanityReport) (findings : Array WholeFinding) :
    MetaM WholeSummary := do
  let facts := findings.qsort (fun x y => findingKey x < findingKey y)
  let get (v : Verdict) := (facts.find? (fun f => f.verdict == v)).map (·.cert)
  let mut truth := StatementTruthLayer.mk (fromSanity a left) (fromSanity b right)
  for f in facts do truth ← absorbFinding a b truth f
  let failed ← IO.mkRef ({} : Std.HashSet (Bool × Expr × Expr))
  let mut iffMismatch := false
  let mut eqC := get .equivalent
  let mut ab := get .impliesLeftOnly
  let mut ba := get .impliesRightOnly
  if eqC.isNone then
    if let (some c, some d) := (ab, ba) then
      if let (some g, some h, some p, some q) := (c.theoremExpr, d.theoremExpr, c.proofExpr, d.proofExpr) then
        let forwardGoal ← mkArrow a b
        let backwardGoal ← mkArrow b a
        if g == forwardGoal && h == backwardGoal then
          eqC ← verifyVerdictCert a b .equivalent "direct_biconditional" (mkApp2 (mkConst ``Iff) a b)
            (← mkAppM ``Iff.intro #[p, q])
        else
          iffMismatch := withoutUniverseLevels g == withoutUniverseLevels forwardGoal &&
                         withoutUniverseLevels h == withoutUniverseLevels backwardGoal
  if let some c := eqC then
    if let (some g, some p) := (c.theoremExpr, c.proofExpr) then
      if ab.isNone then
        ab ← verifyVerdictCert a b .impliesLeftOnly "iff_mp" (← mkArrow (g.getArg! 0) (g.getArg! 1))
          (← mkAppM ``Iff.mp #[p])
      if ba.isNone then
        ba ← verifyVerdictCert a b .impliesRightOnly "iff_mpr" (← mkArrow (g.getArg! 1) (g.getArg! 0))
          (← mkAppM ``Iff.mpr #[p])
  -- Try every independently obtained direction, including different universe instances.
  for f in facts do
    if f.verdict == .impliesLeftOnly then
      let (l, r) ← propagate failed true a b truth.left truth.right f.cert
      truth := ⟨l, r⟩
    if f.verdict == .impliesRightOnly then
      let (r, l) ← propagate failed false b a truth.right truth.left f.cert
      truth := ⟨l, r⟩
  if let some c := ab then
    let (l, r) ← propagate failed true a b truth.left truth.right c
    truth := ⟨l, r⟩
  if let some c := ba then
    let (r, l) ← propagate failed false b a truth.right truth.left c
    truth := ⟨l, r⟩
  truth := ⟨{ truth.left with normalizationFallback := left.normalizationFallback },
            { truth.right with normalizationFallback := right.normalizationFallback }⟩
  let l := truth.left
  let r := truth.right
  let pair := pairedVerdict l.status r.status
  let makePairCert : MetaM (Option KernelCert) := do
    let (some lc, some rc) := (l.certificate, r.certificate) | return none
    if pair == .unknown || (pair == .bothTrue && eqC.isSome) then return none
    if let some c := get pair then return some c
    let (some g, some h, some p, some q) := (lc.theoremExpr, rc.theoremExpr, lc.proofExpr, rc.proofExpr)
      | return none
    let kind := match pair with
      | .bothTrue => "trivially_equivalent_both_true"
      | .bothFalsified => "both_refuted"
      | _ => "truth_divergence"
    verifyVerdictCert a b pair kind (mkApp2 (mkConst ``And) g h) (← mkAndIntro p q)
  let hasVacuity := (get .vacuousBoth).isSome || (get .vacuousLeft).isSome || (get .vacuousRight).isSome
  let pairCert ← if hasVacuity then pure none else makePairCert
  let leftNeg := get .leftFalsified <|> l.certificate
  let rightNeg := get .rightFalsified <|> r.certificate
  let availability : VerdictEvidence := {
    vacuousBoth := (get .vacuousBoth).isSome, vacuousLeft := (get .vacuousLeft).isSome
    vacuousRight := (get .vacuousRight).isSome, pairedTruth := pairCert.isSome, directIff := eqC.isSome
    leftNegative := l.status == .refutedFalse && leftNeg.isSome
    rightNegative := r.status == .refutedFalse && rightNeg.isSome
    forward := ab.isSome, backward := ba.isSome, pairedDirections := false }
  let makeBothDir : MetaM (Option KernelCert) := do
    let (some c, some d) := (ab, ba) | return none
    let (some g, some h, some p, some q) := (c.theoremExpr, d.theoremExpr, c.proofExpr, d.proofExpr)
      | return none
    verifyVerdictCert a b .bothDirections "two_checked_implications"
      (mkApp2 (mkConst ``And) g h) (← mkAndIntro p q)
  -- Keep certificate construction lazy as in the original cascade.
  let bothDir ← if selectWholeVerdict l.status r.status { availability with pairedDirections := true } == .bothDirections
    then makeBothDir else pure none
  let verdict := selectWholeVerdict l.status r.status { availability with pairedDirections := bothDir.isSome }
  let cert := match verdict with
    | .bothTrue | .bothFalsified | .leftTrueRightFalse | .rightTrueLeftFalse => pairCert
    | .equivalent => eqC
    | .leftFalsified => leftNeg
    | .rightFalsified => rightNeg
    | .bothDirections => bothDir
    | .impliesLeftOnly => ab
    | .impliesRightOnly => ba
    | .unknown => none
    | v => get v
  return ⟨truth, verdict, cert, eqC, ab, ba, (← failed.get).size + (if iffMismatch then 1 else 0)⟩

end LeanStatDiff
