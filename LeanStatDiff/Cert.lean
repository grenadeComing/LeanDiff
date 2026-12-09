import Lean
import LeanStatDiff.Types

namespace LeanStatDiff

open Lean Meta

private def groundAnyLevelMVars (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let collected := collectLevelMVars {} e
  for lmvar in collected.result do
    assignLevelMVar lmvar .zero
  instantiateMVars e

initialize verifiedCleanConstsRef : IO.Ref (Std.HashSet Name) ← IO.mkRef {}

/-- Standard CIC + Lean axioms permitted in certified differential proofs (no `sorryAx`, no custom/compiler axioms). -/
def isAllowedAxiom (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

/-- Check whether every constant transitively referenced by `e` uses only `{propext, Classical.choice, Quot.sound}` and no `sorryAx`. -/
def hasOnlyAllowedAxiomsExpr (e : Expr) : MetaM Bool := do
  if e.hasSorry then
    return false
  let env ← getEnv
  let cleanSet ← verifiedCleanConstsRef.get
  for c in e.getUsedConstants do
    if c == ``sorryAx then
      return false
    let isImported := (env.getModuleIdxFor? c).isSome
    if !(isImported && cleanSet.contains c) && env.contains c then
      let axs ← Lean.collectAxioms c
      if !axs.all isAllowedAxiom then
        return false
      if isImported then
        verifiedCleanConstsRef.modify (·.insert c)
  return true

/-- Check if `e` contains `sorry` or references any `sorryAx` / disallowed axiom in `env`. -/
def usesSorryBackedConst (env : Environment) (e : Expr) : Bool :=
  e.hasSorry || e.getUsedConstants.any fun c =>
    c == ``sorryAx ||
    match env.find? c with
    | some (.thmInfo tv) => tv.value.hasSorry
    | some (.defnInfo dv) => dv.value.hasSorry
    | some (.opaqueInfo ov) => ov.value.hasSorry
    | _ => false

/-- Verify an open or closed proof term synchronously via `Meta.check`, `isDefEq`, and the 3-axiom whitelist. -/
def verifySubgoalProof (goalProp prfExpr : Expr) : MetaM Bool :=
  withoutModifyingState do
    withOptions (Elab.async.set · false) do
      tryCatchRuntimeEx
        (withCurrHeartbeats do
          withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 25000 * 1000 }) do
            let prop ← instantiateMVars goalProp
            let prf ← instantiateMVars prfExpr
            if prop.hasExprMVar || prf.hasExprMVar ||
               prop.hasLooseBVars || prf.hasLooseBVars then
              return false
            if !(← hasOnlyAllowedAxiomsExpr prop) || !(← hasOnlyAllowedAxiomsExpr prf) then
              return false
            Meta.check prf
            let pTy ← inferType prf
            isDefEq pTy prop)
        (fun _ => return false)

/--
Verify a closed theorem `(goalProp, prfExpr)` synchronously inside Lean 4's C++ kernel via `Environment.addDeclCore`,
verify via `Lean.collectAxioms` that every transitive axiom lies in `{propext, Classical.choice, Quot.sound}`,
and return the sorted array of axioms actually used by the proof term.
-/
def verifyInKernelWithAxioms (goalProp prfExpr : Expr) : MetaM (Option (Array String)) :=
  withoutModifyingState do
    withOptions (Elab.async.set · false) do
      tryCatchRuntimeEx
        (withCurrHeartbeats do
          withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 30000 * 1000 }) do
            let env ← getEnv
            let prop ← instantiateMVars goalProp
            if prop.hasExprMVar || prop.hasLevelMVar ||
               usesSorryBackedConst env prop ||
               prop.hasFVar || prop.hasLooseBVars then
              return none
            let prf ← groundAnyLevelMVars prfExpr
            if prf.hasExprMVar || prf.hasLevelMVar ||
               usesSorryBackedConst env prf ||
               prf.hasFVar || prf.hasLooseBVars then
              return none
            if !(← hasOnlyAllowedAxiomsExpr prop) || !(← hasOnlyAllowedAxiomsExpr prf) then
              return none
            Meta.check prf
            let pTy ← inferType prf
            if !(← isDefEq pTy prop) then
              return none
            let s1 := collectLevelParams {} prop
            let s2 := collectLevelParams s1 prf
            let lparams := s2.params.toList
            let decl := Declaration.thmDecl {
              name := `_lean_stat_diff_cert_check
              levelParams := lparams
              type := prop
              value := prf
            }
            match (← getEnv).addDeclCore 0 8192 decl none (doCheck := true) with
            | .error _ => return none
            | .ok checkedEnv =>
              setEnv checkedEnv
              let axs ← Lean.collectAxioms `_lean_stat_diff_cert_check
              if axs.all isAllowedAxiom then
                let axNames := (axs.map (·.toString)).qsort (· < ·)
                return some axNames
              return none)
        (fun _ => return none)

/--
Verify a closed theorem `(goalProp, prfExpr)` synchronously inside Lean 4's C++ kernel via `Environment.addDeclCore`,
then verify via `Lean.collectAxioms` that every transitive axiom lies in `{propext, Classical.choice, Quot.sound}`.
-/
def verifyInKernel (goalProp prfExpr : Expr) : MetaM Bool := do
  return (← verifyInKernelWithAxioms goalProp prfExpr).isSome

/-- Build and synchronously C++-kernel-verify a `KernelCert` for closed theorem `(goalProp, prfExpr)`. -/
def mkKernelCert (certKind : String) (goalProp prfExpr : Expr) : MetaM (Option KernelCert) := do
  if let some usedAxioms ← verifyInKernelWithAxioms goalProp prfExpr then
    let prop ← instantiateMVars goalProp
    let lpNames := (collectLevelParams {} prop).params.map (·.toString)
    return some {
      certKind := certKind
      theoremType := toString (← ppExpr prop)
      proofSummary := "Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified"
      axioms := usedAxioms
      levelParams := lpNames
      theoremExpr := some prop
      proofExpr := some (← instantiateMVars prfExpr)
    }
  else
    return none

/--
Anti-collapse relevance check: beta-reduces `prf` and eliminates dead `let`/`have` bindings
and vacuous `Exists.casesOn`/`And.casesOn` eliminators before checking whether
`hypFVarId` is genuinely referenced by the kernel proof term.
-/
def checkProofUsesHyp (prf : Expr) (hypFVarId : FVarId) : MetaM Bool := do
  let prf ← instantiateMVars prf
  let beta ← Core.betaReduce prf
  let cleaned ← Core.transform beta (post := fun sub => do
    match sub with
    | .letE _ _ _ body _ =>
      if !body.hasLooseBVars then
        return .done body
      else
        return .continue
    | _ =>
      if sub.isAppOfArity ``Exists.casesOn 5 || sub.isAppOfArity ``And.casesOn 5 then
        match sub.getArg! 4 with
        | .lam _ _ (.lam _ _ body _) _ =>
          if !body.hasLooseBVar 0 && !body.hasLooseBVar 1 then
            return .done (body.lowerLooseBVars 2 2)
          else
            return .continue
        | _ => return .continue
      else
        return .continue)
  return cleaned.containsFVar hypFVarId

/-- Combine two proof terms into `And.intro p1 p2`. -/
def mkAndIntro (p1 p2 : Expr) : MetaM Expr :=
  mkAppM ``And.intro #[p1, p2]

/-- Combine a non-empty array of proof terms with right-nested `And.intro` (matching `mkAndArray`). -/
def mkAndArrayProof (prfs : Array Expr) : MetaM Expr := do
  if h : prfs.size = 0 then
    return mkConst ``True.intro
  else
    let init := prfs[prfs.size - 1]
    (List.range (prfs.size - 1)).reverse.foldlM
      (fun acc idx =>
        if hIdx : idx < prfs.size then
          mkAppM ``And.intro #[prfs[idx], acc]
        else
          pure acc)
      init

/-- Compose two biconditional proofs `h1 : A ↔ B` and `h2 : B ↔ C` into `A ↔ C`. -/
def mkIffTrans (h1 h2 : Expr) : MetaM Expr :=
  mkAppM ``Iff.trans #[h1, h2]

/-- Flip a biconditional proof `h : A ↔ B` into `B ↔ A`. -/
def mkIffSymm (h : Expr) : MetaM Expr :=
  mkAppM ``Iff.symm #[h]

/--
Construct a closed proof term for `¬(∀ x⃗, P x⃗ → Q x⃗)` given concrete `wArgs`
and a ground proof `prfWit : P wArgs ∧ ¬Q wArgs`.
-/
def mkNegImpFromAndNotProof (univImpGoal : Expr) (wArgs : Array Expr) (prfWit : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let negGoal := mkApp (mkConst ``Not) univImpGoal
  let prfOpt ← tryCatchRuntimeEx
    (withLocalDeclD `_hImp univImpGoal fun hImp => do
      let hP ← mkAppM ``And.left #[prfWit]
      let hNotQ ← mkAppM ``And.right #[prfWit]
      let applied := mkAppN hImp wArgs
      let absurdTerm := mkApp hNotQ (mkApp applied hP)
      let lam ← mkLambdaFVars #[hImp] absurdTerm
      if ← verifySubgoalProof negGoal lam then
        return some lam
      return none)
    (fun _ => return none)
  return prfOpt.map fun prf => (negGoal, prf)

/-- Lift `hIff : s1Canon ↔ s2Canon` to literal `(s1Raw ↔ s2Raw, prf)`. -/
def liftIffToRaw (s1Raw s2Raw h1Canon h2Canon hIff : Expr) : MetaM (Expr × Expr) := do
  let goal := mkApp2 (mkConst ``Iff) s1Raw s2Raw
  let mp ← withLocalDeclD `_hs1 s1Raw fun hs1 => do
    let hs1C ← mkAppM ``Iff.mp #[h1Canon, hs1]
    let hs2C ← mkAppM ``Iff.mp #[hIff, hs1C]
    let hs2R ← mkAppM ``Iff.mpr #[h2Canon, hs2C]
    mkLambdaFVars #[hs1] hs2R
  let mpr ← withLocalDeclD `_hs2 s2Raw fun hs2 => do
    let hs2C ← mkAppM ``Iff.mp #[h2Canon, hs2]
    let hs1C ← mkAppM ``Iff.mpr #[hIff, hs2C]
    let hs1R ← mkAppM ``Iff.mpr #[h1Canon, hs1C]
    mkLambdaFVars #[hs2] hs1R
  let prf ← mkAppM ``Iff.intro #[mp, mpr]
  return (goal, prf)

/-- Lift `hImp12 : s1Canon → s2Canon` to literal `(s1Raw → s2Raw, prf)`. -/
def liftImp12ToRaw (s1Raw s2Raw h1Canon h2Canon hImp12 : Expr) : MetaM (Expr × Expr) := do
  let goal ← mkArrow s1Raw s2Raw
  let prf ← withLocalDeclD `_hs1 s1Raw fun hs1 => do
    let hs1C ← mkAppM ``Iff.mp #[h1Canon, hs1]
    let hs2C := mkApp hImp12 hs1C
    let hs2R ← mkAppM ``Iff.mpr #[h2Canon, hs2C]
    mkLambdaFVars #[hs1] hs2R
  return (goal, prf)

/-- Lift `hImp21 : s2Canon → s1Canon` to literal `(s2Raw → s1Raw, prf)`. -/
def liftImp21ToRaw (s1Raw s2Raw h1Canon h2Canon hImp21 : Expr) : MetaM (Expr × Expr) := do
  let goal ← mkArrow s2Raw s1Raw
  let prf ← withLocalDeclD `_hs2 s2Raw fun hs2 => do
    let hs2C ← mkAppM ``Iff.mp #[h2Canon, hs2]
    let hs1C := mkApp hImp21 hs2C
    let hs1R ← mkAppM ``Iff.mpr #[h1Canon, hs1C]
    mkLambdaFVars #[hs2] hs1R
  return (goal, prf)

/-- Lift `hTrue : sCanon` via `hCanon : sRaw ↔ sCanon` to a proof of literal `sRaw`. -/
def liftTrueToRaw (_sRaw hCanon hTrue : Expr) : MetaM Expr :=
  mkAppM ``Iff.mpr #[hCanon, hTrue]

/-- Lift `hNeg : ¬sCanon` via `hCanon : sRaw ↔ sCanon` to a proof of literal `¬sRaw`. -/
def liftFalseToRaw (sRaw hCanon hNeg : Expr) : MetaM Expr := do
  withLocalDeclD `_hsRaw sRaw fun hs => do
    let hsC ← mkAppM ``Iff.mp #[hCanon, hs]
    let abs := mkApp hNeg hsC
    mkLambdaFVars #[hs] abs

/-- Verify `(cForm, negPre)` matches matching outer `forallE` binders ending in `Pre → Conc` vs `Not Pre` (`Pre ≠ True`). -/
partial def checkVacuousPair (cRem negRem : Expr) : Bool :=
  match cRem, negRem with
  | .forallE _ d1 b1 _, .forallE _ d2 b2 _ =>
    if d1 == d2 then checkVacuousPair b1 b2 else false
  | .forallE _ pre1 _ _, negApp =>
    if negApp.isAppOfArity ``Not 1 then
      let pre2 := negApp.getArg! 0
      pre1 == pre2 && pre1 != mkConst ``True
    else
      false
  | _, _ => false

/-- Check `thmGoal = (sRaw ↔ cForm) ∧ negPre` for a vacuous statement certificate. -/
def checkVacuousTemplate (sRaw thmGoal : Expr) : Bool :=
  if thmGoal.isAppOfArity ``And 2 then
    let lhs := thmGoal.getArg! 0
    let negPre := thmGoal.getArg! 1
    if lhs.isAppOfArity ``Iff 2 && lhs.getArg! 0 == sRaw then
      checkVacuousPair (lhs.getArg! 1) negPre
    else
      false
  else
    false

/-- Ground all named universe parameters in `e` to `Level.zero` (for premise/refutation specialization). -/
def groundLevelParamsToZero (e : Expr) : Expr :=
  let ps := (collectLevelParams {} e).params.toList
  if ps.isEmpty then e
  else e.instantiateLevelParams ps (ps.map fun _ => Level.zero)

private partial def matchLevelExpr (l1 l2 : Level) (acc : Std.HashMap Name Level) :
    Option (Std.HashMap Name Level) := do
  match l1, l2 with
  | .zero, .zero => some acc
  | .param p, _ =>
    match acc.get? p with
    | some prev => if prev == l2 then some acc else none
    | none => some (acc.insert p l2)
  | .succ a, .succ b => matchLevelExpr a b acc
  | .max a1 b1, .max a2 b2 =>
    matchLevelExpr a1 a2 acc >>= matchLevelExpr b1 b2
  | .max a1 b1, .zero =>
    matchLevelExpr a1 .zero acc >>= matchLevelExpr b1 .zero
  | .max a1 b1, _ =>
    (matchLevelExpr a1 l2 acc >>= matchLevelExpr b1 l2)
    <|> (matchLevelExpr a1 l2 acc >>= matchLevelExpr b1 .zero)
    <|> (matchLevelExpr a1 .zero acc >>= matchLevelExpr b1 l2)
  | .imax a1 b1, .imax a2 b2 =>
    matchLevelExpr a1 a2 acc >>= matchLevelExpr b1 b2
  | .imax _ b1, .zero =>
    matchLevelExpr b1 .zero acc
  | .imax a1 b1, _ =>
    matchLevelExpr a1 l2 acc >>= matchLevelExpr b1 l2
  | .mvar m1, .mvar m2 => if m1 == m2 then some acc else none
  | _, _ => none

private partial def matchExprLevels (e1 e2 : Expr) (acc : Std.HashMap Name Level) :
    Option (Std.HashMap Name Level) := do
  match e1, e2 with
  | .bvar i, .bvar j => if i == j then some acc else none
  | .fvar a, .fvar b => if a == b then some acc else none
  | .mvar a, .mvar b => if a == b then some acc else none
  | .sort l1, .sort l2 => matchLevelExpr l1 l2 acc
  | .const n1 ls1, .const n2 ls2 =>
    if n1 != n2 || ls1.length != ls2.length then none
    else
      (ls1.zip ls2).foldlM (fun m (a, b) => matchLevelExpr a b m) acc
  | .app f1 a1, .app f2 a2 =>
    matchExprLevels f1 f2 acc >>= matchExprLevels a1 a2
  | .lam _ d1 b1 _, .lam _ d2 b2 _ =>
    matchExprLevels d1 d2 acc >>= matchExprLevels b1 b2
  | .forallE _ d1 b1 _, .forallE _ d2 b2 _ =>
    matchExprLevels d1 d2 acc >>= matchExprLevels b1 b2
  | .letE _ t1 v1 b1 _, .letE _ t2 v2 b2 _ =>
    matchExprLevels t1 t2 acc >>= matchExprLevels v1 v2 >>= matchExprLevels b1 b2
  | .lit l1, .lit l2 => if l1 == l2 then some acc else none
  | .mdata _ b1, .mdata _ b2 => matchExprLevels b1 b2 acc
  | .proj n1 i1 s1, .proj n2 i2 s2 =>
    if n1 == n2 && i1 == i2 then matchExprLevels s1 s2 acc else none
  | _, _ => none

/--
Find a level-parameter substitution `s.instantiateLevelParams ps lvls == target`,
returning `some (ps, lvls)` if `target` is a genuine level specialization (including identity/renaming) of `general`.
-/
def matchLevelSpecialization (general target : Expr) : Option (List Name × List Level) :=
  let ps := (collectLevelParams {} general).params.toList
  if general == target then
    some (ps, ps.map Level.param)
  else if ps.isEmpty then
    none
  else
    match matchExprLevels general target {} with
    | some map =>
      let lvls := ps.map fun p => map.getD p .zero
      if !lvls.any (·.hasMVar) && general.instantiateLevelParams ps lvls == target then
        some (ps, lvls)
      else
        let zeros := ps.map fun _ => Level.zero
        if general.instantiateLevelParams ps zeros == target then some (ps, zeros) else none
    | none =>
      let zeros := ps.map fun _ => Level.zero
      if general.instantiateLevelParams ps zeros == target then some (ps, zeros) else none

/-- Check whether `target` is obtained by specializing/renaming `general`'s universe parameters. -/
def isLevelSpecialization (general target : Expr) : Bool :=
  (matchLevelSpecialization general target).isSome

/-- Check whether `target` is obtained by a strictly bijective renaming of `general`'s universe parameters. -/
def isBijectiveLevelRenaming (general target : Expr) : Bool :=
  match matchLevelSpecialization general target with
  | none => false
  | some (ps, lvls) =>
    if ps.length != lvls.length then false
    else
      let targetNames? : Option (List Name) := lvls.mapM fun l =>
        match l with
        | .param q => some q
        | _ => none
      match targetNames? with
      | none => false
      | some qs =>
        let dedup := qs.foldl (fun acc q => if acc.contains q then acc else q :: acc) []
        dedup.length == ps.length

/-- Instantiate raw & canonical statements using a concrete/renamed level specialization inferred from `targetCanon` vs `sCanon`. -/
def instantiateRawAndCanon (sRaw sCanon hCanon targetCanon : Expr) : Option (Expr × Expr) :=
  match matchLevelSpecialization sCanon targetCanon with
  | some (ps, lvls) =>
    some (sRaw.instantiateLevelParams ps lvls, hCanon.instantiateLevelParams ps lvls)
  | none => none

/-- Lift `hIff : s1Canon' ↔ s2Canon'` (where each side may be a level specialization/renaming) to `(s1Raw' ↔ s2Raw', prf)`. -/
def liftIffGoalToRaw (s1Raw s2Raw s1Canon s2Canon h1Canon h2Canon iffGoal hIff : Expr) :
    MetaM (Option (Expr × Expr)) := do
  if !iffGoal.isAppOfArity ``Iff 2 then
    return none
  let some (s1R, h1C) := instantiateRawAndCanon s1Raw s1Canon h1Canon (iffGoal.getArg! 0) | return none
  let some (s2R, h2C) := instantiateRawAndCanon s2Raw s2Canon h2Canon (iffGoal.getArg! 1) | return none
  return some (← liftIffToRaw s1R s2R h1C h2C hIff)

/-- Lift `hImp12 : s1Canon' → s2Canon'` to `(s1Raw' → s2Raw', prf)`. -/
def liftImp12GoalToRaw (s1Raw s2Raw s1Canon s2Canon h1Canon h2Canon impGoal hImp12 : Expr) :
    MetaM (Option (Expr × Expr)) := do
  match impGoal with
  | .forallE _ d b .default =>
    if b.hasLooseBVars then return none
    let some (s1R, h1C) := instantiateRawAndCanon s1Raw s1Canon h1Canon d | return none
    let some (s2R, h2C) := instantiateRawAndCanon s2Raw s2Canon h2Canon b | return none
    return some (← liftImp12ToRaw s1R s2R h1C h2C hImp12)
  | _ => return none

/-- Lift `hImp21 : s2Canon' → s1Canon'` to `(s2Raw' → s1Raw', prf)`. -/
def liftImp21GoalToRaw (s1Raw s2Raw s1Canon s2Canon h1Canon h2Canon impGoal hImp21 : Expr) :
    MetaM (Option (Expr × Expr)) := do
  match impGoal with
  | .forallE _ d b .default =>
    if b.hasLooseBVars then return none
    let some (s2R, h2C) := instantiateRawAndCanon s2Raw s2Canon h2Canon d | return none
    let some (s1R, h1C) := instantiateRawAndCanon s1Raw s1Canon h1Canon b | return none
    return some (← liftImp21ToRaw s1R s2R h1C h2C hImp21)
  | _ => return none

/-- Lift `hNeg : ¬sCanon'` to `(¬sRaw', prf)`. -/
def liftFalseGoalToRaw (sRaw sCanon hCanon negGoal hNeg : Expr) :
    MetaM (Option (Expr × Expr)) := do
  if !negGoal.isAppOfArity ``Not 1 then
    return none
  let some (sR, hC) := instantiateRawAndCanon sRaw sCanon hCanon (negGoal.getArg! 0) | return none
  let rp ← liftFalseToRaw sR hC hNeg
  return some (mkApp (mkConst ``Not) sR, rp)

/-- Check whether `specialized` collapses any non-Prop `Sort l` (`l ≠ 0`) in `general` down to `Prop` (`Sort 0`). -/
partial def collapsesNonPropSortToProp (general specialized : Expr) : Bool :=
  match general, specialized with
  | .sort l1, .sort l2 => l1 != .zero && l2 == .zero
  | .app f1 a1, .app f2 a2 =>
    collapsesNonPropSortToProp f1 f2 || collapsesNonPropSortToProp a1 a2
  | .lam _ d1 b1 _, .lam _ d2 b2 _ =>
    collapsesNonPropSortToProp d1 d2 || collapsesNonPropSortToProp b1 b2
  | .forallE _ d1 b1 _, .forallE _ d2 b2 _ =>
    collapsesNonPropSortToProp d1 d2 || collapsesNonPropSortToProp b1 b2
  | .letE _ t1 v1 b1 _, .letE _ t2 v2 b2 _ =>
    collapsesNonPropSortToProp t1 t2 || collapsesNonPropSortToProp v1 v2 || collapsesNonPropSortToProp b1 b2
  | .mdata _ b1, .mdata _ b2 =>
    collapsesNonPropSortToProp b1 b2
  | .proj _ _ s1, .proj _ _ s2 =>
    collapsesNonPropSortToProp s1 s2
  | _, _ => false

/-- Verify `thmGoal = s1Raw[σ₁] ↔ s2Raw[σ₂]` for a level-specialized equivalence certificate. -/
def verifyLevelSpecializedEquivCert (s1Raw s2Raw thmGoal thmPrf : Expr) : MetaM (Option KernelCert) := do
  let s1G ← instantiateMVars s1Raw
  let s2G ← instantiateMVars s2Raw
  let g ← instantiateMVars thmGoal
  if g.isAppOfArity ``Iff 2 &&
     isLevelSpecialization s1G (g.getArg! 0) &&
     isLevelSpecialization s2G (g.getArg! 1) &&
     !collapsesNonPropSortToProp s1G (g.getArg! 0) &&
     !collapsesNonPropSortToProp s2G (g.getArg! 1) then
    mkKernelCert "level_specialized_equiv" g thmPrf
  else
    return none

/-- Verify that `thmGoal` matches the exact required closed theorem template for `Verdict`, then kernel-check `thmPrf`. -/
def verifyVerdictCert (s1Raw s2Raw : Expr) (v : Verdict) (certKind : String)
    (thmGoal thmPrf : Expr) : MetaM (Option KernelCert) := do
  let s1G ← instantiateMVars s1Raw
  let s2G ← instantiateMVars s2Raw
  let g ← instantiateMVars thmGoal
  let isNegOf (gen e : Expr) : Bool :=
    e.isAppOfArity ``Not 1 && isLevelSpecialization gen (e.getArg! 0)
  let matchesTemplate : Bool :=
    match v with
    | .equivalent =>
      g.isAppOfArity ``Iff 2 &&
        isBijectiveLevelRenaming s1G (g.getArg! 0) &&
        isBijectiveLevelRenaming s2G (g.getArg! 1)
    | .impliesLeftOnly =>
      match g with
      | .forallE _ d b .default =>
        !b.hasLooseBVars && isLevelSpecialization s1G d && isBijectiveLevelRenaming s2G b
      | _ => false
    | .impliesRightOnly =>
      match g with
      | .forallE _ d b .default =>
        !b.hasLooseBVars && isLevelSpecialization s2G d && isBijectiveLevelRenaming s1G b
      | _ => false
    | .leftTrueRightFalse =>
      g.isAppOfArity ``And 2 &&
        isBijectiveLevelRenaming s1G (g.getArg! 0) &&
        isNegOf s2G (g.getArg! 1)
    | .rightTrueLeftFalse =>
      g.isAppOfArity ``And 2 &&
        isNegOf s1G (g.getArg! 0) &&
        isBijectiveLevelRenaming s2G (g.getArg! 1)
    | .bothDirections =>
      let direction (x y e : Expr) := match e with
        | .forallE _ d b .default => !b.hasLooseBVars && isLevelSpecialization x d && isBijectiveLevelRenaming y b
        | _ => false
      g.isAppOfArity ``And 2 && direction s1G s2G (g.getArg! 0) && direction s2G s1G (g.getArg! 1)
    | .bothTrue =>
      g.isAppOfArity ``And 2 &&
        isBijectiveLevelRenaming s1G (g.getArg! 0) && isBijectiveLevelRenaming s2G (g.getArg! 1)
    | .bothFalsified =>
      g.isAppOfArity ``And 2 &&
        isNegOf s1G (g.getArg! 0) &&
        isNegOf s2G (g.getArg! 1)
    | .leftFalsified =>
      isNegOf s1G g
    | .rightFalsified =>
      isNegOf s2G g
    | .vacuousLeft =>
      checkVacuousTemplate s1G g
    | .vacuousRight =>
      checkVacuousTemplate s2G g
    | .vacuousBoth =>
      g.isAppOfArity ``And 2 &&
        checkVacuousTemplate s1G (g.getArg! 0) &&
        checkVacuousTemplate s2G (g.getArg! 1)
    | .unknown => false
  if !matchesTemplate then
    return none
  mkKernelCert certKind g thmPrf

end LeanStatDiff