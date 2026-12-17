import Lean
import LeanStatDiff.MathlibEnv
import LeanStatDiff.Prover

namespace LeanStatDiff

open Lean Meta Elab Term

structure SampleVal where
  expr : Expr
  label : String
  deriving Inhabited

structure WitnessCert where
  label        : String
  args         : Array Expr
  instProp     : Expr
  proofTerm    : Expr
  assignments  : Array BindingAssignment := #[]
  fromPass2    : Bool := false
  pass2Sources : Array String := #[]
  deriving Inhabited

/-- Typed witness from a successful search. Only closed, rechecked terms may cross
    an alignment boundary. Display strings never serve as evidence. -/
structure WitnessPoint where
  args : Array Expr
  proof : Expr
  deriving Inhabited

abbrev PointSink := IO.Ref (Option WitnessPoint)

def rememberPoint (out? : Option PointSink) (w : WitnessCert) : MetaM Unit := do
  let some out := out? | return
  let args ← w.args.mapM instantiateMVars
  let proof ← instantiateMVars w.proofTerm
  if (args.push proof).any fun e => e.hasMVar || e.hasLooseBVars || e.hasFVar then return
  out.set (some ⟨args,proof⟩)

/-- Each comparison owns its diagnostics, including when it shares an imported environment. -/
initialize pass2DiagExt : EnvExtension (Option (IO.Ref Pass2Diag)) ← registerEnvExtension (pure none)

def withPass2Diagnostics (ref : IO.Ref Pass2Diag) (act : TermElabM α) : TermElabM α := do
  let previous := pass2DiagExt.getState (← getEnv)
  modifyEnv fun env => pass2DiagExt.setState env (some ref)
  try act finally modifyEnv fun env => pass2DiagExt.setState env previous

private def modifyPass2Diag (f : Pass2Diag → Pass2Diag) : CoreM Unit := do
  if let some ref := pass2DiagExt.getState (← getEnv) then ref.modify f

def recordPass2CertLiftFailure : CoreM Unit :=
  modifyPass2Diag fun d => { d with certLiftFailed := d.certLiftFailed + 1 }

def recordPass2CertVerified (sources : Array String) : CoreM Unit :=
  modifyPass2Diag fun d => { d with certVerified := d.certVerified + 1, certVerifiedSources := d.certVerifiedSources ++ sources }

/-- Check optional internal env-var override for isolated A-only / B-only measurement. -/
def pass2EntryEnabled (envVar : String) (defaultEnabled : Bool) : IO Bool := do
  match ← IO.getEnv envVar with
  | some "0" | some "false" => return false
  | some "1" | some "true"  => return true
  | _ => return defaultEnabled

/-- Extract Pass-2 candidate source tags from a formatted Pass-2 witness label (`"... [pass2: x=src, ...]"`). -/
def extractPass2SourcesFromLabel (lbl : String) : Option (Array String) := do
  let parts := lbl.splitOn " [pass2: "
  if parts.length < 2 || !lbl.endsWith "]" then none
  else
    let tail := parts.getLast!
    let inner := if tail.endsWith "]" then (tail.dropEnd 1).toString else tail
    let mut srcs : Array String := #[]
    for item in inner.splitOn ", " do
      let kv := item.splitOn "="
      if kv.length >= 2 then
        let v := String.intercalate "=" kv.tail!
        if !v.isEmpty then
          srcs := srcs.push v
    return srcs

/-- Safely parse and elaborate a sample expression against `expectedTy` with configurable heartbeat cap. -/
def tryElabSampleWithHeartbeats (code : String) (expectedTy : Expr) (hb : Nat := 40000 * 1000) :
    TermElabM (Option SampleVal) :=
  withoutModifyingState do
    let initMsgs ← Core.getMessageLog
    Core.resetMessageLog
    let res ← tryCatchRuntimeEx
      (withCurrHeartbeats do
        withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := hb }) do
          let env ← getEnv
          match Parser.runParserCategory env `term code with
          | .error _ => return none
          | .ok stx =>
            let e ← elabTermEnsuringType stx expectedTy
            synthesizeSyntheticMVarsNoPostponing
            let e ← instantiateMVars e
            let msgs ← Core.getMessageLog
            if msgs.hasErrors || e.hasExprMVar || e.hasSorry then
              return none
            return some { expr := e, label := code })
      (fun _ => return none)
    Core.setMessageLog initMsgs
    return res

/-- Safely parse and elaborate a sample expression against `expectedTy`. -/
def tryElabSample (code : String) (expectedTy : Expr) : TermElabM (Option SampleVal) :=
  tryElabSampleWithHeartbeats code expectedTy (40000 * 1000)

/-- Collect bounded integer literals (`≤ 100000`) from an expression to seed AST-aware witness search. -/
private partial def collectAstIntLiterals (e : Expr) (acc : Array Int) : Array Int :=
  if acc.size >= 6 then acc
  else
    let addNat (n : Nat) (a : Array Int) : Array Int :=
      if n <= 2 || n > 100000 then a
      else
        let z : Int := Int.ofNat n
        if a.contains z then a else a.push z
    let acc :=
      match e with
      | .lit (.natVal n) => addNat n acc
      | _ =>
        if e.isAppOfArity ``OfNat.ofNat 3 then
          match e.getArg! 1 with
          | .lit (.natVal n) => addNat n acc
          | _ => acc
        else acc
    match e with
    | .app f a => collectAstIntLiterals a (collectAstIntLiterals f acc)
    | .lam _ t b _ => collectAstIntLiterals b (collectAstIntLiterals t acc)
    | .forallE _ t b _ => collectAstIntLiterals b (collectAstIntLiterals t acc)
    | .letE _ t v b _ => collectAstIntLiterals b (collectAstIntLiterals v (collectAstIntLiterals t acc))
    | .mdata _ b => collectAstIntLiterals b acc
    | _ => acc

/-- Expand AST integer constants `{c}` into nearby boundary values `[c, c - 1, c + 1, -c]`. -/
def extractAstIntSeeds (e : Expr) : Array Int := Id.run do
  let raw := collectAstIntLiterals e #[]
  let mut out : Array Int := #[]
  for c in raw do
    for cand in [c, c - 1, c + 1, -c] do
      if out.size < 8 && !out.contains cand then
        out := out.push cand
  return out

private partial def evalGroundInt? (t : Expr) : Option Int :=
  match t with
  | .lit (.natVal n) => some (Int.ofNat n)
  | _ =>
    if t.isAppOfArity ``OfNat.ofNat 3 then
      match t.getArg! 1 with
      | .lit (.natVal n) => some (Int.ofNat n)
      | _ => none
    else if t.isAppOfArity ``Neg.neg 3 then
      (evalGroundInt? (t.getArg! 2)).map (- ·)
    else if t.isAppOfArity ``Int.ofNat 1 then
      evalGroundInt? (t.getArg! 0)
    else if t.isAppOfArity ``HAdd.hAdd 6 then do
      let a ← evalGroundInt? (t.getArg! 4)
      let b ← evalGroundInt? (t.getArg! 5)
      return a + b
    else if t.isAppOfArity ``HSub.hSub 6 then do
      let a ← evalGroundInt? (t.getArg! 4)
      let b ← evalGroundInt? (t.getArg! 5)
      return a - b
    else if t.isAppOfArity ``HMul.hMul 6 then do
      let a ← evalGroundInt? (t.getArg! 4)
      let b ← evalGroundInt? (t.getArg! 5)
      return a * b
    else
      none

private def solveLinearPair (fv exprSide : Expr) (targetVal : Int) : Option Int :=
  if exprSide == fv then
    some targetVal
  else if exprSide.isAppOfArity ``HAdd.hAdd 6 then
    let lhs := exprSide.getArg! 4
    let rhs := exprSide.getArg! 5
    if lhs == fv then (evalGroundInt? rhs).map (targetVal - ·)
    else if rhs == fv then (evalGroundInt? lhs).map (targetVal - ·)
    else none
  else if exprSide.isAppOfArity ``HSub.hSub 6 then
    let lhs := exprSide.getArg! 4
    let rhs := exprSide.getArg! 5
    if lhs == fv then (evalGroundInt? rhs).map (targetVal + ·)
    else if rhs == fv then (evalGroundInt? lhs).map (· - targetVal)
    else none
  else if exprSide.isAppOfArity ``HMul.hMul 6 then
    let lhs := exprSide.getArg! 4
    let rhs := exprSide.getArg! 5
    let coeff? :=
      if lhs == fv then evalGroundInt? rhs
      else if rhs == fv then evalGroundInt? lhs
      else none
    match coeff? with
    | some c => if c != 0 && targetVal % c == 0 then some (targetVal / c) else none
    | none => none
  else
    none

/-- Solve 1-variable ground linear equalities mentioning `fv` inside `partialProp` conjuncts. -/
def solveLinearConstraintsForVar (fv partialProp : Expr) : Array Int := Id.run do
  let cs := flattenAnd partialProp
  let mut sols : Array Int := #[]
  for c in cs do
    if c.isAppOfArity ``Eq 3 then
      let lhs := c.getArg! 1
      let rhs := c.getArg! 2
      if let some rv := evalGroundInt? rhs then
        if let some s := solveLinearPair fv lhs rv then
          if !sols.contains s then sols := sols.push s
      if let some lv := evalGroundInt? lhs then
        if let some s := solveLinearPair fv rhs lv then
          if !sols.contains s then sols := sols.push s
  return sols

/--
Pure type-driven inhabitant enumeration:
Uses only standard numeric/algebraic/type constructors, AST integer seeds, linear constraint solutions,
and generic `ConstantInfo.inductInfo` constructor reflection — zero benchmark-specific samples.
-/
partial def samplesForType (ty : Expr) (perVarLimit : Nat)
    (astSeeds : Array Int := #[]) (depth : Nat := 0) : TermElabM (Array SampleVal) := do
  let ty ← instantiateMVars ty
  let mut codes : Array String := #[]
  if ty == mkSort .one then
    codes := #[
      "ZMod 6",
      "ZMod 4",
      "Equiv.Perm (Fin 3)",
      "ZMod 2",
      "ZMod 1",
      "Int"
    ]
  else if ty.isConstOf ``Nat then
    codes := #["0", "1", "2", "3", "4", "6"]
  else if ty.isConstOf ``Int then
    codes := #["(0 : ℤ)", "(1 : ℤ)", "(-1 : ℤ)", "(2 : ℤ)", "(-2 : ℤ)", "(3 : ℤ)"]
  else if ty.isConstOf ``Rat then
    codes := #["(0 : ℚ)", "(1 : ℚ)", "(-1 : ℚ)", "(1 / 2 : ℚ)", "(2 : ℚ)"]
  else if ty.isConstOf ``Real then
    codes := #["(0 : ℝ)", "(1 : ℝ)", "(-1 : ℝ)", "(1 / 2 : ℝ)", "(2 : ℝ)"]
  else if ty.isConstOf ``Complex then
    codes := #["(0 : ℂ)", "(1 : ℂ)", "Complex.I", "(1 + Complex.I)", "(-1 : ℂ)"]
  else if ty.isConstOf ``Bool then
    codes := #["false", "true"]
  else if ty == mkSort .zero then
    codes := #["False", "True"]
  else if ty.isAppOf ``ZMod then
    if ← safeDefEq ty (← parseTermType "ZMod 6") then
      codes := #["(0 : ZMod 6)", "(1 : ZMod 6)", "(2 : ZMod 6)", "(3 : ZMod 6)"]
    else if ← safeDefEq ty (← parseTermType "ZMod 4") then
      codes := #["(0 : ZMod 4)", "(1 : ZMod 4)", "(2 : ZMod 4)"]
    else if ← safeDefEq ty (← parseTermType "ZMod 2") then
      codes := #["(0 : ZMod 2)", "(1 : ZMod 2)"]
    else if ← safeDefEq ty (← parseTermType "ZMod 1") then
      codes := #["(0 : ZMod 1)"]
  else if ty.isAppOf ``Equiv.Perm then
    codes := #[
      "(1 : Equiv.Perm (Fin 3))",
      "Equiv.swap (0 : Fin 3) 1",
      "Equiv.swap (1 : Fin 3) 2"
    ]
  else if ty.isAppOf ``List then
    codes := #["([] : List ℕ)", "[0]", "[1]", "[0, 1]"]
  else if ty.isAppOf ``Option then
    codes := #["(none : Option ℕ)", "some 0", "some 1"]
  else if ty.isAppOf ``Finset then
    codes := #["(∅ : Finset ℕ)", "{0}", "{1}", "{0, 1}"]
  else if ty.isAppOf ``Set then
    codes := #[
      "(∅ : Set ℝ)",
      "(Set.univ : Set ℝ)",
      "({0} : Set ℝ)",
      "({0, 1} : Set ℝ)"
    ]
  else if ty.isForall then
    if ← safeDefEq ty (← mkArrow (mkConst ``Real) (mkConst ``Real)) then
      codes := #[
        "(fun _ : ℝ => 0)",
        "(fun x : ℝ => x)",
        "(fun x : ℝ => -x)",
        "(fun x : ℝ => x ^ 2)"
      ]
    else if ← safeDefEq ty (← parseTermType "Bool → Bool → Prop") then
      codes := #[
        "(fun _ _ => False)",
        "(fun _ _ => True)",
        "(fun x _ => x = true)",
        "(fun _ y => y = true)",
        "(fun x y => x = y)"
      ]
    else if ← safeDefEq ty (← mkArrow (mkConst ``Nat) (mkConst ``Real)) then
      codes := #[
        "(fun _ : ℕ => (0 : ℝ))",
        "(fun _ : ℕ => (1 : ℝ))",
        "(fun n : ℕ => (-1 : ℝ) ^ n)"
      ]
    else if ← safeDefEq ty (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) then
      codes := #[
        "(fun _ => 0)",
        "(fun _ => 1)",
        "(fun x => x)",
        "(fun x => x + 1)"
      ]
    else if ← safeDefEq ty (← mkArrow (mkConst ``Int) (mkConst ``Int)) then
      codes := #[
        "(fun _ => (0 : ℤ))",
        "(fun x => x)",
        "(fun x => -x)",
        "(fun x => x * x)"
      ]
    else if ← safeDefEq ty (← mkArrow (mkConst ``Nat) (mkSort .zero)) then
      codes := #[
        "(fun _ => False)",
        "(fun _ => True)",
        "(fun x => x = 0)",
        "(fun x => x > 0)"
      ]
    else if ← safeDefEq ty (← mkArrow (mkConst ``Nat) (mkConst ``Bool)) then
      codes := #[
        "(fun _ => false)",
        "(fun _ => true)",
        "(fun x => x == 0)"
      ]

  let trimmed := codes.extract 0 (min codes.size perVarLimit)
  let mut out : Array SampleVal := #[]
  for c in trimmed do
    if let some sv ← tryElabSample c ty then
      out := out.push sv

  if depth == 0 && !astSeeds.isEmpty then
    let mut seedCodes : Array String := #[]
    if ty.isConstOf ``Nat then
      for z in astSeeds do
        if z >= 0 && seedCodes.size < 4 then
          seedCodes := seedCodes.push s!"{z}"
    else if ty.isConstOf ``Int then
      for z in astSeeds do
        if seedCodes.size < 4 then
          seedCodes := seedCodes.push s!"({z} : ℤ)"
    else if ty.isConstOf ``Real then
      for z in astSeeds do
        if seedCodes.size < 4 then
          seedCodes := seedCodes.push s!"({z} : ℝ)"
    for sc in seedCodes do
      if !trimmed.contains sc then
        if let some sv ← tryElabSample sc ty then
          out := out.push sv

  -- Generic kernel InductiveVal constructor enumeration for arbitrary user/custom inductive types
  if out.isEmpty && depth <= 1 then
    if let .const indName _ := ty.getAppFn then
      if let some (.inductInfo iv) := (← getEnv).find? indName then
        for ctorName in iv.ctors do
          if out.size >= perVarLimit then break
          let ctorSample? ← withoutModifyingState do
            tryCatchRuntimeEx
              (do
                let ctorInfo ← getConstInfo ctorName
                let lvls ← ctorInfo.levelParams.mapM fun _ => mkFreshLevelMVar
                let ctorConst := Lean.mkConst ctorName lvls
                let ctorTy := ctorInfo.instantiateTypeLevelParams lvls
                let (mvars, binderInfos, retTy) ← forallMetaTelescopeReducing ctorTy
                if !(← isDefEq retTy ty) then
                  return none
                for i in [0:mvars.size] do
                  let mv := mvars[i]!
                  if !(← mv.mvarId!.isAssigned) && binderInfos[i]! == .instImplicit then
                    let mTy ← instantiateMVars (← inferType mv)
                    if let .some inst ← trySynthInstance mTy then
                      mv.mvarId!.assign inst
                let mut openExplicit : Array Expr := #[]
                for i in [0:mvars.size] do
                  let mv := mvars[i]!
                  if !(← mv.mvarId!.isAssigned) then
                    openExplicit := openExplicit.push mv
                if openExplicit.isEmpty then
                  let term ← instantiateMVars (mkAppN ctorConst mvars)
                  if !term.hasExprMVar && !term.hasSorry then
                    Meta.check term
                    return some { expr := term, label := toString (← ppExpr term) }
                else if openExplicit.size == 1 && depth == 0 then
                  let mv := openExplicit[0]!
                  let fTy ← instantiateMVars (← inferType mv)
                  if !(← safeDefEq fTy ty) then
                    let fieldSamples ← samplesForType fTy 2 astSeeds (depth + 1)
                    if let some fsv := fieldSamples[0]? then
                      mv.mvarId!.assign fsv.expr
                      let term ← instantiateMVars (mkAppN ctorConst mvars)
                      if !term.hasExprMVar && !term.hasSorry then
                        Meta.check term
                        return some { expr := term, label := toString (← ppExpr term) }
                return none)
              (fun _ => return none)
          if let some sv := ctorSample? then
            out := out.push sv

  return out
where
  parseTermType (s : String) : TermElabM Expr :=
    withoutModifyingState do
      let env ← getEnv
      match Parser.runParserCategory env `term s with
      | .error _ => return mkConst ``Unit
      | .ok stx =>
        let e ← elabType stx
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e

/-- Construct `¬(∀ x⃗, pre → conc)` (or `¬(∀ x⃗, conc)`) proof from a verified witness on `wArgs`. -/
def mkNegUniversalProof (binders : Array Expr) (pre conc : Expr) (hasHyps : Bool)
    (wArgs : Array Expr) (prfWit : Expr) : MetaM (Option (Expr × Expr)) := do
  let univBody ← if hasHyps then mkArrow pre conc else pure conc
  let univProp ← mkForallFVars binders univBody
  let negProp := mkApp (mkConst ``Not) univProp
  let prfOpt ← tryCatchRuntimeEx
    (withLocalDeclD `_hUniv univProp fun hUniv => do
      let applied := mkAppN hUniv wArgs
      let absurdTerm ←
        if hasHyps then
          let hPre ← mkAppM ``And.left #[prfWit]
          let hNotC ← mkAppM ``And.right #[prfWit]
          pure (mkApp hNotC (mkApp applied hPre))
        else
          pure (mkApp prfWit applied)
      let lam ← mkLambdaFVars #[hUniv] absurdTerm
      if ← verifySubgoalProof negProp lam then
        return some lam
      return none)
    (fun _ => return none)
  return prfOpt.map fun p => (negProp, p)

theorem ce_iff_disagree_ll (A B C : Prop) (h : ¬ (B ↔ C)) : ¬ ((A ↔ B) ↔ (A ↔ C)) := by tauto
theorem ce_iff_disagree_rr (A B C : Prop) (h : ¬ (B ↔ C)) : ¬ ((B ↔ A) ↔ (C ↔ A)) := by tauto
theorem ce_iff_disagree_lr (A B C : Prop) (h : ¬ (B ↔ C)) : ¬ ((A ↔ B) ↔ (C ↔ A)) := by tauto
theorem ce_iff_disagree_rl (A B C : Prop) (h : ¬ (B ↔ C)) : ¬ ((B ↔ A) ↔ (A ↔ C)) := by tauto

/-- Check whether ground-prover reflexivity/dsimp fix is enabled (defaults to on when P0 or P1 is enabled). -/
def groundRflFixEnabled : IO Bool := do
  match ← IO.getEnv "LEANDIFF_GROUND_RFL_FIX" with
  | some "0" | some "false" => return false
  | some "1" | some "true"  => return true
  | _ =>
    let p0 ← pass2EntryEnabled "LEANDIFF_DEF_RECONSTRUCT" true
    let p1 ← pass2EntryEnabled "LEANDIFF_DOMAIN_RESEARCH" true
    return p0 || p1

/-- Fast kernel-verified reflexivity proof for `a = a`, `P ↔ P`, and universally quantified forms `∀ xs, a = a` / `∀ xs, P ↔ P`. -/
def tryProveDirectReflExpr (goalType : Expr) : MetaM (Option Expr) := do
  tryCatchRuntimeEx
    (forallTelescope goalType fun xs body => do
      let prfBody? : Option Expr ←
        if body.isAppOfArity ``Eq 3 then
          let lhs := body.getArg! 1
          let rhs := body.getArg! 2
          if ← safeDefEq lhs rhs then
            pure (some (← mkEqRefl lhs))
          else
            pure none
        else if body.isAppOfArity ``Iff 2 then
          let lhs := body.getArg! 0
          let rhs := body.getArg! 1
          if ← safeDefEq lhs rhs then
            pure (some (mkApp (mkConst ``Iff.refl) lhs))
          else
            pure none
        else
          pure none
      match prfBody? with
      | none => return none
      | some pb =>
        let prf ← mkLambdaFVars xs pb
        if ← verifySubgoalProof goalType prf then
          return some prf
        return none)
    (fun _ => return none)

mutual
/-- Proof-producing ground evaluator with recursive `And`/`Or` splitting and generic `unfoldDefinition?` refutation. -/
partial def tryProveGroundExpr (goalType : Expr) (depth : Nat := 0)
    (disproved? : Option (IO.Ref Bool) := none) : TermElabM (Option Expr) := do
  if goalType.isAppOfArity ``And 2 then
    let g0 := goalType.getArg! 0
    let g1 := goalType.getArg! 1
    let some p0 ← tryProveGroundExpr g0 depth disproved? | return none
    let some p1 ← tryProveGroundExpr g1 depth disproved? | return none
    let prf ← mkAppM ``And.intro #[p0, p1]
    if ← verifySubgoalProof goalType prf then
      return some prf
    return none

  if goalType.isAppOfArity ``Or 2 then
    let g0 := goalType.getArg! 0
    let g1 := goalType.getArg! 1
    let leftRef ← disproved?.mapM fun _ => IO.mkRef false
    let rightRef ← disproved?.mapM fun _ => IO.mkRef false
    if let some p0 ← tryProveGroundExpr g0 depth leftRef then
      let prf ← mkAppOptM ``Or.inl #[some g0, some g1, some p0]
      if ← verifySubgoalProof goalType prf then
        return some prf
    if let some p1 ← tryProveGroundExpr g1 depth rightRef then
      let prf ← mkAppOptM ``Or.inr #[some g0, some g1, some p1]
      if ← verifySubgoalProof goalType prf then
        return some prf
    if let (some flag, some l, some r) := (disproved?, leftRef, rightRef) then
      if (← l.get) && (← r.get) then flag.set true
    return none

  let useRflFix ← groundRflFixEnabled
  let useDefRec ← pass2EntryEnabled "LEANDIFF_DEF_RECONSTRUCT" true
  let useDomRes ← pass2EntryEnabled "LEANDIFF_DOMAIN_RESEARCH" true

  -- Fast-path direct reflexivity (`a = a`, `P ↔ P`, `∀ xs, f xs = f xs`, `∀ xs, P xs ↔ P xs`)
  if useRflFix then
    if let some prf ← tryProveDirectReflExpr goalType then
      return some prf

  -- General propositional cancellation for `¬ ((A ↔ B) ↔ (A ↔ C))` (and symmetries) without evaluating `A`
  if useDefRec && goalType.isAppOfArity ``Not 1 then
    let inner := goalType.getArg! 0
    if inner.isAppOfArity ``Iff 2 then
      let lhs := inner.getArg! 0
      let rhs := inner.getArg! 1
      if lhs.isAppOfArity ``Iff 2 && rhs.isAppOfArity ``Iff 2 then
        let a1 := lhs.getArg! 0
        let b1 := lhs.getArg! 1
        let a2 := rhs.getArg! 0
        let b2 := rhs.getArg! 1
        let cases : Array (Expr × Expr × Expr × Expr × Name) := #[
          (a1, a2, b1, b2, ``ce_iff_disagree_ll),
          (b1, b2, a1, a2, ``ce_iff_disagree_rr),
          (a1, b2, b1, a2, ``ce_iff_disagree_lr),
          (b1, a2, a1, b2, ``ce_iff_disagree_rl)
        ]
        for (c1, c2, o1, o2, lemName) in cases do
          if ← safeDefEq c1 c2 then
            let subGoal := mkApp (mkConst ``Not) (mkApp2 (mkConst ``Iff) o1 o2)
            if let some hSub ← tryProveGroundExpr subGoal depth disproved? then
              let prf := mkApp4 (mkConst lemName) c1 o1 o2 hSub
              if ← verifySubgoalProof goalType prf then
                return some prf

  match ← tryKernelDecideExpr goalType with
  | some (true, prf) => return some prf
  | some (false, _) =>
    if let some flag := disproved? then flag.set true
    return none
  | none => pure ()

  if useRflFix then
    if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| (try dsimp only at *) <;> (norm_num; done))) (15000 * 1000) then
      return some prf
    if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| (try dsimp only at *) <;> (simp; done))) (15000 * 1000) then
      return some prf
    if useDomRes then
      let usedC := goalType.getUsedConstants
      if usedC.contains ``Complex && usedC.contains ``HPow.hPow then
        if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| (try dsimp only at *) <;> (norm_num [Complex.zero_cpow]; done))) (15000 * 1000) then
          return some prf
  else
    if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| (try dsimp only at *); norm_num; done)) (15000 * 1000) then
      return some prf
    if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| (try dsimp only at *); simp; done)) (15000 * 1000) then
      return some prf

  let eqns ← collectDefEqnNames goalType
  if !eqns.isEmpty then
    let simpLemmas : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ← eqns.mapM fun n => do
      let id := mkIdent n
      `(Lean.Parser.Tactic.simpLemma| $id:ident)
    let unfoldTac : Syntax ←
      if useRflFix then
        `(tactic| (try dsimp only at *) <;> simp only [$simpLemmas,*] at * <;> (first | rfl | (norm_num; done) | safe_omega | linarith | simp))
      else
        `(tactic| (try dsimp only at *); simp only [$simpLemmas,*] at *; first | rfl | (norm_num; done) | safe_omega | linarith | simp)
    if let some prf ← tryProveWithTacticExpr goalType unfoldTac (20000 * 1000) then
      return some prf

  let comboTac : Syntax ←
    if useRflFix then
      `(tactic| (try dsimp only at *) <;> intros <;> (first | rfl | (norm_num; done) | safe_omega | linarith | nlinarith | ring | group | tauto))
    else
      `(tactic| (try dsimp only at *); intros; first | rfl | (norm_num; done) | safe_omega | linarith | nlinarith | ring | group | tauto)
  if let some prf ← tryProveWithTacticExpr goalType comboTac (20000 * 1000) then
    return some prf

  -- Generic negated-universal refutation via kernel-defeq `unfoldDefinition?` + bounded witness search
  if depth == 0 && goalType.isAppOfArity ``Not 1 then
    let mut cur := goalType.getArg! 0
    for _ in [0:4] do
      if cur.isForall then break
      match ← tryCatchRuntimeEx (unfoldDefinition? cur) (fun _ => pure none) with
      | some next => cur := next.headBeta
      | none => break
    if cur.isForall then
      let prfOpt ← forallTelescope cur fun fvars body => do
        let v ← buildDecomposedView fvars body
        if v.hasDepProofFVar || v.bindersInOrder.isEmpty then
          return none
        let negAtX :=
          if v.flatHyps.isEmpty then
            mkApp (mkConst ``Not) v.concExpr
          else
            mkApp2 (mkConst ``And) v.preExpr (mkApp (mkConst ``Not) v.concExpr)
        let some w ← findSatisfyingWitnessCert v.bindersInOrder negAtX 1 | return none
        let some (_, prfNeg) ← mkNegUniversalProof v.bindersInOrder v.preExpr v.concExpr (!v.flatHyps.isEmpty) w.args w.proofTerm | return none
        if ← verifySubgoalProof goalType prfNeg then
          return some prfNeg
        return none
      if let some prf := prfOpt then
        return some prf

  return none

/--
Sequential dependent DFS over `binders` returning a `WitnessCert` whose `proofTerm`
is verified by `Meta.check` against `targetProp[binders := wArgs]`.
-/
partial def searchWitnessDFS
    (binders : Array Expr)
    (targetProp : Expr)
    (perVarLimit : Nat)
    (astSeeds : Array Int)
    (depth : Nat)
    (budgetRef : IO.Ref Nat)
    (idx : Nat)
    (chosenExprs : Array Expr)
    (chosenLabels : Array String)
    (chosenAssigns : Array BindingAssignment := #[]) : TermElabM (Option WitnessCert) := do
  if (← budgetRef.get) == 0 then
    return none
  if idx >= binders.size then
    let instProp := targetProp.replaceFVars binders chosenExprs
    if !instProp.hasFVar then
      budgetRef.modify (· - 1)
      if let some prf ← tryProveGroundExpr instProp depth then
        let lbl := if chosenLabels.isEmpty then "(closed proposition)" else String.intercalate ", " chosenLabels.toList
        return some {
          label := lbl
          args := chosenExprs
          instProp := instProp
          proofTerm := prf
          assignments := chosenAssigns
        }
    return none

  let fv := binders[idx]!
  let decl ← fv.fvarId!.getDecl
  let expectedTy := decl.type.replaceFVars (binders.extract 0 idx) chosenExprs

  if decl.binderInfo == .instImplicit then
    match ← withoutModifyingState (trySynthInstance expectedTy) with
    | .some instExpr =>
      searchWitnessDFS binders targetProp perVarLimit astSeeds depth budgetRef (idx + 1)
        (chosenExprs.push instExpr) chosenLabels chosenAssigns
    | _ =>
      return none
  else
    let expectedTyStr := toString (← ppExpr expectedTy)
    let limit := if ← withoutModifyingState (isDefEq expectedTy (mkSort .one)) then 6 else perVarLimit
    let curTarget := targetProp.replaceFVars (binders.extract 0 idx) chosenExprs
    let linSols := solveLinearConstraintsForVar fv curTarget
    let mut linPool : Array SampleVal := #[]
    for sol in linSols do
      if expectedTy.isConstOf ``Nat then
        if sol >= 0 then
          if let some sv ← tryElabSample s!"{sol}" expectedTy then
            linPool := linPool.push sv
      else if expectedTy.isConstOf ``Int then
        if let some sv ← tryElabSample s!"({sol} : ℤ)" expectedTy then
          linPool := linPool.push sv
      else if expectedTy.isConstOf ``Real then
        if let some sv ← tryElabSample s!"({sol} : ℝ)" expectedTy then
          linPool := linPool.push sv
    let basePool ← samplesForType expectedTy limit astSeeds depth
    let mut pool := linPool
    for sv in basePool do
      if !linPool.any (·.label == sv.label) then
        pool := pool.push sv
    if pool.isEmpty then
      return none
    for sv in pool do
      if (← budgetRef.get) == 0 then
        break
      let lbl := s!"{decl.userName} := {sv.label}"
      let assign : BindingAssignment := {
        varName := decl.userName.toString
        varType := expectedTyStr
        value := sv.label
      }
      if let some hit ← searchWitnessDFS binders targetProp perVarLimit astSeeds depth budgetRef (idx + 1)
          (chosenExprs.push sv.expr) (chosenLabels.push lbl) (chosenAssigns.push assign) then
        return some hit
    return none

/-- Search for a concrete assignment to `binders` satisfying `targetProp` and return a verified `WitnessCert`. -/
partial def findSatisfyingWitnessCert (binders : Array Expr) (targetProp : Expr) (depth : Nat := 0) :
    TermElabM (Option WitnessCert) := do
  if binders.isEmpty then
    if !targetProp.hasFVar then
      if let some prf ← tryProveGroundExpr targetProp depth then
        return some {
          label := "(closed proposition)"
          args := #[]
          instProp := targetProp
          proofTerm := prf
          assignments := #[]
        }
    return none
  let mut numObj := 0
  for fv in binders do
    let decl ← fv.fvarId!.getDecl
    if decl.binderInfo != .instImplicit then
      numObj := numObj + 1
  let perVar :=
    if depth > 0 then 3
    else if numObj <= 1 then 6
    else if numObj == 2 then 5
    else if numObj == 3 then 4
    else 2
  let astSeeds := extractAstIntSeeds targetProp
  let budgetRef ← IO.mkRef (if depth > 0 then 16 else if numObj == 3 then 48 else 36)
  searchWitnessDFS binders targetProp perVar astSeeds depth budgetRef 0 #[] #[] #[]
end

/-- Label-only convenience wrapper over `findSatisfyingWitnessCert`. -/
def findSatisfyingWitness (binders : Array Expr) (targetProp : Expr) :
    TermElabM (Option String) := do
  return (← findSatisfyingWitnessCert binders targetProp 0).map (·.label)

/-- Pass-2 annotated sample value distinguishing frozen vs newly added candidates and their source. -/
structure Pass2SampleVal where
  val    : SampleVal
  isNew  : Bool
  source : String
  deriving Inhabited

/-- Ordered generic fallback spellings tried in Pass-2 only when frozen + container + constructor reflection yield nothing. -/
private def genericFallbackCodes : Array (String × String) := #[
  ("bottom", "⊥"), ("top", "⊤"), ("zero", "0"), ("one", "1"), ("empty", "∅"),
  ("set_univ", "Set.univ"), ("default", "default"), ("identity", "id"),
  ("const_zero", "fun _ => 0"), ("const_one", "fun _ => 1"), ("const_true", "fun _ => True"),
  ("const_false", "fun _ => False"), ("const_default", "fun _ => default")
]

private def pass2FallbackHeartbeats : Nat := 8000 * 1000

private def pushPass2Unique (acc : Array Pass2SampleVal) (sv : SampleVal) (isNew : Bool) (src : String) :
    TermElabM (Array Pass2SampleVal) := do
  for prev in acc do
    if ← safeDefEq prev.val.expr sv.expr then
      return acc
  return acc.push { val := sv, isNew := isNew, source := src }

private def mkCheckedContainerTerm (expectedTy : Expr) (label : String) (build : MetaM Expr) :
    TermElabM (Option SampleVal) :=
  withoutModifyingState do
    let initMsgs ← Core.getMessageLog
    Core.resetMessageLog
    let res ← tryCatchRuntimeEx
      (withCurrHeartbeats do
        withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := pass2FallbackHeartbeats }) do
          let term ← instantiateMVars (← build)
          if term.hasExprMVar || term.hasSorry then
            return none
          let termTy ← instantiateMVars (← inferType term)
          if !(← safeDefEq termTy expectedTy) then
            return none
          Meta.check term
          return some { expr := term, label := label })
      (fun _ => return none)
    Core.setMessageLog initMsgs
    return res

/-- Types mentioned by the input, collected before exploring assignments. Only closed terms
whose inferred type is a non-propositional sort can instantiate a type binder. -/
private def collectTypeSeeds (e : Expr) (seeds : Array Expr) : MetaM (Array Expr) := do
  let mut out := seeds
  let mut todo := #[e]
  let mut seen : Std.HashSet Expr := {}
  while !todo.isEmpty && out.size < 4 do
    let t := todo.back!
    todo := todo.pop
    if seen.contains t then continue
    seen := seen.insert t
    if (t.isConst || t.isApp) && !t.hasLooseBVars && !t.hasFVar && !t.hasMVar then
      let isType ← tryCatchRuntimeEx (do
        let sort ← inferType t
        return sort.isSort && sort != mkSort .zero) (fun _ => pure false)
      if isType && !out.contains t then out := out.push t
    match t with
    | .app f a => todo := (todo.push a).push f
    | .lam _ dom body _ | .forallE _ dom body _ => todo := (todo.push body).push dom
    | .letE _ ty val body _ => todo := ((todo.push body).push val).push ty
    | .mdata _ body | .proj _ _ body => todo := todo.push body
    | _ => pure ()
  return out

/-- Both sides of a required term equality can constrain a binder. Equalities buried under
negation, disjunction, or a quantifier are never required by this rule. -/
private def equalityHints (target : Expr) : Array (Expr × Expr) := Id.run do
  let mut out := #[]
  for e in flattenAnd target do
    if e.isAppOfArity ``Eq 3 then
      let lhs := e.getArg! 1
      let rhs := e.getArg! 2
      if lhs.isFVar && !(e.getArg! 0).isSort then out := out.push (lhs, rhs)
      if rhs.isFVar && !(e.getArg! 0).isSort then out := out.push (rhs, lhs)
  return out

structure Pass2Query where
  typeSeeds : Array Expr := #[]
  equalities : Array (Expr × Expr) := #[]
  astSeeds : Array Int := #[]
  perVar : Nat
  depth : Nat

/-- Pre-existing candidates come from the same bounded pool as pass one. Additional type
inhabitants are available only for type binders and are validated against their actual sort. -/
partial def pass2SamplesForType (ty : Expr) (limit : Nat) (query : Pass2Query)
    (depth : Nat := 0) : TermElabM (Array Pass2SampleVal) := do
  let ty := (← instantiateMVars ty).consumeMData
  let frozenBase ← samplesForType ty limit query.astSeeds depth
  let mut out := frozenBase.map fun sv => { val := sv, isNew := false, source := "frozen" : Pass2SampleVal }
  if ty.isSort && ty != mkSort .zero then
    for (term, source) in #[(Lean.mkConst ``Unit, "type_unit"), (Lean.mkConst ``Empty, "type_empty")] do
      if ← safeDefEq (← inferType term) ty then
        out ← pushPass2Unique out ⟨term, toString (← ppExpr term)⟩ true source
    for term in query.typeSeeds do
      if ← safeDefEq (← inferType term) ty then
        out ← pushPass2Unique out ⟨term, toString (← ppExpr term)⟩ true "ast_type"
    return out

  -- (2) Polymorphic container generalization (`Set`, `Finset`, `List`, `Option`)
  let isSet := ty.isAppOf ``Set && ty.getAppNumArgs == 1
  let isFinset := ty.isAppOf ``Finset && ty.getAppNumArgs == 1
  let isList := ty.isAppOf ``List && ty.getAppNumArgs == 1
  let isOption := ty.isAppOf ``Option && ty.getAppNumArgs == 1
  if (isSet || isFinset || isList || isOption) && out.size < limit then
    let elemTy := ty.getAppArgs[0]!
    let elemFirst? : Option SampleVal ← do
      if depth == 0 then
        let elemCands ← pass2SamplesForType elemTy 1 query (depth + 1)
        pure (elemCands[0]?.map (·.val))
      else
        pure none
    if isSet then
      if out.size < limit then
        if let some sv ← tryElabSampleWithHeartbeats "∅" ty pass2FallbackHeartbeats then
          out ← pushPass2Unique out sv true "container_set_empty"
      if out.size < limit then
        if let some sv ← tryElabSampleWithHeartbeats "Set.univ" ty pass2FallbackHeartbeats then
          out ← pushPass2Unique out sv true "container_set_univ"
      if out.size < limit then
        if let some e0 := elemFirst? then
          if let some sv ← mkCheckedContainerTerm ty s!"\{{e0.label}}"
              (mkAppOptM ``Set.singleton #[some elemTy, some e0.expr]) then
            out ← pushPass2Unique out sv true "container_set_singleton"
    else if isFinset then
      if out.size < limit then
        if let some sv ← tryElabSampleWithHeartbeats "∅" ty pass2FallbackHeartbeats then
          out ← pushPass2Unique out sv true "container_finset_empty"
      if out.size < limit then
        if let some sv ← tryElabSampleWithHeartbeats "Finset.univ" ty pass2FallbackHeartbeats then
          out ← pushPass2Unique out sv true "container_finset_univ"
      if out.size < limit then
        if let some e0 := elemFirst? then
          if let some sv ← mkCheckedContainerTerm ty s!"\{{e0.label}}"
              (mkAppOptM ``Singleton.singleton #[some elemTy, some ty, none, some e0.expr]) then
            out ← pushPass2Unique out sv true "container_finset_singleton"
    else if isList then
      if out.size < limit then
        if let some sv ← tryElabSampleWithHeartbeats "[]" ty pass2FallbackHeartbeats then
          out ← pushPass2Unique out sv true "container_list_empty"
      if out.size < limit then
        if let some e0 := elemFirst? then
          if let some sv ← mkCheckedContainerTerm ty s!"[{e0.label}]" (do
              let nilE ← mkAppOptM ``List.nil #[some elemTy]
              mkAppOptM ``List.cons #[some elemTy, some e0.expr, some nilE]) then
            out ← pushPass2Unique out sv true "container_list_singleton"
    else if isOption then
      if out.size < limit then
        if let some sv ← tryElabSampleWithHeartbeats "none" ty pass2FallbackHeartbeats then
          out ← pushPass2Unique out sv true "container_option_none"
      if out.size < limit then
        if let some e0 := elemFirst? then
          if let some sv ← mkCheckedContainerTerm ty s!"some ({e0.label})"
              (mkAppOptM ``Option.some #[some elemTy, some e0.expr]) then
            out ← pushPass2Unique out sv true "container_option_some"

  -- (1) Generic fallback: only when frozen + container + constructor reflection still yield nothing
  if out.isEmpty then
    for (name, code) in genericFallbackCodes do
      if out.size >= limit then break
      if let some sv ← tryElabSampleWithHeartbeats code ty pass2FallbackHeartbeats then
        out ← pushPass2Unique out sv true s!"fallback_{name}"

  return out

private def getCachedPass2Samples
    (cacheRef : IO.Ref (Std.HashMap Expr (Array Pass2SampleVal)))
    (expectedTy : Expr) (query : Pass2Query) : TermElabM (Array Pass2SampleVal) := do
  let ty := (← instantiateMVars expectedTy).consumeMData
  let cache ← cacheRef.get
  if let some hit := cache[ty]? then
    return hit
  let isTypeSort ← withoutModifyingState (isDefEq ty (mkSort .one))
  let res ← pass2SamplesForType ty (if isTypeSort then 6 else query.perVar) query query.depth
  cacheRef.modify (·.insert ty res)
  return res

/--
Check whether any non-instance binder in `binders[startIdx .. binders.size - 1]` can still yield
a Pass-2 new candidate under the current partial assignment `chosenExprs`.
Dependent binders (whose types mention unassigned binders in `binders[startIdx..]`) are treated
conservatively as potentially producing new candidates until those earlier binders are instantiated.
-/
private def suffixCanProduceNew
    (binders : Array Expr) (chosenExprs : Array Expr) (startIdx : Nat)
    (cacheRef : IO.Ref (Std.HashMap Expr (Array Pass2SampleVal)))
    (query : Pass2Query) :
    TermElabM Bool := do
  let assigned := binders.extract 0 chosenExprs.size
  let mut unassignedIds : Array FVarId := #[]
  for k in [chosenExprs.size : binders.size] do
    unassignedIds := unassignedIds.push binders[k]!.fvarId!
  for j in [startIdx : binders.size] do
    let fv := binders[j]!
    let decl ← fv.fvarId!.getDecl
    if decl.binderInfo != .instImplicit then
      if query.equalities.any (fun (x, _) => x == fv) then return true
      let substTy := decl.type.replaceFVars assigned chosenExprs
      if substTy.hasAnyFVar (fun fid => unassignedIds.contains fid) then
        return true
      let cands ← getCachedPass2Samples cacheRef substTy query
      if cands.any (·.isNew) then
        return true
  return false

/--
Pass-2 sequential dependent DFS:
- Evaluates ONLY complete assignments containing at least one Pass-2 new candidate (`usedNew == true`).
- Prunes branches early whenever `usedNew == false` and no remaining binder can produce a new value.
- Caches type candidates per query; computes linear constraint solutions per branch (always marked frozen).
- Keeps all nested searches inside `tryProveGroundExpr` strictly on the frozen path.
-/
private partial def searchWitnessPass2DFS
    (binders : Array Expr)
    (targetProp : Expr)
    (query : Pass2Query)
    (budgetRef : IO.Ref Nat)
    (cacheRef : IO.Ref (Std.HashMap Expr (Array Pass2SampleVal)))
    (idx : Nat)
    (chosenExprs : Array Expr)
    (chosenLabels : Array String)
    (chosenAssigns : Array BindingAssignment)
    (usedNew : Bool)
    (chosenNewPairs : Array (String × String)) : TermElabM (Option WitnessCert) := do
  if (← budgetRef.get) == 0 then
    return none
  if idx >= binders.size then
    if !usedNew then
      return none
    let instProp := targetProp.replaceFVars binders chosenExprs
    if !instProp.hasFVar then
      budgetRef.modify (· - 1)
      modifyPass2Diag fun d => { d with leafSent := d.leafSent + 1 }
      let disproved ← IO.mkRef false
      if let some prf ← tryProveGroundExpr instProp query.depth (some disproved) then
        let newSources := chosenNewPairs.map (·.2)
        modifyPass2Diag fun d => {
          d with
          leafProved := d.leafProved + 1
          leafProvedSources := d.leafProvedSources ++ newSources
        }
        let baseLbl := if chosenLabels.isEmpty then "(closed proposition)" else String.intercalate ", " chosenLabels.toList
        let newTag := String.intercalate ", " (chosenNewPairs.toList.map fun (v, s) => s!"{v}={s}")
        let lbl := s!"{baseLbl} [pass2: {newTag}]"
        return some {
          label := lbl
          args := chosenExprs
          instProp := instProp
          proofTerm := prf
          assignments := chosenAssigns
          fromPass2 := true
          pass2Sources := newSources
        }
      else if ← disproved.get then
        modifyPass2Diag fun d => { d with leafDisproved := d.leafDisproved + 1 }
      else if let some ref := pass2DiagExt.getState (← getEnv) then
        let d ← ref.get
        let id := d.queriesStarted
        let goals ← if d.unresolvedGoals.back?.any (fun entry => entry.1 == id) then pure d.unresolvedGoals
          else pure (d.unresolvedGoals.push (id, toString (← ppExpr (← mkForallFVars binders targetProp))))
        let leaf : UnresolvedAssignment := ⟨id, chosenAssigns, chosenNewPairs.map (·.2)⟩
        ref.set { d with leafUnresolved := d.leafUnresolved + 1, unresolvedGoals := goals,
                         unresolvedAssignments := d.unresolvedAssignments.push leaf }
    return none

  if !usedNew then
    if !(← suffixCanProduceNew binders chosenExprs idx cacheRef query) then
      return none

  let fv := binders[idx]!
  let decl ← fv.fvarId!.getDecl
  let expectedTy := decl.type.replaceFVars (binders.extract 0 idx) chosenExprs

  if decl.binderInfo == .instImplicit then
    match ← withoutModifyingState (tryCatchRuntimeEx (trySynthInstance expectedTy) (fun _ => pure .none)) with
    | .some instExpr =>
      searchWitnessPass2DFS binders targetProp query
        budgetRef cacheRef (idx + 1) (chosenExprs.push instExpr) chosenLabels chosenAssigns usedNew chosenNewPairs
    | _ =>
      return none
  else
    let expectedTyStr := toString (← ppExpr expectedTy)
    let curTarget := targetProp.replaceFVars (binders.extract 0 idx) chosenExprs
    let linSols := solveLinearConstraintsForVar fv curTarget
    let mut linPool : Array SampleVal := #[]
    for sol in linSols do
      if expectedTy.isConstOf ``Nat then
        if sol >= 0 then
          if let some sv ← tryElabSample s!"{sol}" expectedTy then
            linPool := linPool.push sv
      else if expectedTy.isConstOf ``Int then
        if let some sv ← tryElabSample s!"({sol} : ℤ)" expectedTy then
          linPool := linPool.push sv
      else if expectedTy.isConstOf ``Real then
        if let some sv ← tryElabSample s!"({sol} : ℝ)" expectedTy then
          linPool := linPool.push sv

    let basePool ← getCachedPass2Samples cacheRef expectedTy query
    let mut pool : Array Pass2SampleVal := #[]
    for lsv in linPool do
      pool := pool.push { val := lsv, isNew := false, source := "frozen" }
    for psv in basePool do
      let dupLabel := linPool.any (·.label == psv.val.label)
      if !dupLabel then
        let dupDefEq ← if psv.isNew && !linPool.isEmpty then
          linPool.anyM (fun l => safeDefEq l.expr psv.val.expr)
        else
          pure false
        if !dupDefEq then
          pool := pool.push psv
    if !expectedTy.isSort then
      for (x, rhs) in query.equalities do
        if x != fv then continue
        let value := rhs.replaceFVars (binders.extract 0 idx) chosenExprs
        if value.hasFVar || value.hasLooseBVars || value.hasMVar then continue
        if !(← safeDefEq expectedTy (← inferType value)) then continue
        let old ← pool.findM? (fun p => safeDefEq p.val.expr value)
        let candidate := old.getD { val := ⟨value, toString (← ppExpr value)⟩,
                                    isNew := true, source := "equality_premise" }
        pool := #[candidate]
        break
    if pool.isEmpty then return none
    pool := pool.filter (·.isNew) ++ pool.filter (!·.isNew)

    let needNewHere ← do
      if usedNew then pure false
      else
        -- If no strictly-later binder can produce a new candidate, this binder must pick a new one.
        -- Keep `chosenExprs` at length `idx` so binders depending on `fv` (`binders[idx]`) stay treated as dependent.
        let laterCan ← suffixCanProduceNew binders chosenExprs (idx + 1)
          cacheRef query
        pure (!laterCan)

    for psv in pool do
      if (← budgetRef.get) == 0 then
        break
      if needNewHere && !psv.isNew then
        continue
      let sv := psv.val
      let lbl := s!"{decl.userName} := {sv.label}"
      let assign : BindingAssignment := {
        varName := decl.userName.toString
        varType := expectedTyStr
        value := sv.label
      }
      let nextUsedNew := usedNew || psv.isNew
      let nextNewPairs :=
        if psv.isNew then chosenNewPairs.push (decl.userName.toString, psv.source)
        else chosenNewPairs
      if let some hit ← searchWitnessPass2DFS binders targetProp query
          budgetRef cacheRef (idx + 1) (chosenExprs.push sv.expr) (chosenLabels.push lbl) (chosenAssigns.push assign)
          nextUsedNew nextNewPairs then
        return some hit
    return none

/-- Pass-2 witness search with independent leaf budget equal to the corresponding frozen search. -/
def findSatisfyingWitnessPass2Cert (binders : Array Expr) (targetProp : Expr) (depth : Nat := 0) :
    TermElabM (Option WitnessCert) := do
  if binders.isEmpty then
    return none
  let mut numObj := 0
  for fv in binders do
    let decl ← fv.fvarId!.getDecl
    if decl.binderInfo != .instImplicit then
      numObj := numObj + 1
  if numObj == 0 then
    return none
  let frozenBasePerVar :=
    if depth > 0 then 3
    else if numObj <= 1 then 6
    else if numObj == 2 then 5
    else if numObj == 3 then 4
    else 2
  let mut typeSeeds := #[]
  if ← binders.anyM (fun x => do
       let ty := (← x.fvarId!.getDecl).type
       return ty.isSort && ty != mkSort .zero) then
    for x in binders do
      typeSeeds ← collectTypeSeeds (← x.fvarId!.getDecl).type typeSeeds
    typeSeeds ← collectTypeSeeds targetProp typeSeeds
  let query : Pass2Query := {
    perVar := frozenBasePerVar
    depth, typeSeeds
    equalities := equalityHints targetProp
    astSeeds := extractAstIntSeeds targetProp }
  let cacheRef : IO.Ref (Std.HashMap Expr (Array Pass2SampleVal)) ← IO.mkRef {}
  modifyPass2Diag fun d => { d with queriesStarted := d.queriesStarted + 1 }
  if !(← suffixCanProduceNew binders #[] 0 cacheRef query) then
    modifyPass2Diag fun d => { d with queriesSkippedNoNew := d.queriesSkippedNoNew + 1 }
    return none
  let budgetRef ← IO.mkRef (if depth > 0 then 16 else if numObj == 3 then 48 else 36)
  let hit? ← searchWitnessPass2DFS binders targetProp query
    budgetRef cacheRef 0 #[] #[] #[] false #[]
  if hit?.isSome then
    modifyPass2Diag fun d => { d with queriesWitnessHit := d.queriesWitnessHit + 1 }
  return hit?

/--
Unified concrete-level counterexample search: tries `findSatisfyingWitnessCert` directly on `(binders, targetProp)`
first; if unresolved and universe parameters are present, specializes all universe parameters to `Level.zero`
inside an isolated `forallBoundedTelescope` and searches at the concrete level.
Only when `enablePass2 = true` and the entire frozen flow fails does it launch Pass-2 (original level, then `Level.zero`).
-/
def withConcreteWitnessSearch {α : Type} (binders : Array Expr) (targetProp : Expr) (depth : Nat := 0)
    (onHit : Bool → Array Expr → Expr → WitnessCert → TermElabM (Option α))
    (enablePass2 : Bool := false) : TermElabM (Option α) := do
  if let some wc ← findSatisfyingWitnessCert binders targetProp depth then
    if let some res ← onHit false binders targetProp wc then
      return some res
  let closed ← mkForallFVars binders targetProp
  let hasLvlParams := !(collectLevelParams {} closed).params.isEmpty
  let closed0 := if hasLvlParams then groundLevelParamsToZero closed else closed
  let canSpec := hasLvlParams && closed0 != closed
  if canSpec then
    let frozenSpec? ← forallBoundedTelescope closed0 (some binders.size) fun binders0 body0 => do
      if binders0.size != binders.size then
        return none
      let some wc0 ← findSatisfyingWitnessCert binders0 body0 depth | return none
      onHit true binders0 body0 wc0
    if frozenSpec?.isSome then
      return frozenSpec?
  if !enablePass2 then
    return none
  if let some wc ← findSatisfyingWitnessPass2Cert binders targetProp depth then
    if let some res ← onHit false binders targetProp wc then
      recordPass2CertVerified wc.pass2Sources
      return some res
    else
      recordPass2CertLiftFailure
  if canSpec then
    let p2Spec? ← forallBoundedTelescope closed0 (some binders.size) fun binders0 body0 => do
      if binders0.size != binders.size then
        return none
      let some wc0 ← findSatisfyingWitnessPass2Cert binders0 body0 depth | return none
      match ← onHit true binders0 body0 wc0 with
      | some res =>
        recordPass2CertVerified wc0.pass2Sources
        return some res
      | none =>
        recordPass2CertLiftFailure
        return none
    if p2Spec?.isSome then
      return p2Spec?
  return none

/-- Binder metadata paired with concrete witness expression for domain verification. -/
structure WitnessBinderVal where
  userName   : Name
  binderInfo : BinderInfo
  val        : Expr
  deriving Inhabited

/-- Try to lift a `WitnessCert` on `(v.bindersInOrder, negAtX)` to a kernel-verified proof of `¬s`. -/
private def liftWitnessToNegStmt (s : Expr) (v : DecomposedView) (w : WitnessCert) :
    TermElabM (Option (String × Array BindingAssignment × Array WitnessBinderVal × Expr)) := do
  let wbVals : Array WitnessBinderVal ← (v.bindersInOrder.zip w.args).mapM fun (fv, argVal) => do
    let decl ← fv.fvarId!.getDecl
    pure { userName := decl.userName, binderInfo := decl.binderInfo, val := argVal }
  let some (negGoal, prfNeg) ← mkNegUniversalProof v.bindersInOrder v.preExpr v.concExpr (!v.flatHyps.isEmpty) w.args w.proofTerm | return none
  if (← safeDefEq negGoal (mkApp (mkConst ``Not) s)) && (← verifyInKernel (mkApp (mkConst ``Not) s) prfNeg) then
    return some (w.label, w.assignments, wbVals, prfNeg)
  -- General decomposition bridge when `s` has curried hypotheses, out-of-order binders, or `True → ...` padding
  let liftedOpt ← tryCatchRuntimeEx
    (do
      let (_cForm, hDecomp) ← proveContractDecomp s
      let prfNegS ← withLocalDeclD `_hS s fun hS => do
        let hC ← mkAppM ``Iff.mp #[hDecomp, hS]
        let hPreAtW ←
          if v.flatHyps.isEmpty then pure (Lean.mkConst ``True.intro)
          else mkAppM ``And.left #[w.proofTerm]
        let hNotConcAtW ←
          if v.flatHyps.isEmpty then pure w.proofTerm
          else mkAppM ``And.right #[w.proofTerm]
        let hConcAtW := mkApp (mkAppN hC w.args) hPreAtW
        mkLambdaFVars #[hS] (mkApp hNotConcAtW hConcAtW)
      let negS := mkApp (mkConst ``Not) s
      if ← verifyInKernel negS prfNegS then
        return some (w.label, w.assignments, wbVals, prfNegS)
      return none)
    (fun _ => pure none)
  return liftedOpt

/-- Try to refute closed universal statement `s` and return `(label, assignments, binderValues, proofTerm : ¬s)` verified in Lean's kernel. -/
def tryRefuteStatementCertDetailed (s : Expr) (point? : Option PointSink := none) :
    TermElabM (Option (String × Array BindingAssignment × Array WitnessBinderVal × Expr)) := do
  let witnessOpt ← forallTelescope s fun fvars body => do
    let v ← buildDecomposedView fvars body
    if v.hasDepProofFVar then
      return none
    let negAtX :=
      if v.flatHyps.isEmpty then
        mkApp (mkConst ``Not) v.concExpr
      else
        mkApp2 (mkConst ``And) v.preExpr (mkApp (mkConst ``Not) v.concExpr)
    let some w ← findSatisfyingWitnessCert v.bindersInOrder negAtX 0 | return none
    let result ← liftWitnessToNegStmt s v w
    if result.isSome then rememberPoint point? w
    return result
  if witnessOpt.isSome then
    return witnessOpt
  let negS := mkApp (mkConst ``Not) s
  if let some (prf, tac) ← tryProveGoalExpr negS .full then
    if ← verifyInKernel negS prf then
      return some (s!"refuted by {tac} (⊢ ¬S)", #[], #[], prf)
  return none

/-- Pass-2 witness-only closed statement refutation (invoked strictly after complete frozen refutation fails). -/
def tryRefuteStatementPass2CertDetailed (s : Expr) (point? : Option PointSink := none) :
    TermElabM (Option (String × Array BindingAssignment × Array WitnessBinderVal × Expr)) := do
  forallTelescope s fun fvars body => do
    let v ← buildDecomposedView fvars body
    if v.hasDepProofFVar then
      return none
    let negAtX :=
      if v.flatHyps.isEmpty then
        mkApp (mkConst ``Not) v.concExpr
      else
        mkApp2 (mkConst ``And) v.preExpr (mkApp (mkConst ``Not) v.concExpr)
    let some w ← findSatisfyingWitnessPass2Cert v.bindersInOrder negAtX 0 | return none
    match ← liftWitnessToNegStmt s v w with
    | some hit => rememberPoint point? w; return some hit
    | none =>
      recordPass2CertLiftFailure
      return none

/-- Pass-2 closed statement refutation with `Level.zero` specialization retry (invoked strictly after frozen flow fails). -/
def tryRefuteStatementPass2WithSpecDetailed (s : Expr) (point? : Option PointSink := none) :
    TermElabM (Option (Expr × Bool × String × Array BindingAssignment × Array WitnessBinderVal × Expr)) := do
  if let some (lbl, assigns, wbVals, prf) ← tryRefuteStatementPass2CertDetailed s point? then
    return some (s, false, lbl, assigns, wbVals, prf)
  if (collectLevelParams {} s).params.isEmpty then
    return none
  let s0 := groundLevelParamsToZero s
  if s0 == s then
    return none
  if let some (lbl, assigns, wbVals, prf) ← tryRefuteStatementPass2CertDetailed s0 point? then
    return some (s0, true, lbl, assigns, wbVals, prf)
  return none

/-- Try to refute closed universal statement `s` and return `(label, assignments, proofTerm : ¬s)` verified in Lean's kernel. -/
def tryRefuteStatementCertStructured (s : Expr) :
    TermElabM (Option (String × Array BindingAssignment × Expr)) := do
  return (← tryRefuteStatementCertDetailed s).map fun (lbl, assigns, _, p) => (lbl, assigns, p)

/-- Try to refute closed universal statement `s` and return `(label, proofTerm : ¬s)` verified in Lean's kernel. -/
def tryRefuteStatementCert (s : Expr) : TermElabM (Option (String × Expr)) := do
  return (← tryRefuteStatementCertStructured s).map fun (lbl, _, p) => (lbl, p)

/--
Unified closed-statement refutation with concrete-level specialization fallback:
attempts `tryRefuteStatementCertDetailed s` directly (`usedSpec = false`), and if unresolved on a
universe-polymorphic `s`, specializes universe parameters via `groundLevelParamsToZero s` (`usedSpec = true`),
returning `(sEff, usedSpec, label, assignments, binderValues, proofTerm : ¬sEff)`.
Only when `enablePass2 = true` and the entire frozen flow fails does it launch Pass-2 (original level, then `Level.zero`).
-/
def tryRefuteStatementWithSpecDetailed (s : Expr) (enablePass2 : Bool := false)
    (point? : Option PointSink := none) :
    TermElabM (Option (Expr × Bool × String × Array BindingAssignment × Array WitnessBinderVal × Expr)) := do
  if let some (lbl, assigns, wbVals, prf) ← tryRefuteStatementCertDetailed s point? then
    return some (s, false, lbl, assigns, wbVals, prf)
  let hasLvlParams := !(collectLevelParams {} s).params.isEmpty
  let s0 := if hasLvlParams then groundLevelParamsToZero s else s
  if hasLvlParams && s0 != s then
    if let some (lbl, assigns, wbVals, prf) ← tryRefuteStatementCertDetailed s0 point? then
      return some (s0, true, lbl, assigns, wbVals, prf)
  if !enablePass2 then
    return none
  tryRefuteStatementPass2WithSpecDetailed s point?

end LeanStatDiff