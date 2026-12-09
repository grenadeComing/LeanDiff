import Lean
import LeanStatDiff.MathlibEnv
import LeanStatDiff.Cert
import LeanStatDiff.EnvIndex
import LeanStatDiff.Decompose

namespace LeanStatDiff

open Lean Meta Elab Tactic Term

inductive ProveProfile where
  | fast
  | full
  deriving Repr, BEq, DecidableEq, Inhabited

initialize librarySearchWarmedRef : IO.Ref Bool ← IO.mkRef false

/-- Fixed heartbeat budget for gated `exact?` library search, applied uniformly after one-time DiscrTree warmup. -/
def exactSearchFixedHeartbeats : Nat := 12000 * 1000

private partial def inlineNewConsts (initEnv curEnv : Environment)
    (cache : IO.Ref (Std.HashMap Name Expr)) (depth : Nat) (e : Expr) : MetaM Expr := do
  if depth == 0 then return e
  Core.transform e (pre := fun sub => do
    match sub with
    | .const c lvls =>
      if initEnv.contains c then
        return .done sub
      match curEnv.find? c with
      | some (.thmInfo tv) =>
        let body ← match (← cache.get).get? c with
          | some b => pure b
          | none =>
            let b ← inlineNewConsts initEnv curEnv cache (depth - 1) tv.value
            cache.modify (·.insert c b)
            pure b
        return .done (body.instantiateLevelParams tv.levelParams lvls)
      | some (.defnInfo dv) =>
        let body ← match (← cache.get).get? c with
          | some b => pure b
          | none =>
            let b ← inlineNewConsts initEnv curEnv cache (depth - 1) dv.value
            cache.modify (·.insert c b)
            pure b
        return .done (body.instantiateLevelParams dv.levelParams lvls)
      | _ => return .done sub
    | _ => return .continue)

private inductive BoundedGroundNat where
  | val (n : Nat)
  | overflow
  deriving BEq, Repr

/--
Evaluate closed ground natural/integer arithmetic magnitudes with saturation at `cap`,
never invoking `Nat.pow` so arbitrary power towers cannot trigger C++ `lean_nat_pow` panics.
Returns `none` if `e` is not a closed ground integer/natural expression.
-/
private partial def evalBoundedGroundNat? (e : Expr) (cap : Nat := 65536) : Option BoundedGroundNat :=
  let ofVal (n : Nat) : BoundedGroundNat := if n <= cap then .val n else .overflow
  let addB (x y : BoundedGroundNat) : BoundedGroundNat :=
    match x, y with
    | .val a, .val b => ofVal (a + b)
    | _, _ => .overflow
  let mulB (x y : BoundedGroundNat) : BoundedGroundNat :=
    match x, y with
    | .val 0, _ => .val 0
    | _, .val 0 => .val 0
    | .val a, .val b => ofVal (a * b)
    | _, _ => .overflow
  let powB (base exp : BoundedGroundNat) : BoundedGroundNat :=
    match exp with
    | .val 0 => .val 1
    | .overflow =>
      match base with
      | .val 0 => .val 0
      | .val 1 => .val 1
      | _ => .overflow
    | .val k =>
      match base with
      | .val 0 => .val 0
      | .val 1 => .val 1
      | .overflow => .overflow
      | .val b => Id.run do
        let mut acc := 1
        for _ in [0:k] do
          acc := acc * b
          if acc > cap then
            return .overflow
        return .val acc
  match e with
  | .lit (.natVal n) => some (ofVal n)
  | .mdata _ b => evalBoundedGroundNat? b cap
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.getArg! 1 with
      | .lit (.natVal n) => some (ofVal n)
      | _ => none
    else if e.isAppOfArity ``Nat.succ 1 then
      (evalBoundedGroundNat? (e.getArg! 0) cap).map (addB · (.val 1))
    else if e.isAppOfArity ``Int.ofNat 1 || e.isAppOfArity ``Int.negOfNat 1 then
      evalBoundedGroundNat? (e.getArg! 0) cap
    else if e.isAppOfArity ``Int.negSucc 1 then
      (evalBoundedGroundNat? (e.getArg! 0) cap).map (addB · (.val 1))
    else if e.isAppOfArity ``Nat.cast 3 || e.isAppOfArity ``Int.cast 3 then
      evalBoundedGroundNat? (e.getArg! 2) cap
    else if e.isAppOfArity ``Neg.neg 3 then
      evalBoundedGroundNat? (e.getArg! 2) cap
    else if e.isAppOfArity ``HAdd.hAdd 6 then do
      let a ← evalBoundedGroundNat? (e.getArg! 4) cap
      let b ← evalBoundedGroundNat? (e.getArg! 5) cap
      some (addB a b)
    else if e.isAppOfArity ``Nat.add 2 || e.isAppOfArity ``Int.add 2 then do
      let a ← evalBoundedGroundNat? (e.getArg! 0) cap
      let b ← evalBoundedGroundNat? (e.getArg! 1) cap
      some (addB a b)
    else if e.isAppOfArity ``HMul.hMul 6 then do
      let a ← evalBoundedGroundNat? (e.getArg! 4) cap
      let b ← evalBoundedGroundNat? (e.getArg! 5) cap
      some (mulB a b)
    else if e.isAppOfArity ``Nat.mul 2 || e.isAppOfArity ``Int.mul 2 then do
      let a ← evalBoundedGroundNat? (e.getArg! 0) cap
      let b ← evalBoundedGroundNat? (e.getArg! 1) cap
      some (mulB a b)
    else if e.isAppOfArity ``HSub.hSub 6 then do
      let a ← evalBoundedGroundNat? (e.getArg! 4) cap
      let b ← evalBoundedGroundNat? (e.getArg! 5) cap
      match a, b with
      | .val va, .val vb => some (ofVal (va - vb))
      | _, _ => some .overflow
    else if e.isAppOfArity ``Nat.sub 2 then do
      let a ← evalBoundedGroundNat? (e.getArg! 0) cap
      let b ← evalBoundedGroundNat? (e.getArg! 1) cap
      match a, b with
      | .val va, .val vb => some (ofVal (va - vb))
      | _, _ => some .overflow
    else if e.isAppOfArity ``HPow.hPow 6 then do
      let a ← evalBoundedGroundNat? (e.getArg! 4) cap
      let b ← evalBoundedGroundNat? (e.getArg! 5) cap
      some (powB a b)
    else if e.isAppOfArity ``Nat.pow 2 || e.isAppOfArity ``Int.pow 2 then do
      let a ← evalBoundedGroundNat? (e.getArg! 0) cap
      let b ← evalBoundedGroundNat? (e.getArg! 1) cap
      some (powB a b)
    else
      none

/--
True if `e` contains any `HPow.hPow` / `Nat.pow` / `Int.pow` subterm whose exponent evaluates
to a closed ground integer exceeding `maxExp` (`256`, Lean's default `exponentiation.threshold`).
-/
partial def hasUnsafeGroundPow (e : Expr) (maxExp : Nat := 256) : Bool :=
  let expExceeds (exp : Expr) : Bool :=
    match evalBoundedGroundNat? exp 65536 with
    | some .overflow => true
    | some (.val k) => k > maxExp
    | none => false
  let selfHit :=
    if e.isAppOfArity ``HPow.hPow 6 then expExceeds (e.getArg! 5)
    else if e.isAppOfArity ``Nat.pow 2 || e.isAppOfArity ``Int.pow 2 then expExceeds (e.getArg! 1)
    else false
  if selfHit then true
  else
    match e with
    | .app f a         => hasUnsafeGroundPow f maxExp || hasUnsafeGroundPow a maxExp
    | .lam _ d b _     => hasUnsafeGroundPow d maxExp || hasUnsafeGroundPow b maxExp
    | .forallE _ d b _ => hasUnsafeGroundPow d maxExp || hasUnsafeGroundPow b maxExp
    | .letE _ t v b _  => hasUnsafeGroundPow t maxExp || hasUnsafeGroundPow v maxExp || hasUnsafeGroundPow b maxExp
    | .mdata _ b       => hasUnsafeGroundPow b maxExp
    | .proj _ _ s      => hasUnsafeGroundPow s maxExp
    | _                => false

/--
Safe drop-in `omega` wrapper that aborts cleanly with a normal `Exception` before `Omega.Frontend`
can invoke C++ `lean_nat_pow` (`SIGABRT`) on ground exponents exceeding `exponentiation.threshold` (`256`).
-/
elab "safe_omega" : tactic => do
  withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    if hasUnsafeGroundPow target then
      throwError "safe_omega: ground exponent exceeds threshold 256"
    for decl in ← getLCtx do
      if !decl.isImplementationDetail then
        let ty ← instantiateMVars decl.type
        if hasUnsafeGroundPow ty then
          throwError "safe_omega: hypothesis ground exponent exceeds threshold 256"
        if let some val := decl.value? then
          let v ← instantiateMVars val
          if hasUnsafeGroundPow v then
            throwError "safe_omega: let-value ground exponent exceeds threshold 256"
  evalTactic (← `(tactic| omega))

/-- Run a `TacticM` action on `goalType` in isolation and return its verified self-contained proof term if solved. -/
def tryProveWithActionExpr (goalType : Expr) (act : TacticM Unit) (maxHb : Nat := 100000 * 1000) :
    TermElabM (Option Expr) :=
  withoutModifyingState do
    let initEnv ← getEnv
    let initMsgs ← Core.getMessageLog
    Core.resetMessageLog
    let runInCtx : TermElabM (Option Expr) :=
      tryCatchRuntimeEx
        (withCurrHeartbeats do
          withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := maxHb }) do
            let mvar ← mkFreshExprSyntheticOpaqueMVar goalType
            let unsolved ← Lean.Elab.Tactic.run mvar.mvarId! act
            let msgs ← Core.getMessageLog
            if !unsolved.isEmpty || msgs.hasErrors then
              return none
            let curEnv ← getEnv
            let prf0 ← instantiateMVars mvar
            let prf ←
              if prf0.getUsedConstants.any (!initEnv.contains ·) then
                let cache ← IO.mkRef {}
                inlineNewConsts initEnv curEnv cache 16 prf0
              else
                pure prf0
            if ← verifySubgoalProof goalType prf then
              return some prf
            return none)
        (fun _ => return none)
    let res ←
      if !goalType.hasFVar then
        withLCtx {} {} runInCtx
      else
        runInCtx
    Core.setMessageLog initMsgs
    return res

/-- Run a single tactic syntax on `goalType` in isolation and return its verified proof term. -/
def tryProveWithTacticExpr (goalType : Expr) (tacStx : Syntax) (maxHb : Nat := 100000 * 1000) :
    TermElabM (Option Expr) :=
  tryProveWithActionExpr goalType (evalTactic tacStx) maxHb

/--
Kernel-computability check: skips open goals or noncomputable `Real`/`Complex` propositions immediately,
and otherwise tests `(tactic| decide)` on `P` (`some (true, prf)`) or `¬P` (`some (false, prfNot)`).
-/
def tryKernelDecideExpr (goalType : Expr) : TermElabM (Option (Bool × Expr)) := do
  if goalType.hasFVar || goalType.hasExprMVar || goalType.hasLooseBVars then
    return none
  let used := goalType.getUsedConstants
  if used.any (fun c => c == ``Real || c == ``Complex) then
    return none
  let decInst ← withoutModifyingState do
    tryCatchRuntimeEx
      (withCurrHeartbeats do
        withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 8000 * 1000 }) do
          trySynthInstance (mkApp (mkConst ``Decidable) goalType))
      (fun _ => return .none)
  match decInst with
  | .some _ =>
    if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| decide)) (12000 * 1000) then
      return some (true, prf)
    if let some prfNot ← tryProveWithTacticExpr (mkApp (mkConst ``Not) goalType) (← `(tactic| decide)) (12000 * 1000) then
      return some (false, prfNot)
    return none
  | _ => return none

/-- Structurally destructure local `And` and `Exists` hypotheses via `MVarId.cases` without `MessageLog` errors. -/
partial def destructLogicalHypsMeta (fuel : Nat := 24) : TacticM Unit := do
  if fuel == 0 then return
  let didSplit ← withMainContext do
    for decl in ← getLCtx do
      if !decl.isImplementationDetail then
        let ty ← instantiateMVars decl.type
        if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2 then
          let g ← getMainGoal
          let subgoals ← g.cases decl.fvarId
          replaceMainGoal (subgoals.map (·.mvarId)).toList
          return true
    return false
  if didSplit then
    destructLogicalHypsMeta (fuel - 1)

private def isLogicalHeadName (head : Name) : Bool :=
  head == ``Eq || head == ``Ne || head == ``Not || head == ``And || head == ``Or ||
  head == ``Iff || head == ``Exists || head == ``True || head == ``False ||
  head == ``LT.lt || head == ``LE.le || head == ``GT.gt || head == ``GE.ge

private def hasNonLogicalHypMeta : TacticM Bool :=
  withMainContext do
    for decl in ← getLCtx do
      if !decl.isImplementationDetail then
        let ty ← instantiateMVars decl.type
        if ← tryCatchRuntimeEx (isProp ty) (fun _ => pure false) then
          if let .const head _ := ty.getAppFn then
            if !isLogicalHeadName head then
              return true
    return false

private def shouldRunExactSearch (goalType : Expr) : MetaM Bool :=
  forallTelescope goalType fun _ body => do
    let b ← instantiateMVars body
    if b.isConstOf ``False || b.isAppOfArity ``And 2 || b.isAppOfArity ``Not 1 then
      return false
    return true

/-- One-time warmup of Mathlib's `exact?` DiscrTree cache so row 0 of any shard never pays cold-index build inside its fixed budget. -/
def warmupExactSearch : TermElabM Unit := do
  if ← librarySearchWarmedRef.get then
    return ()
  let warmed ← withoutModifyingState do
    tryCatchRuntimeEx
      (do
        let goal ← withLocalDeclD `_n (mkConst ``Nat) fun n => do
          let lhs ← mkAppM ``HAdd.hAdd #[mkNatLit 0, n]
          let eq ← mkEq lhs n
          mkForallFVars #[n] eq
        let result ← tryProveWithActionExpr goal (do
            evalTactic (← `(tactic| intro _n))
            evalTactic (← `(tactic| exact?)))
          (100000 * 1000)
        pure result.isSome)
      (fun _ => pure false)
  if warmed then librarySearchWarmedRef.set true

/--
Pure, zero-hardcoding proof-producing solver cascade.
- Tier 0: `decide` (computable closed props), `rfl`, `infer_instance`, `tauto`
- Tier 1: Built-in generic arithmetic/algebra solvers (`omega`, `push_neg+omega`, `ring`, `group`, `abel`, `positivity`, `linarith`, `nlinarith`, bare `norm_num`)
- Tier 2 (`.full` only, gated on demand): dynamic `getEqnsFor?` (`env_delta_simp`), forward-rule saturation (`env_forward_saturate`), bare `simp_all`/`aesop`/`grind`, and gated `exact?` (`env_exact_search`).
-/
def tryProveGoalExpr (goalType : Expr) (profile : ProveProfile := .full) :
    TermElabM (Option (Expr × String)) := do
  -- Closed-goal computable / fast normalization path
  if !goalType.hasFVar then
    match ← tryKernelDecideExpr goalType with
    | some (true, prf) => return some (prf, "decide")
    | some (false, _) => return none
    | none => pure ()
    if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| (try dsimp only at *); norm_num; done)) (20000 * 1000) then
      return some (prf, "norm_num")
    if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| (try dsimp only at *); simp; done)) (15000 * 1000) then
      return some (prf, "simp")

  -- Tier 0: Pure kernel / propositional tautology
  if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| rfl)) (8000 * 1000) then
    return some (prf, "rfl")
  if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| intros; infer_instance)) (12000 * 1000) then
    return some (prf, "infer_instance")
  if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| intros; tauto)) (12000 * 1000) then
    return some (prf, "tauto")

  -- Tier 1: Pure built-in arithmetic & algebraic decision procedures
  if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| safe_omega)) (25000 * 1000) then
    return some (prf, "omega")
  let pushNegTacs : Array Syntax := #[
    (← `(tactic| push_neg; intro x; exact ⟨x, by safe_omega⟩)),
    (← `(tactic| push_neg; intro x; exact ⟨x + 1, by safe_omega⟩)),
    (← `(tactic| push_neg; intro x; exact ⟨0, by safe_omega⟩)),
    (← `(tactic| push_neg; intro x; exact ⟨1, by safe_omega⟩))
  ]
  for tacStx in pushNegTacs do
    if let some prf ← tryProveWithTacticExpr goalType tacStx (8000 * 1000) then
      return some (prf, "push_neg+omega")
  if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| intros; ring)) (25000 * 1000) then
    return some (prf, "ring")
  if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| intros; group)) (25000 * 1000) then
    return some (prf, "group")
  if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| intros; abel)) (20000 * 1000) then
    return some (prf, "abel")
  if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| intros; positivity)) (20000 * 1000) then
    return some (prf, "positivity")
  if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| intros; linarith)) (25000 * 1000) then
    return some (prf, "linarith")
  if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| intros; nlinarith)) (25000 * 1000) then
    return some (prf, "nlinarith")
  if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| (try dsimp only at *); intros; norm_num; done)) (20000 * 1000) then
    return some (prf, "norm_num")

  if profile == .fast then
    return none

  -- Tier 2 (on-demand only): dynamic `getEqnsFor?` unfolding (`env_delta_simp`)
  let dynEqns ← collectDefEqnNames goalType
  if !dynEqns.isEmpty then
    let unfoldLemmas : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ← dynEqns.mapM fun n => do
      let id := mkIdent n
      `(Lean.Parser.Tactic.simpLemma| $id:ident)
    let deltaSimpTac : Syntax ←
      `(tactic| intros; simp only [$unfoldLemmas,*] at *; first | rfl | (norm_num; done) | safe_omega | linarith | ring | tauto | aesop)
    if let some prf ← tryProveWithTacticExpr goalType deltaSimpTac (25000 * 1000) then
      return some (prf, "env_delta_simp")

  -- Tier 2 (gated): Environment forward-projection saturation (`env_forward_saturate`)
  if let some prf ← tryProveWithActionExpr goalType (do
      evalTactic (← `(tactic| repeat intro))
      destructLogicalHypsMeta
      if !(← hasNonLogicalHypMeta) then
        throwError "no non-logical hypotheses for forward saturation"
      let g ← getMainGoal
      let g' ← saturateForwardFacts g
      replaceMainGoal [g']
      if !dynEqns.isEmpty then
        let unfoldLemmas : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ← dynEqns.mapM fun n => do
          let id := mkIdent n
          `(Lean.Parser.Tactic.simpLemma| $id:ident)
        let _ ← tryTactic (evalTactic (← `(tactic| simp only [$unfoldLemmas,*] at *)))
      destructLogicalHypsMeta
      evalTactic (← `(tactic| first | assumption | safe_omega | linarith | tauto | fun_prop | simp_all | (refine ⟨?_, ?_⟩ <;> first | assumption | safe_omega | linarith | fun_prop))))
      (30000 * 1000) then
    return some (prf, "env_forward_saturate")

  -- Tier 2: Bare general-purpose automation (no hardcoded hints, no custom grind lemma lists!)
  if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| simp_all)) (20000 * 1000) then
    return some (prf, "simp_all")
  if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| aesop)) (25000 * 1000) then
    return some (prf, "aesop")
  if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| grind)) (25000 * 1000) then
    return some (prf, "grind")

  -- Tier 2 (gated): `DiscrTree` library search (`exact?`), skipping False/And/Not goals
  if ← shouldRunExactSearch goalType then
    warmupExactSearch
    let prfOpt ← tryProveWithActionExpr goalType (do
        evalTactic (← `(tactic| repeat intro))
        destructLogicalHypsMeta
        evalTactic (← `(tactic| exact?)))
      exactSearchFixedHeartbeats
    if let some prf := prfOpt then
      return some (prf, "env_exact_search")

  return none

/-- Legacy `Bool` wrapper over `tryProveGoalExpr`. -/
def tryProveGoal (goalType : Expr) (profile : ProveProfile := .full) : TermElabM (Option String) := do
  return (← tryProveGoalExpr goalType profile).map (·.2)

private partial def withCtxPropDecls {α : Type} (ctxHyps : Array Expr) (idx : Nat)
    (acc : Array Expr) (act : Array Expr → TermElabM α) : TermElabM α := do
  if idx >= ctxHyps.size then
    act acc
  else
    withLocalDeclD (Name.mkSimple s!"_ctx{idx}") ctxHyps[idx]! fun h =>
      withCtxPropDecls ctxHyps (idx + 1) (acc.push h) act

/-- Flatten top-level `Or` disjuncts. -/
partial def flattenOr (p : Expr) : Array Expr :=
  if p.isAppOfArity ``Or 2 then
    flattenOr (p.getArg! 0) ++ flattenOr (p.getArg! 1)
  else if p.isConstOf ``False then
    #[]
  else
    #[p]

/-- Bounded `isDefEq` that safely aborts if kernel unfolding exceeds heartbeat budget. -/
def safeDefEq (a b : Expr) : MetaM Bool :=
  withoutModifyingState do
    tryCatchRuntimeEx
      (withCurrHeartbeats do
        withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 15000 * 1000 }) do
          isDefEq a b)
      (fun _ => return false)

/--
Check structural/algebraic isomorphism between two expressions WITHOUT proving arbitrary truths.
Handles `isDefEq`, symmetry of `=` / `↔` / `≠`, commutativity/associativity of `∧` / `∨`,
and commutativity of `+` / `*` (only when `AddCommMagma` / `CommMagma` synthesizes).
-/
partial def checkStructuralIso (e1 e2 : Expr) (depth : Nat := 0) : MetaM Bool := do
  if depth > 14 then
    return ← safeDefEq e1 e2
  if ← safeDefEq e1 e2 then
    return true
  if e1.isAppOfArity ``Eq 3 && e2.isAppOfArity ``Eq 3 then
    let tyOk ← safeDefEq (e1.getArg! 0) (e2.getArg! 0)
    if tyOk then
      let a1 := e1.getArg! 1; let b1 := e1.getArg! 2
      let a2 := e2.getArg! 1; let b2 := e2.getArg! 2
      if (← checkStructuralIso a1 a2 (depth + 1)) && (← checkStructuralIso b1 b2 (depth + 1)) then
        return true
      if (← checkStructuralIso a1 b2 (depth + 1)) && (← checkStructuralIso b1 a2 (depth + 1)) then
        return true
  if e1.isAppOfArity ``Iff 2 && e2.isAppOfArity ``Iff 2 then
    let a1 := e1.getArg! 0; let b1 := e1.getArg! 1
    let a2 := e2.getArg! 0; let b2 := e2.getArg! 1
    if (← checkStructuralIso a1 a2 (depth + 1)) && (← checkStructuralIso b1 b2 (depth + 1)) then
      return true
    if (← checkStructuralIso a1 b2 (depth + 1)) && (← checkStructuralIso b1 a2 (depth + 1)) then
      return true
  let normNe (e : Expr) : Expr :=
    if e.isAppOfArity ``Ne 3 then
      mkApp (mkConst ``Not) (mkApp3 (mkConst ``Eq e.getAppFn.constLevels!) (e.getArg! 0) (e.getArg! 1) (e.getArg! 2))
    else e
  let n1 := normNe e1
  let n2 := normNe e2
  if n1.isAppOfArity ``Not 1 && n2.isAppOfArity ``Not 1 then
    return ← checkStructuralIso (n1.getArg! 0) (n2.getArg! 0) (depth + 1)
  if e1.isAppOfArity ``And 2 || e2.isAppOfArity ``And 2 then
    let cs1 := flattenAnd e1
    let cs2 := flattenAnd e2
    if cs1.size > 1 && cs1.size == cs2.size then
      let mut used : Array Bool := Array.replicate cs2.size false
      let mut allMatched := true
      for c1 in cs1 do
        let mut found := false
        for j in [0:cs2.size] do
          if !used[j]! && !found then
            if ← checkStructuralIso c1 cs2[j]! (depth + 1) then
              used := used.set! j true
              found := true
        if !found then allMatched := false
      if allMatched then return true
  if e1.isAppOfArity ``Or 2 || e2.isAppOfArity ``Or 2 then
    let ds1 := flattenOr e1
    let ds2 := flattenOr e2
    if ds1.size > 1 && ds1.size == ds2.size then
      let mut used : Array Bool := Array.replicate ds2.size false
      let mut allMatched := true
      for d1 in ds1 do
        let mut found := false
        for j in [0:ds2.size] do
          if !used[j]! && !found then
            if ← checkStructuralIso d1 ds2[j]! (depth + 1) then
              used := used.set! j true
              found := true
        if !found then allMatched := false
      if allMatched then return true
  if e1.isAppOfArity ``HAdd.hAdd 6 && e2.isAppOfArity ``HAdd.hAdd 6 then
    let alpha := e1.getArg! 0
    let instOk ← safeDefEq (e1.getArg! 3) (e2.getArg! 3)
    if instOk then
      let a1 := e1.getArg! 4; let b1 := e1.getArg! 5
      let a2 := e2.getArg! 4; let b2 := e2.getArg! 5
      if (← checkStructuralIso a1 a2 (depth + 1)) && (← checkStructuralIso b1 b2 (depth + 1)) then
        return true
      let u ← getDecLevel alpha
      let commCls := mkApp (mkConst ``AddCommMagma [u]) alpha
      if let .some _ ← withoutModifyingState (trySynthInstance commCls) then
        if (← checkStructuralIso a1 b2 (depth + 1)) && (← checkStructuralIso b1 a2 (depth + 1)) then
          return true
  if e1.isAppOfArity ``HMul.hMul 6 && e2.isAppOfArity ``HMul.hMul 6 then
    let alpha := e1.getArg! 0
    let instOk ← safeDefEq (e1.getArg! 3) (e2.getArg! 3)
    if instOk then
      let a1 := e1.getArg! 4; let b1 := e1.getArg! 5
      let a2 := e2.getArg! 4; let b2 := e2.getArg! 5
      if (← checkStructuralIso a1 a2 (depth + 1)) && (← checkStructuralIso b1 b2 (depth + 1)) then
        return true
      let u ← getDecLevel alpha
      let commCls := mkApp (mkConst ``CommMagma [u]) alpha
      if let .some _ ← withoutModifyingState (trySynthInstance commCls) then
        if (← checkStructuralIso a1 b2 (depth + 1)) && (← checkStructuralIso b1 a2 (depth + 1)) then
          return true
  if e1.isAppOfArity ``Exists 2 && e2.isAppOfArity ``Exists 2 then
    if ← safeDefEq (e1.getArg! 0) (e2.getArg! 0) then
      return ← withLocalDeclD `x (e1.getArg! 0) fun x => do
        let p1 := (e1.getArg! 1).beta #[x]
        let p2 := (e2.getArg! 1).beta #[x]
        checkStructuralIso p1 p2 (depth + 1)
  return false

/--
Anti-collapse relevant implication prover:
Attempts to prove `∀ vars, ctxHyps → (hSrc : src) → dst`, rejecting trivial `→ True` bypasses
where `dst` already holds independently of `hSrc` (unless `src` and `dst` are structurally isomorphic).
-/
def tryProveRelevantImp (vars : Array Expr) (ctxHyps : Array Expr) (src dst : Expr)
    (profile : ProveProfile := .full) : TermElabM (Option (Expr × String)) := do
  let iso ← checkStructuralIso src dst
  withCtxPropDecls ctxHyps 0 #[] fun ctxFVars => do
    let noSrcGoal ← mkForallFVars (vars ++ ctxFVars) dst
    if !iso then
      if (← tryProveGoalExpr noSrcGoal .fast).isSome then
        return none
    withLocalDeclD `_hSrc src fun hSrc => do
      let fullGoal ← mkForallFVars (vars ++ ctxFVars.push hSrc) dst
      match ← tryProveGoalExpr fullGoal profile with
      | none => return none
      | some (prf, tac) =>
        if !iso then
          let applied := mkAppN prf (vars ++ ctxFVars.push hSrc)
          if !(← checkProofUsesHyp applied hSrc.fvarId!) then
            return none
          if profile == .full then
            if (← tryProveGoalExpr noSrcGoal .full).isSome then
              return none
        return some (prf, tac)

end LeanStatDiff