import LeanStatDiff.Residual.Exact
open Lean Meta Elab Term LeanStatDiff
namespace ExactTests
set_option Elab.async false
set_option maxHeartbeats 100000000

def unitTree := ∀ p q : Prop, ((True ↔ p) ↔ (False ↔ q))
def unitBinder := ∃ n : ℕ, (True ↔ n > 0) ∧ (n = 2 ↔ True)
def direct := ∀ (a : ℝ) (u : ℕ → ℝ), u 0 = a → u 1 > u 2
def function := ∀ (f : ℕ → ℕ) (m : ℕ), (∀ k, f k = k + m) → 0 < m
def predicate := ∀ (f : ℕ → Prop) (m : ℕ), (∀ k, 0 < k + m ↔ f k) → 0 < m
def cyclic := ∀ n : ℕ, n = n+1 → False
def partialDef := ∀ f : ℕ → ℕ, (∀ k, k > 0 → f k = 1) → False
def dependent := ∀ (n : ℕ) (x : Fin n), n = 0 → x = x
def emptyGuard := ∀ (n : ℕ), n < 0 → False
def scalar := ∀ (a : ℕ → ℕ) (p : ℕ), a 0 = 1 ∧ Nat.Prime p ∧ p ≤ 13 → a 1 = 2
def shadow := ∀ (f : ℝ → ℝ) (x : ℝ), 1 < x ∧ x < 3 → ((∀ x, f x > 0) ↔ ∀ x, f x > 1)
def rat := ∀ x : ℚ, 0 < x → False
def complex := ∀ x : ℂ, x = 0 → False
def primeOdd := ∀ p : ℕ, Nat.Prime p ∧ Odd p → False
def centered := ∀ θ : ℝ, θ ∈ Set.Ioo (-Real.pi/2) (Real.pi/2) → False
def arc := ∀ θ : ℝ, θ ∈ Set.Ioo 0 (Real.pi/2) → False
def irr := ∀ x : ℝ, Irrational x → False
def ball := ∀ z : ℂ, z ∈ Metric.ball 0 ((Real.sqrt 5 - 1)/2) → False
def coupled := ∀ x y : ℕ, y = x → x > 0
def useGuard := ∀ y : ℕ, y = 3 → y = 2
def empty := ∀ _x : Empty, False
def eq1 := ∀ (y a b : ℕ), a > 1 → (y = a ↔ y = b)
def eq2 := ∀ (a b y : ℕ), (y = a ↔ b = y)
def eq3 := ∀ (a b y : ℕ), (a = y ↔ y = b)
def eq4 := ∀ (a b y : ℕ), (a = y ↔ b = y)
def eqBad := ∀ y : ℕ, y = 0 → (y = 1 ↔ y = 2)
def eqType := ∀ (y : ℕ) (_ : Fin y), y = 1 ↔ y = 2
def share1 := ∀ a b c : Prop, ((c ↔ a) ↔ (c ↔ b))
def share2 := ∀ a b c : Prop, ((a ↔ c) ↔ (c ↔ b))
def share3 := ∀ a b c : Prop, ((c ↔ a) ↔ (b ↔ c))
def share4 := ∀ a b c : Prop, ((a ↔ c) ↔ (b ↔ c))
def shareContext := ∀ a b c d : Prop, (c ↔ d) → ((c ↔ a) ↔ (b ↔ d))
def known := ∀ a b : Prop, a → (a ↔ b)
def redundant := ∀ a b : Prop, a ∧ a → b
def unrelated := ∀ a b c : Prop, a → (b ↔ c)

run_elab do
  for (flag,tests) in #[("G2",#[``unitTree,``unitBinder]),
                         ("G3",#[``direct,``function,``predicate]),
                         ("G4",#[``scalar,``shadow,``rat,``complex,``primeOdd,``centered,``arc,``irr,``ball]),
                         ("EQ",#[``eq1,``eq2,``eq3,``eq4]),
                         ("SHARED",#[``share1,``share2,``share3,``share4,``shareContext]),
                         ("G5",#[``known,``redundant])] do
    for name in tests do
      let some goal := (← getConstInfo name).value? true | throwError "test missing"
      let st ← IO.mkRef ({} : GenerationStats)
      let x ← Exact.refineExact {rules := #[flag], stats := some st} goal
      let some axs ← verifyInKernelWithAxioms (mkIffExpr goal x.goal) x.proof | throwError "unsafe {name}"
      logInfo m!"{name} {repr x.ops} {x.goal} {axs}"
      if x.ops.isEmpty then logError m!"miss {name} rejected={(← st.get).exactRejected}"
  for (flag,tests) in #[("G3",#[``cyclic,``partialDef,``dependent,``useGuard]),
                         ("G4",#[``emptyGuard,``coupled,``empty]),
                         ("EQ",#[``eqBad,``eqType]),("G5",#[``unrelated])] do
    for name in tests do
      let some goal := (← getConstInfo name).value? true | throwError "test missing"
      let x ← Exact.refineExact {rules := #[flag]} goal
      unless x.ops.isEmpty && x.goal == goal do logError m!"unsafe eligibility {name}"
  logInfo "EXACT_CASES_DONE"
end ExactTests
