# Complete modular report examples

Each block is the complete default rendering of the identified record unless options are shown. The input order defines A and B. The validation examples use frozen-v2 JSON. Native examples use the same search implementation in the report branch.

## 1. Direct equivalence

Validation suite `valid6`, sample `valid_0354`.

```text
Verdict: A ↔ B proved  [kernel-checked]  (found directly; search exhaustion unreported)

Each statement
  A: undecided (none found within budget)  [description, not a proof]
  B: undecided (none found within budget)  [description, not a proof]

Relation
  A → B proved  [kernel-checked]  (found directly; search exhaustion unreported)
  B → A proved  [kernel-checked]  (found directly; search exhaustion unreported)
  A ↔ B proved directly  [kernel-checked]  (found directly; search exhaustion unreported)

Difference
  Matching search: no enumerated matching recorded.  [description, not a proof]
  Aligned component summary: the aligned premises and conclusions are equivalent  [kernel-checked]  (found directly; no enumerated matching recorded)

Residual
  The remaining proposition is `True`.  [description, not a proof]

Structure  [description, not a proof]
  Not applicable: the statements were aligned.
```

## 2. B refuted

Validation suite `valid6`, sample `valid_0909`.

```text
Verdict: B is false  [kernel-checked]  (found directly; search exhaustion unreported)

Each statement
  A: undecided (none found within budget)  [description, not a proof]
  B: false; counterexample: `n := 0`  [kernel-checked]  (found directly; search exhaustion unreported)

Relation
  A → B open (no proof found within budget)  [description, not a proof]
  B → A holds trivially because B is false  [kernel-checked]  (from checked truth values; no further search needed)
  No direct proof of A ↔ B found within budget.  [description, not a proof]

Difference
  Matching search: all matchings checked.  [description, not a proof]
  Matching 1: A `n` ↔ B `n`  [description, not a proof]
  Premises: A → B proved, B → A proved (component search)  [description, not a proof]
  Matching 1: component separation undecided (no proof found within budget)  [description, not a proof]

Residual
  Not applicable: the comparison did not require residual reduction.  [description, not a proof]

Structure  [description, not a proof]
  Not applicable: the statements were aligned.
```

## 3. Both true with different premises

Real `stat-diff compare --json` output.

- A: `∀ n : ℕ, n > 0 → n + 1 > 0`
- B: `∀ n : ℕ, n + 1 > 0`

```text
Verdict: both statements are true  [kernel-checked]  (A found directly, B found directly; search exhaustion unreported)

Each statement
  A: true  [kernel-checked]  (found directly; search exhaustion unreported)
  B: true  [kernel-checked]  (found directly; search exhaustion unreported)

Relation
  A → B holds trivially because both are true  [kernel-checked]  (from checked truth values; no further search needed)
  B → A proved  [kernel-checked]  (found directly; search exhaustion unreported)
  B → A holds trivially because both are true  [kernel-checked]  (from checked truth values; no further search needed)
  No direct proof of A ↔ B found within budget.  [description, not a proof]
  Caution: Both statements hold. The structural layer records a witness for each admissible correspondence.  [description, not a proof]

Difference
  Matching search: all matchings checked.  [description, not a proof]
  Matching 1: A `n` ↔ B `n`  [description, not a proof]
  Matching 1: B has a broader premise domain  [kernel-checked]  (found directly; all matchings checked)
  Premises: A → B proved, B → A disproved (component search)  [description, not a proof]
  Conclusions on shared premises: A → B proved, B → A proved (component search)  [description, not a proof]
  Unconditional conclusions: A → B proved, B → A proved (component search)  [description, not a proof]
  Separation witness (premises): holds in B, fails in A at `n := 0`  [kernel-checked]  (found directly; all matchings checked)
  Matching 1 is refuted  [kernel-checked]  (found directly; all matchings checked)
  Every admissible matching is refuted  [kernel-checked]  (from the checked witnesses for all matchings; all matchings checked)

Residual
  Remaining proposition R: `∀ (n : ℕ), 0 < n ↔ True`  [description, not a proof]
  R is exact for equivalence of the aligned premises and conclusions  [kernel-checked]  (found directly; search exhaustion unreported)
  R is sufficient for A ↔ B  [kernel-checked]  (found directly; search exhaustion unreported)
  R is false at `n := 0` (in-domain)  [kernel-checked]  (found directly; search exhaustion unreported)

Structure  [description, not a proof]
  Not applicable: the statements were aligned.
```

## 4. A proved direction with a separation witness

Validation suite `valid6`, sample `valid_0440`.

```text
Verdict: A → B proved; B → A open  [kernel-checked]  (found directly for A → B; no reverse proof found within budget; search exhaustion unreported)

Each statement
  A: undecided (none found within budget)  [description, not a proof]
  B: undecided (none found within budget)  [description, not a proof]

Relation
  A → B proved  [kernel-checked]  (found directly; search exhaustion unreported)
  B → A open (no proof found within budget)  [description, not a proof]
  No direct proof of A ↔ B found within budget.  [description, not a proof]

Difference
  Matching search: all matchings checked.  [description, not a proof]
  Matching 1: A `G` ↔ B `G`, A `x` ↔ B `x`, A `g` ↔ B `g`  [description, not a proof]
  Matching 1: A has a broader premise domain  [kernel-checked]  (found directly; all matchings checked)
  Premises: A → B disproved, B → A proved (component search)  [description, not a proof]
  Conclusions on shared premises: A → B proved, B → A proved (component search)  [description, not a proof]
  Unconditional conclusions: A → B proved, B → A proved (component search)  [description, not a proof]
  Separation witness (premises): holds in A, fails in B at `G := Equiv.Perm (Fin 3)`, `x := Equiv.swap (0 : Fin 3) 1`, `g := Equiv.swap (1 : Fin 3) 2`  [kernel-checked]  (found directly; all matchings checked)
  Matching 1 is refuted  [kernel-checked]  (found directly; all matchings checked)
  Matching 2: A `G` ↔ B `G`, A `g` ↔ B `x`, A `x` ↔ B `g`  [description, not a proof]
  Premises: A → B disproved, B → A proved (component search)  [description, not a proof]
  Separation witness (premises): holds in A, fails in B at `G := Equiv.Perm (Fin 3)`, `x := Equiv.swap (0 : Fin 3) 1`, `g := Equiv.swap (1 : Fin 3) 2`  [kernel-checked]  (found directly; all matchings checked)
  Matching 2 is refuted  [kernel-checked]  (found directly; all matchings checked)
  Every admissible matching is refuted  [kernel-checked]  (from the checked witnesses for all matchings; all matchings checked)

Residual
  Undecided: reduction produced no smaller certified proposition.  [description, not a proof]

Structure  [description, not a proof]
  Not applicable: the statements were aligned.
```

## 5. A proved direction with no other certificate

Validation suite `valid6`, sample `valid_0117`.

```text
Verdict: A → B proved; B → A open  [kernel-checked]  (found directly for A → B; no reverse proof found within budget; search exhaustion unreported)

Each statement
  A: undecided (none found within budget)  [description, not a proof]
  B: undecided (none found within budget)  [description, not a proof]

Relation
  A → B proved  [kernel-checked]  (found directly; search exhaustion unreported)
  B → A open (no proof found within budget)  [description, not a proof]
  No direct proof of A ↔ B found within budget.  [description, not a proof]

Difference
  Not applicable: the statements could not be aligned (all matchings checked).  [description, not a proof]

Residual
  Not applicable: the statements could not be aligned (all matchings checked).  [description, not a proof]

Structure  [description, not a proof]
  Not aligned: different numbers of variables (A: 0, B: 1). All matchings checked.
  A variables: none
  A instances: none
  A premises: none
  A conclusion: `IsAlgebraic ℚ (Real.cos (π / 180))`
  B variables: `n : ℕ`
  B instances: none
  B premises: none
  B conclusion: `IsAlgebraic ℚ (Real.cos (1 / 180 * π))`
```

## 6. An exact contract residual refuted within the domain

Validation suite `B`, sample `orig_vs_ver_147`.

```text
Verdict: undecided (no whole-statement verdict certified within budget)  [description, not a proof]

Each statement
  A: undecided (none found within budget)  [description, not a proof]
  B: undecided (none found within budget)  [description, not a proof]

Relation
  A → B open (no proof found within budget)  [description, not a proof]
  B → A open (no proof found within budget)  [description, not a proof]
  No direct proof of A ↔ B found within budget.  [description, not a proof]

Difference
  Matching search: all matchings checked.  [description, not a proof]
  Matching 1: A `z` ↔ B `z`  [description, not a proof]
  Conclusions on shared premises: A → B proved, B → A proved (component search)  [description, not a proof]
  Unconditional conclusions: A → B proved, B → A proved (component search)  [description, not a proof]
  Matching 1: component separation undecided (no proof found within budget)  [description, not a proof]

Residual
  Remaining proposition R: `∀ (z : Fin 4 → ℂ), (∀ (n : Fin 4), z n ≠ 1) → ((∀ (n : Fin 4), ‖z n‖ < 1) ↔ ∀ (n : Fin 4), ‖z n‖ = 1)`  [description, not a proof]
  R is exact for equivalence of the aligned premises and conclusions  [kernel-checked]  (found directly; search exhaustion unreported)
  R is sufficient for A ↔ B  [kernel-checked]  (found directly; search exhaustion unreported)
  R is false at `z := 0` (in-domain)  [kernel-checked]  (found directly; search exhaustion unreported)

Structure  [description, not a proof]
  Not applicable: the statements were aligned.
```

## 7. Unaligned statements

Validation suite `valid6`, sample `valid_0517`.

```text
Verdict: both statements are false  [kernel-checked]  (A found directly, B found directly; search exhaustion unreported)

Each statement
  A: false; counterexample: `p := 2`, `x := 0`  [kernel-checked]  (found directly; search exhaustion unreported)
  B: false; counterexample: `r := 0`, `k := 0`, `p := 2`  [kernel-checked]  (found directly; search exhaustion unreported)

Relation
  A → B holds trivially because both are false  [kernel-checked]  (from checked truth values; no further search needed)
  B → A proved  [kernel-checked]  (found directly; search exhaustion unreported)
  B → A holds trivially because both are false  [kernel-checked]  (from checked truth values; no further search needed)
  No direct proof of A ↔ B found within budget.  [description, not a proof]

Difference
  Not applicable: the statements could not be aligned (all matchings checked).  [description, not a proof]

Residual
  Not applicable: the statements could not be aligned (all matchings checked).  [description, not a proof]

Structure  [description, not a proof]
  Not aligned: different numbers of variables (A: 2, B: 3). All matchings checked.
  A variables: `p : ℕ`, `x : ℕ`
  A instances: none
  A premises: `hp : Nat.Prime p`, `hx : p = 2 ^ x + 1`
  A conclusion: `∃ k, p = 2 ^ 2 ^ k + 1`
  B variables: `r : ℕ`, `k : ℕ`, `p : ℕ`
  B instances: none
  B premises: `h : Nat.Prime p`, `p1 : p = 2 ^ r + 1`
  B conclusion: `p = 2 ^ 2 ^ k + 1`
```

## 8. Vacuity

Validation suite `valid6`, sample `valid_1345`.

```text
Verdict: B is vacuously true  [kernel-checked]  (found directly; search exhaustion unreported)

Each statement
  A: undecided (none found within budget)  [description, not a proof]
  B: vacuously true (the premises cannot hold together)  [kernel-checked]  (found directly; search exhaustion unreported)

Relation
  A → B holds trivially because B is true  [kernel-checked]  (from checked truth values; no further search needed)
  B → A open (no proof found within budget)  [description, not a proof]
  No direct proof of A ↔ B found within budget.  [description, not a proof]

Difference
  Not checked: matching was not attempted.  [description, not a proof]

Residual
  Not checked: matching was not attempted.  [description, not a proof]

Structure  [description, not a proof]
  Not aligned: whole-statement analysis returned before matching. Matching was not attempted.
  A variables: `G : Type u_1`, `H : Subgroup G`
  A instances: `inst✝² : Group G`, `inst✝¹ : Fintype G`, `inst✝ : Fintype ↥H`
  A premises: `hG : 2 < Fintype.card G`
  A conclusion: `Fintype.card ↥H ≠ Fintype.card G - 1`
  B variables: `G : Type u_1`, `n : ℕ`
  B instances: `inst✝¹ : Group G`, `inst✝ : Fintype G`
  B premises: `hG : Fintype.card G = n`, `h : Fintype.card G < n - 1`
  B conclusion: `∃ g, g ≠ 1`
```

## 9. Truth obtained by implication (Munkres 23.2)

Validation suite `valid6`, sample `valid_2105`.

```text
Verdict: both statements are true  [kernel-checked]  (A derived from an implication, B found directly; search exhaustion unreported)

Each statement
  A: true  [kernel-checked]  (derived from an implication; no further search needed for this inference)
  B: true  [kernel-checked]  (found directly; search exhaustion unreported)

Relation
  A → B holds trivially because both are true  [kernel-checked]  (from checked truth values; no further search needed)
  B → A proved  [kernel-checked]  (found directly; search exhaustion unreported)
  B → A holds trivially because both are true  [kernel-checked]  (from checked truth values; no further search needed)
  No direct proof of A ↔ B found within budget.  [description, not a proof]

Difference
  Matching search: all matchings checked.  [description, not a proof]
  Matching 1: A `X` ↔ B `X`, A `A` ↔ B `A`  [description, not a proof]
  Premises: A → B proved, B → A undecided (component search)  [description, not a proof]
  Conclusions on shared premises: A → B proved, B → A proved (component search)  [description, not a proof]
  Unconditional conclusions: A → B proved, B → A proved (component search)  [description, not a proof]
  Matching 1: component separation undecided (no proof found within budget)  [description, not a proof]

Residual
  Remaining proposition R: `∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X}, (∀ (n : ℕ), IsConnected (A n)) → ((∀ (n : ℕ), A n ∩ A (n + 1) ≠ ∅) ↔ ∀ (n : ℕ), ∃ x ∈ A n, x ∈ A (n + 1))`  [description, not a proof]
  R is exact for equivalence of the aligned premises and conclusions  [kernel-checked]  (found directly; search exhaustion unreported)
  R is sufficient for A ↔ B  [kernel-checked]  (found directly; search exhaustion unreported)
  Refutation undecided (no proof found within budget).  [description, not a proof]

Structure  [description, not a proof]
  Not applicable: the statements were aligned.
```

## 10. Decomposition fallback

Validation suite `valid6`, sample `valid_1147`.

```text
Verdict: undecided (no whole-statement verdict certified within budget)  [description, not a proof]

Each statement
  A: undecided (none found within budget)  [description, not a proof]
  B: undecided (none found within budget)  [description, not a proof]

Relation
  A → B open (no proof found within budget)  [description, not a proof]
  B → A open (no proof found within budget)  [description, not a proof]
  No direct proof of A ↔ B found within budget.  [description, not a proof]

Difference
  Not applicable: the statements could not be aligned (all matchings checked).  [description, not a proof]
  B: decomposition did not pass kernel checking.  [description, not a proof]

Residual
  Not applicable: the statements could not be aligned (all matchings checked).  [description, not a proof]

Structure  [description, not a proof]
  Not aligned: a variable type or conclusion depends on a premise proof. All matchings checked.
  A variables: `F : Type u_1`
  A instances: `inst✝¹ : Field F`, `inst✝ : Fintype F`
  A premises: `hF : Fintype.card F = 7`
  A conclusion: `Irreducible (Polynomial.X ^ 2 + 1)`
  B variables: `p : ℕ`
  B instances: none
  B premises: `inst✝ : Nat.Prime p`, `hp : p ≠ 2`
  B conclusion: `Irreducible (Polynomial.X ^ 2 + 1)` (depends on `inst✝`)
  B: decomposition did not pass kernel checking.  [description, not a proof]
```

## 11. An omitted premise and an equivalence advisory

FormalRx sample `frx_pair_formalrx_2816`, rerun with v2. A includes the premise `hn : 0 < n` and B omits it. The notice below is the one actually emitted by v2. The presence of the clause edit was checked against the two inputs.

```text
Verdict: A ↔ B proved  [kernel-checked]  (found directly; search exhaustion unreported)

Each statement
  A: undecided (none found within budget)  [description, not a proof]
  B: undecided (none found within budget)  [description, not a proof]

Relation
  A → B proved  [kernel-checked]  (found directly; search exhaustion unreported)
  B → A proved  [kernel-checked]  (found directly; search exhaustion unreported)
  A ↔ B proved directly  [kernel-checked]  (found directly; search exhaustion unreported)
  Caution: The equivalence certificate compares the closed propositions.  [description, not a proof]

Difference
  Matching search: all matchings checked.  [description, not a proof]
  Matching 1: A `n` ↔ B `n`  [description, not a proof]
  Matching 1: B has a broader premise domain  [kernel-checked]  (found directly; all matchings checked)
  Premises: A → B proved, B → A disproved (component search)  [description, not a proof]
  Conclusions on shared premises: A → B proved, B → A proved (component search)  [description, not a proof]
  Unconditional conclusions: A → B proved, B → A proved (component search)  [description, not a proof]
  Separation witness (premises): holds in B, fails in A at `n := 0`  [kernel-checked]  (found directly; all matchings checked)
  Matching 1 is refuted  [kernel-checked]  (found directly; all matchings checked)
  Every admissible matching is refuted  [kernel-checked]  (from the checked witnesses for all matchings; all matchings checked)

Residual
  The remaining proposition is `True`.  [description, not a proof]

Structure  [description, not a proof]
  Not applicable: the statements were aligned.
```

## 12. Off-domain residual witness

Validation suite `valid6`, sample `valid_0422`.

```text
Verdict: undecided (no whole-statement verdict certified within budget)  [description, not a proof]

Each statement
  A: undecided (none found within budget)  [description, not a proof]
  B: undecided (none found within budget)  [description, not a proof]

Relation
  A → B open (no proof found within budget)  [description, not a proof]
  B → A open (no proof found within budget)  [description, not a proof]
  No direct proof of A ↔ B found within budget.  [description, not a proof]

Difference
  Matching search: all matchings checked.  [description, not a proof]
  Matching 1: A `n` ↔ B `n`  [description, not a proof]
  Matching 1: the conclusions are disjoint on shared premises  [kernel-checked]  (found directly; all matchings checked)
  Premises: A → B proved, B → A proved (component search)  [description, not a proof]
  Unconditional conclusions: A → B disproved, B → A undecided (component search)  [description, not a proof]
  Separation witness (unconditional conclusion): holds in A, fails in B at `n := 0`  [kernel-checked]  (found directly; all matchings checked)

Residual
  Remaining proposition R: `∀ (n : ℕ), ¬Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1) ↔ Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1)`  [description, not a proof]
  R is exact for equivalence of the aligned premises and conclusions  [kernel-checked]  (found directly; search exhaustion unreported)
  R is sufficient for A ↔ B  [kernel-checked]  (found directly; search exhaustion unreported)
  R is false at `n := 0` (off-domain, not counted as a refutation)  [kernel-checked]  (found directly; search exhaustion unreported)

Structure  [description, not a proof]
  Not applicable: the statements were aligned.
```

## 13. Universe specialization

Validation suite `valid6`, sample `valid_0847`.

```text
Verdict: B is false (universe-specialized evidence for B)  [kernel-checked]  (found directly; search exhaustion unreported)

Each statement
  A: undecided (none found within budget)  [description, not a proof]
  B: false at the certified universe specialization; counterexample: `α := False`  [kernel-checked]  (found directly; search exhaustion unreported)

Relation
  A → B open (no proof found within budget)  [description, not a proof]
  B → A holds trivially because B is false as a statement about universal validity (universe-specialized evidence for B)  [kernel-checked]  (from checked truth values; no further search needed)
  No direct proof of A ↔ B found within budget.  [description, not a proof]

Difference
  Not applicable: the statements could not be aligned (all matchings checked).  [description, not a proof]

Residual
  Not applicable: the statements could not be aligned (all matchings checked).  [description, not a proof]

Structure  [description, not a proof]
  Not aligned: different numbers of variables (A: 2, B: 1). All matchings checked.
  A variables: `X : Type u_1`, `x : X`
  A instances: `inst✝¹ : MetricSpace X`, `inst✝ : ConnectedSpace X`
  A premises: `hx : ∃ y, x ≠ y`
  A conclusion: `¬Countable ↑Set.univ`
  B variables: `α : Sort u_1`
  B instances: none
  B premises: none
  B conclusion: `Uncountable α`
```

## 14. A specialized implication and specialized equivalence

Validation suite `valid6`, sample `valid_1471`.

```text
Verdict: B → A proved; A → B open  [kernel-checked]  (found directly for B → A (universe-specialized premise); no reverse proof found within budget; search exhaustion unreported)

Each statement
  A: undecided (none found within budget)  [description, not a proof]
  B: undecided (none found within budget)  [description, not a proof]

Relation
  A → B open (no proof found within budget)  [description, not a proof]
  B → A proved with a universe-specialized premise  [kernel-checked]  (found directly; search exhaustion unreported)
  No direct proof of A ↔ B at general universes found within budget.  [description, not a proof]
  A ↔ B proved at a universe specialization  [kernel-checked]  (found directly; search exhaustion unreported)

Difference
  Matching search: all matchings checked.  [description, not a proof]
  Matching 1: A `α` ↔ B `X`, A `β` ↔ B `Y`, A `f` ↔ B `f`, A `x` ↔ B `E`  [description, not a proof]
  Premises: A → B proved, B → A proved (component search)  [description, not a proof]
  Conclusions on shared premises: A → B proved, B → A proved (component search)  [description, not a proof]
  Unconditional conclusions: A → B proved, B → A proved (component search)  [description, not a proof]
  Matching 1: component separation undecided (no proof found within budget)  [description, not a proof]

Residual
  Undecided: reduction produced no smaller certified proposition.  [description, not a proof]

Structure  [description, not a proof]
  Not applicable: the statements were aligned.
```

## 15. Compilation failure

Validation suite `valid6`, sample `valid_0051`.

```text
Input: B failed to compile; no result available.  [description, not a proof]
```

## 16. Environment skipped

Validation suite `valid6`, sample `valid_0540`.

```text
Input: the environment for A could not be prepared; no result available.  [description, not a proof]
```

## 17. Watchdog timeout

Historical runtime-status record `Imo1983P3-4`, status `WATCHDOG_TIMEOUT_35M`. This example exercises failure reporting; it does not assert a new v2 crash or timeout.

```text
Input: comparison timed out; no result available.  [description, not a proof]
```

## 18. Worker exit with a signal

Historical runtime-status record `Imo1978P5-1`, status `CRASH_RC_-9`. This example exercises failure reporting; it does not assert a new v2 crash or timeout.

```text
Input: comparison process exited unexpectedly; no result available.  [description, not a proof]
```

## 19. Supervised process crash

Historical runtime-status record `frx_pair_formalrx_0833`, status `PROCESS_CRASHED`. This example exercises failure reporting; it does not assert a new v2 crash or timeout.

```text
Input: comparison process exited unexpectedly; no result available.  [description, not a proof]
```

## 20. Verdict in isolation

Same B-suite record `orig_vs_ver_147`.

```text
Verdict: undecided (no whole-statement verdict certified within budget)  [description, not a proof]
```

## 21. Truth and relation in isolation

Same B-suite record `orig_vs_ver_147`.

```text
Each statement
  A: undecided (none found within budget)  [description, not a proof]
  B: undecided (none found within budget)  [description, not a proof]

Relation
  A → B open (no proof found within budget)  [description, not a proof]
  B → A open (no proof found within budget)  [description, not a proof]
  No direct proof of A ↔ B found within budget.  [description, not a proof]
```

## 22. Residual in isolation

Same B-suite record `orig_vs_ver_147`.

```text
Residual
  Remaining proposition R: `∀ (z : Fin 4 → ℂ), (∀ (n : Fin 4), z n ≠ 1) → ((∀ (n : Fin 4), ‖z n‖ < 1) ↔ ∀ (n : Fin 4), ‖z n‖ = 1)`  [description, not a proof]
  R is exact for equivalence of the aligned premises and conclusions  [kernel-checked]  (found directly; search exhaustion unreported)
  R is sufficient for A ↔ B  [kernel-checked]  (found directly; search exhaustion unreported)
  R is false at `z := 0` (in-domain)  [kernel-checked]  (found directly; search exhaustion unreported)
```

## 23. All selected sections, omit_empty=False

Same B-suite record `orig_vs_ver_147`.

```text
Verdict: undecided (no whole-statement verdict certified within budget)  [description, not a proof]

Each statement
  A: undecided (none found within budget)  [description, not a proof]
  B: undecided (none found within budget)  [description, not a proof]

Relation
  A → B open (no proof found within budget)  [description, not a proof]
  B → A open (no proof found within budget)  [description, not a proof]
  No direct proof of A ↔ B found within budget.  [description, not a proof]

Difference
  Matching search: all matchings checked.  [description, not a proof]
  Matching 1: A `z` ↔ B `z`  [description, not a proof]
  Conclusions on shared premises: A → B proved, B → A proved (component search)  [description, not a proof]
  Unconditional conclusions: A → B proved, B → A proved (component search)  [description, not a proof]
  Matching 1: component separation undecided (no proof found within budget)  [description, not a proof]

Residual
  Remaining proposition R: `∀ (z : Fin 4 → ℂ), (∀ (n : Fin 4), z n ≠ 1) → ((∀ (n : Fin 4), ‖z n‖ < 1) ↔ ∀ (n : Fin 4), ‖z n‖ = 1)`  [description, not a proof]
  R is exact for equivalence of the aligned premises and conclusions  [kernel-checked]  (found directly; search exhaustion unreported)
  R is sufficient for A ↔ B  [kernel-checked]  (found directly; search exhaustion unreported)
  R is false at `z := 0` (in-domain)  [kernel-checked]  (found directly; search exhaustion unreported)

Structure  [description, not a proof]
  Not applicable: the statements were aligned.
```

## 24. All selected sections, omit_empty=True

Same B-suite record `orig_vs_ver_147`.

```text
Residual
  Remaining proposition R: `∀ (z : Fin 4 → ℂ), (∀ (n : Fin 4), z n ≠ 1) → ((∀ (n : Fin 4), ‖z n‖ < 1) ↔ ∀ (n : Fin 4), ‖z n‖ = 1)`  [description, not a proof]
  R is exact for equivalence of the aligned premises and conclusions  [kernel-checked]  (found directly; search exhaustion unreported)
  R is sufficient for A ↔ B  [kernel-checked]  (found directly; search exhaustion unreported)
  R is false at `z := 0` (in-domain)  [kernel-checked]  (found directly; search exhaustion unreported)
```
