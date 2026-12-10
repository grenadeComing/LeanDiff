# Modular report examples · default

A and B follow the input order. The same records appear in all three galleries. Two residual cases use [kernel-checked Lean fixtures](../../tests/fixtures/ResidualReportExamples.lean). Frozen-v2 search emits neither of these residual outcomes. Historical process failures are identified individually.

[Default](examples.md) · [Compact](examples-compact.md) · [Verbose](examples-verbose.md)

## 1. Direct equivalence

Validation suite `valid6`, record `valid_0354`.

~~~~text
Verdict: A ↔ B proved ✓

Each statement
  A  undecided (none found within budget)
  B  undecided (none found within budget)

Relation
  A → B proved ✓
  B → A proved ✓
  A ↔ B has a direct proof ✓

Difference
  No separate premise or conclusion comparison was recorded.

Residual
  Not applicable: equivalence is already established.

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 2. B is false

Validation suite `valid6`, record `valid_0909`.

~~~~text
Verdict: B is false ✓

Each statement
  A  undecided (none found within budget)
  B  false — counterexample: `n := 0` ✓

Relation
  A → B open.
  B → A holds trivially because B is false.
  No direct proof of A ↔ B was found.

Difference
  Premises: no difference found.
  Conclusions: no difference found.

Residual
  Not applicable: no residual was required.

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 3. Both true with different premises

Native CLI. A is `∀ n : ℕ, n > 0 → n + 1 > 0`. B is `∀ n : ℕ, n + 1 > 0`.

~~~~text
Verdict: A and B are both true ✓. Their premises differ ✓

Each statement
  A  true ✓
  B  true ✓

Relation
  A ↔ B holds trivially because both are true.
  B → A proved ✓
  No direct proof of A ↔ B was found.
  Caution: Both statements are true. An example shows a difference for every way of matching their variables.

Difference
  Premises differ: B covers cases that A excludes ✓
    Witness: `n := 0` satisfies B's premises but not A's.
  Conclusions: no difference found.

Residual
  R: `∀ (n : ℕ), 0 < n ↔ True`
  The aligned premises and conclusions are equivalent exactly when R holds ✓
  R is sufficient for A ↔ B ✓
  R is false at `n := 0`, so the aligned premises and conclusions differ ✓

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 4. One direction with a separation witness

Validation suite `valid6`, record `valid_0440`.

~~~~text
Verdict: A → B proved ✓, B → A open. Their premises differ (all 2 ways of matching the variables) ✓

Each statement
  A  undecided (none found within budget)
  B  undecided (none found within budget)

Relation
  A → B proved ✓
  B → A open.
  No direct proof of A ↔ B was found.

Difference
  Premises differ: A covers cases that B excludes (all 2 ways of matching the variables) ✓
    Witness: `G := Equiv.Perm (Fin 3)`, `x := Equiv.swap (0 : Fin 3) 1`, `g := Equiv.swap (1 : Fin 3) 2` satisfies A's premises but not B's.
  Conclusions: no difference found.

Residual
  No smaller certified residual was found.

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 5. One direction with an open converse

Validation suite `valid6`, record `valid_0117`.

~~~~text
Verdict: A → B proved ✓, B → A open. A and B could not be aligned

Each statement
  A  undecided (none found within budget)
  B  undecided (none found within budget)

Relation
  A → B proved ✓
  B → A open.
  No direct proof of A ↔ B was found.

Difference
  Not applicable: the statements could not be aligned.

Residual
  Not applicable: the statements could not be aligned.

Structure
  Not aligned: different numbers of variables (A: 0, B: 1). All matchings were checked.
  Variables
    A: none
    B: `n : ℕ`
  Instances
    A: none
    B: none
  Premises
    A: none
    B: none
  Conclusion
    A: `IsAlgebraic ℚ (Real.cos (π / 180))`
    B: `IsAlgebraic ℚ (Real.cos (1 / 180 * π))`

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 6. Unaligned, both false

Validation suite `valid6`, record `valid_0517`.

~~~~text
Verdict: A and B are both false ✓. A and B could not be aligned

Each statement
  A  false — counterexample: `p := 2`, `x := 0` ✓
  B  false — counterexample: `r := 0`, `k := 0`, `p := 2` ✓

Relation
  A ↔ B holds trivially because both are false.
  B → A proved ✓
  No direct proof of A ↔ B was found.

Difference
  Not applicable: the statements could not be aligned.

Residual
  Not applicable: the statements could not be aligned.

Structure
  Not aligned: different numbers of variables (A: 2, B: 3). All matchings were checked.
  Variables
    A: `p : ℕ`, `x : ℕ`
    B: `r : ℕ`, `k : ℕ`, `p : ℕ`
  Instances
    A: none
    B: none
  Premises
    A: `hp : Nat.Prime p`, `hx : p = 2 ^ x + 1`
    B: `h : Nat.Prime p`, `p1 : p = 2 ^ r + 1`
  Conclusion
    A: `∃ k, p = 2 ^ 2 ^ k + 1`
    B: `p = 2 ^ 2 ^ k + 1`

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 7. Vacuity

Validation suite `valid6`, record `valid_1345`.

~~~~text
Verdict: B is vacuously true ✓. Matching was not attempted

Each statement
  A  undecided (none found within budget)
  B  vacuously true (its premises cannot hold together) ✓

Relation
  A → B holds trivially because B is true.
  B → A open.
  No direct proof of A ↔ B was found.

Difference
  Not checked: matching was not attempted.

Residual
  Not checked: matching was not attempted.

Structure
  Not aligned: whole-statement analysis returned before matching was attempted.
  Variables
    A: `G : Type u_1`, `H : Subgroup G`
    B: `G : Type u_1`, `n : ℕ`
  Instances
    A: `inst✝² : Group G`, `inst✝¹ : Fintype G`, `inst✝ : Fintype ↥H`
    B: `inst✝¹ : Group G`, `inst✝ : Fintype G`
  Premises
    A: `hG : 2 < Fintype.card G`
    B: `hG : Fintype.card G = n`, `h : Fintype.card G < n - 1`
  Conclusion
    A: `Fintype.card ↥H ≠ Fintype.card G - 1`
    B: `∃ g, g ≠ 1`

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 8. Truth derived from an implication (Munkres 23.2)

Validation suite `valid6`, record `valid_2105`.

~~~~text
Verdict: A and B are both true ✓

Each statement
  A  true (derived from an implication) ✓
  B  true ✓

Relation
  A ↔ B holds trivially because both are true.
  B → A proved ✓
  No direct proof of A ↔ B was found.

Difference
  Premises: no difference found.
  Conclusions: no difference found.

Residual
  R: `∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X}, (∀ (n : ℕ), IsConnected (A n)) → ((∀ (n : ℕ), A n ∩ A (n + 1) ≠ ∅) ↔ ∀ (n : ℕ), ∃ x ∈ A n, x ∈ A (n + 1))`
  The aligned premises and conclusions are equivalent exactly when R holds ✓
  R is sufficient for A ↔ B ✓
  R is open.

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 9. Exact component residual, refuted within the domain

Validation suite `B`, record `orig_vs_ver_147`.

~~~~text
Verdict: Undecided as whole statements. The aligned premises and conclusions differ ✓

Each statement
  A  undecided (none found within budget)
  B  undecided (none found within budget)

Relation
  A → B open.
  B → A open.
  No direct proof of A ↔ B was found.

Difference
  A difference is certified (see Residual) but was not localized to premises or conclusions. ✓

Residual
  R: `∀ (z : Fin 4 → ℂ), (∀ (n : Fin 4), z n ≠ 1) → ((∀ (n : Fin 4), ‖z n‖ < 1) ↔ ∀ (n : Fin 4), ‖z n‖ = 1)`
  The aligned premises and conclusions are equivalent exactly when R holds ✓
  R is sufficient for A ↔ B ✓
  R is false at `z := 0`, so the aligned premises and conclusions differ ✓

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 10. Exact whole-statement residual

Standalone kernel-checked presentation fixture. A is `True` and B is `False`. The fixture supplies a proof of the exact bridge and a refutation of its target. This is the complete Residual section.

~~~~text
Residual
  R: `∀ (n : ℕ), n ≠ 0`
  A and B are equivalent exactly when R holds ✓
  R is false at `n := 0`, so A and B are not equivalent ✓

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 11. Refuted sufficient residual with equal whole statements

Standalone kernel-checked presentation fixture. Both A and B are `True`. The fixture supplies an independent proof of the negation of R. This is the complete Residual section.

~~~~text
Residual
  R: `∀ (n : ℕ), n ≠ 0`
  R is only sufficient for A ↔ B ✓
  R is false at `n := 0`; R being false does not settle A ↔ B ✓

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 12. Off-domain residual

Validation suite `valid6`, record `valid_0422`.

~~~~text
Verdict: Undecided as whole statements. Conclusions differ without assuming the premises ✓

Each statement
  A  undecided (none found within budget)
  B  undecided (none found within budget)

Relation
  A → B open.
  B → A open.
  No direct proof of A ↔ B was found.

Difference
  Premises: no difference found.
  Conclusions are disjoint on shared premises ✓
  Conclusions differ without assuming the premises ✓
    Witness: `n := 0` makes A's conclusion true and B's false without assuming the premises.

Residual
  R: `∀ (n : ℕ), ¬Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1) ↔ Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1)`
  The aligned premises and conclusions are equivalent exactly when R holds ✓
  R is sufficient for A ↔ B ✓
  R is false at `n := 0` (off-domain, not counted as a refutation) ✓

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 13. Some matchings remain undecided

Validation suite `valid6`, record `valid_0439`.

~~~~text
Verdict: B is false ✓

Each statement
  A  undecided (none found within budget)
  B  false — counterexample: `p := 2`, `q := 3`, `n := 3` ✓

Relation
  A → B open.
  B → A holds trivially because B is false.
  No direct proof of A ↔ B was found.

Difference
  Premises differ under 2 of 6 ways of matching the variables (B covers cases that A excludes); 4 are undecided among the remaining matchings ✓
    Witness: `p := 2`, `q := 3`, `n := 2` satisfies B's premises but not A's.
  Conclusions differ without assuming the premises under 3 of 6 ways of matching the variables; 3 are undecided among the remaining matchings ✓
    Witness: `p := 1`, `q := 2`, `n := 3` makes A's conclusion true and B's false without assuming the premises.
    Witness: `p := 0`, `q := 3`, `n := 2` makes B's conclusion true and A's false without assuming the premises.
  Counts are per finding. Each matching is counted once per line.

Residual
  Not applicable: no residual was required.

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 14. Decomposition fallback

Validation suite `valid6`, record `valid_1147`.

~~~~text
Verdict: Undecided as whole statements. A and B could not be aligned

Each statement
  A  undecided (none found within budget)
  B  undecided (none found within budget)

Relation
  A → B open.
  B → A open.
  No direct proof of A ↔ B was found.

Difference
  Not applicable: the statements could not be aligned.
  Decomposition did not pass kernel checking for B.

Residual
  Not applicable: the statements could not be aligned.

Structure
  Not aligned: a variable type or conclusion depends on a premise proof. All matchings were checked.
  Variables
    A: `F : Type u_1`
    B: `p : ℕ`
  Instances
    A: `inst✝¹ : Field F`, `inst✝ : Fintype F`
    B: none
  Premises
    A: `hF : Fintype.card F = 7`
    B: `inst✝ : Nat.Prime p`, `hp : p ≠ 2`
  Conclusion
    A: `Irreducible (Polynomial.X ^ 2 + 1)`
    B: `Irreducible (Polynomial.X ^ 2 + 1)` (depends on `inst✝`)
  Decomposition did not pass kernel checking for B.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 15. Equivalence with a recorded advisory

Native v2 rerun of FormalRx record `frx_pair_formalrx_2816`. A includes the premise `hn : 0 < n`. B omits it. The report explains that the proof compares the two statements as a whole.

~~~~text
Verdict: A ↔ B proved ✓. Their premises differ ✓

Each statement
  A  undecided (none found within budget)
  B  undecided (none found within budget)

Relation
  A → B proved ✓
  B → A proved ✓
  A ↔ B has a direct proof ✓
  Caution: The proof compares A and B as whole statements.

Difference
  Premises differ: B covers cases that A excludes ✓
    Witness: `n := 0` satisfies B's premises but not A's.
  Conclusions: no difference found.

Residual
  Not applicable: equivalence is already established.

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 16. A universe-specialized refutation

Validation suite `valid6`, record `valid_0847`.

~~~~text
Verdict: B is false (universe specialization for B) ✓. A and B could not be aligned

Each statement
  A  undecided (none found within budget)
  B  false at the certified universe specialization — counterexample: `α := False` ✓

Relation
  A → B open.
  B → A holds trivially because B is false at the certified universe specialization.
  No direct proof of A ↔ B was found.

Difference
  Not applicable: the statements could not be aligned.

Residual
  Not applicable: the statements could not be aligned.

Structure
  Not aligned: different numbers of variables (A: 2, B: 1). All matchings were checked.
  Variables
    A: `X : Type u_1`, `x : X`
    B: `α : Sort u_1`
  Instances
    A: `inst✝¹ : MetricSpace X`, `inst✝ : ConnectedSpace X`
    B: none
  Premises
    A: `hx : ∃ y, x ≠ y`
    B: none
  Conclusion
    A: `¬Countable ↑Set.univ`
    B: `Uncountable α`

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 17. An implication with a specialized premise

Validation suite `valid6`, record `valid_1471`.

~~~~text
Verdict: B → A proved with a universe-specialized premise ✓, A → B open

Each statement
  A  undecided (none found within budget)
  B  undecided (none found within budget)

Relation
  A → B open.
  B → A proved with a universe-specialized premise ✓
  No direct proof of A ↔ B at general universes was found.
  A universe-specialized equivalence certificate is recorded separately.

Difference
  Premises: no difference found.
  Conclusions: no difference found.

Residual
  No smaller certified residual was found.

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

## 18. Compilation failure

Validation suite `valid6`, record `valid_0051`.

~~~~text
Input: B failed to compile; no result available.
~~~~

## 19. Environment skipped

Validation suite `valid6`, record `valid_0540`.

~~~~text
Input: the environment for A could not be prepared; no result available.
~~~~

## 20. Watchdog timeout

Archived runtime status `WATCHDOG_TIMEOUT_35M` in `Imo1983P3-4`. These compatibility examples use historical failure records.

~~~~text
Input: comparison timed out; no result available.
~~~~

## 21. Worker exit with a signal

Archived runtime status `CRASH_RC_-9` in `Imo1978P5-1`. These compatibility examples use historical failure records.

~~~~text
Input: comparison process exited unexpectedly; no result available.
~~~~

## 22. Supervised process crash

Archived runtime status `PROCESS_CRASHED` in `frx_pair_formalrx_0833`. These compatibility examples use historical failure records.

~~~~text
Input: comparison process exited unexpectedly; no result available.
~~~~

## Independent module selections

Each rendering below uses the same B-suite sample `orig_vs_ver_147`.

### Verdict

~~~~text
Verdict: Undecided as whole statements. The aligned premises and conclusions differ ✓

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

### Truth and relation

~~~~text
Each statement
  A  undecided (none found within budget)
  B  undecided (none found within budget)

Relation
  A → B open.
  B → A open.
  No direct proof of A ↔ B was found.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

### Residual

~~~~text
Residual
  R: `∀ (z : Fin 4 → ℂ), (∀ (n : Fin 4), z n ≠ 1) → ((∀ (n : Fin 4), ‖z n‖ < 1) ↔ ∀ (n : Fin 4), ‖z n‖ = 1)`
  The aligned premises and conclusions are equivalent exactly when R holds ✓
  R is sufficient for A ↔ B ✓
  R is false at `z := 0`, so the aligned premises and conclusions differ ✓

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

### All sections, omit_empty=False

~~~~text
Verdict: Undecided as whole statements. The aligned premises and conclusions differ ✓

Each statement
  A  undecided (none found within budget)
  B  undecided (none found within budget)

Relation
  A → B open.
  B → A open.
  No direct proof of A ↔ B was found.

Difference
  A difference is certified (see Residual) but was not localized to premises or conclusions. ✓

Residual
  R: `∀ (z : Fin 4 → ℂ), (∀ (n : Fin 4), z n ≠ 1) → ((∀ (n : Fin 4), ‖z n‖ < 1) ↔ ∀ (n : Fin 4), ‖z n‖ = 1)`
  The aligned premises and conclusions are equivalent exactly when R holds ✓
  R is sufficient for A ↔ B ✓
  R is false at `z := 0`, so the aligned premises and conclusions differ ✓

Structure
  Not applicable: the statements were aligned.

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~

### All sections, omit_empty=True

~~~~text
Verdict: Undecided as whole statements. The aligned premises and conclusions differ ✓

Difference
  A difference is certified (see Residual) but was not localized to premises or conclusions. ✓

Residual
  R: `∀ (z : Fin 4 → ℂ), (∀ (n : Fin 4), z n ≠ 1) → ((∀ (n : Fin 4), ‖z n‖ < 1) ↔ ∀ (n : Fin 4), ‖z n‖ = 1)`
  The aligned premises and conclusions are equivalent exactly when R holds ✓
  R is sufficient for A ↔ B ✓
  R is false at `z := 0`, so the aligned premises and conclusions differ ✓

✓ = checked by the Lean kernel. Lines without ✓ are descriptions or open questions.
~~~~
