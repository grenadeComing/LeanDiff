# Modular report examples · compact

A and B follow the input order. The same records appear in all three galleries. Two residual cases use [kernel-checked Lean fixtures](../../tests/fixtures/ResidualReportExamples.lean). Frozen-v2 search emits neither of these residual outcomes. Historical process failures are identified individually.

[Default](examples.md) · [Compact](examples-compact.md) · [Verbose](examples-verbose.md)

## 1. Direct equivalence

Validation suite `valid6`, record `valid_0354`.

~~~~text
Verdict: A ↔ B proved ✓

Relation
  A → B proved ✓
  B → A proved ✓
  A ↔ B has a direct proof ✓

✓ = checked by the Lean kernel.
~~~~

## 2. B is false

Validation suite `valid6`, record `valid_0909`.

~~~~text
Verdict: B is false ✓

Each statement
  B  false — counterexample: `n := 0` ✓

✓ = checked by the Lean kernel.
~~~~

## 3. Both true with different premises

Native CLI. A is `∀ n : ℕ, n > 0 → n + 1 > 0`. B is `∀ n : ℕ, n + 1 > 0`.

~~~~text
Verdict: A and B are both true ✓. Their premises differ ✓

Each statement
  A  true ✓
  B  true ✓

Relation
  B → A proved ✓

Difference
  Premises differ: B covers cases that A excludes ✓
    Witness: `n := 0` satisfies B's premises but not A's.

Residual
  R: `∀ (n : ℕ), 0 < n ↔ True`
  The aligned premises and conclusions are equivalent exactly when R holds ✓
  R is sufficient for A ↔ B ✓
  R is false at `n := 0`, so the aligned premises and conclusions differ ✓

✓ = checked by the Lean kernel.
~~~~

## 4. One direction with a separation witness

Validation suite `valid6`, record `valid_0440`.

~~~~text
Verdict: A → B proved ✓. Their premises differ (all 2 ways of matching the variables) ✓

Relation
  A → B proved ✓

Difference
  Premises differ: A covers cases that B excludes (all 2 ways of matching the variables) ✓
    Witness: `G := Equiv.Perm (Fin 3)`, `x := Equiv.swap (0 : Fin 3) 1`, `g := Equiv.swap (1 : Fin 3) 2` satisfies A's premises but not B's.

✓ = checked by the Lean kernel.
~~~~

## 5. One direction with an open converse

Validation suite `valid6`, record `valid_0117`.

~~~~text
Verdict: A → B proved ✓

Relation
  A → B proved ✓

✓ = checked by the Lean kernel.
~~~~

## 6. Unaligned, both false

Validation suite `valid6`, record `valid_0517`.

~~~~text
Verdict: A and B are both false ✓

Each statement
  A  false — counterexample: `p := 2`, `x := 0` ✓
  B  false — counterexample: `r := 0`, `k := 0`, `p := 2` ✓

Relation
  B → A proved ✓

✓ = checked by the Lean kernel.
~~~~

## 7. Vacuity

Validation suite `valid6`, record `valid_1345`.

~~~~text
Verdict: B is vacuously true ✓

Each statement
  B  vacuously true (its premises cannot hold together) ✓

✓ = checked by the Lean kernel.
~~~~

## 8. Truth derived from an implication (Munkres 23.2)

Validation suite `valid6`, record `valid_2105`.

~~~~text
Verdict: A and B are both true ✓

Each statement
  A  true (derived from an implication) ✓
  B  true ✓

Relation
  B → A proved ✓

Residual
  R: `∀ {X : Type u_1} [inst : TopologicalSpace X] {A : ℕ → Set X}, (∀ (n : ℕ), IsConnected (A n)) → ((∀ (n : ℕ), A n ∩ A (n + 1) ≠ ∅) ↔ ∀ (n : ℕ), ∃ x ∈ A n, x ∈ A (n + 1))`
  The aligned premises and conclusions are equivalent exactly when R holds ✓
  R is sufficient for A ↔ B ✓

✓ = checked by the Lean kernel.
~~~~

## 9. Exact component residual, refuted within the domain

Validation suite `B`, record `orig_vs_ver_147`.

~~~~text
Verdict: The aligned premises and conclusions differ ✓

Difference
  A difference is certified (see Residual) but was not localized to premises or conclusions. ✓

Residual
  R: `∀ (z : Fin 4 → ℂ), (∀ (n : Fin 4), z n ≠ 1) → ((∀ (n : Fin 4), ‖z n‖ < 1) ↔ ∀ (n : Fin 4), ‖z n‖ = 1)`
  The aligned premises and conclusions are equivalent exactly when R holds ✓
  R is sufficient for A ↔ B ✓
  R is false at `z := 0`, so the aligned premises and conclusions differ ✓

✓ = checked by the Lean kernel.
~~~~

## 10. Exact whole-statement residual

Standalone kernel-checked presentation fixture. A is `True` and B is `False`. The fixture supplies a proof of the exact bridge and a refutation of its target. This is the complete Residual section.

~~~~text
Residual
  R: `∀ (n : ℕ), n ≠ 0`
  A and B are equivalent exactly when R holds ✓
  R is false at `n := 0`, so A and B are not equivalent ✓

✓ = checked by the Lean kernel.
~~~~

## 11. Refuted sufficient residual with equal whole statements

Standalone kernel-checked presentation fixture. Both A and B are `True`. The fixture supplies an independent proof of the negation of R. This is the complete Residual section.

~~~~text
Residual
  R: `∀ (n : ℕ), n ≠ 0`
  R is only sufficient for A ↔ B ✓
  R is false at `n := 0`; R being false does not settle A ↔ B ✓

✓ = checked by the Lean kernel.
~~~~

## 12. Off-domain residual

Validation suite `valid6`, record `valid_0422`.

~~~~text
Verdict: Conclusions differ without assuming the premises ✓

Difference
  Conclusions are disjoint on shared premises ✓
  Conclusions differ without assuming the premises ✓
    Witness: `n := 0` makes A's conclusion true and B's false without assuming the premises.

Residual
  R: `∀ (n : ℕ), ¬Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1) ↔ Nat.Prime (10 ^ 10 ^ 10 ^ n + 10 ^ 10 ^ n + 10 ^ n - 1)`
  The aligned premises and conclusions are equivalent exactly when R holds ✓
  R is sufficient for A ↔ B ✓
  R is false at `n := 0` (off-domain, not counted as a refutation) ✓

✓ = checked by the Lean kernel.
~~~~

## 13. Some matchings remain undecided

Validation suite `valid6`, record `valid_0439`.

~~~~text
Verdict: B is false ✓

Each statement
  B  false — counterexample: `p := 2`, `q := 3`, `n := 3` ✓

Difference
  Premises differ under 2 of 6 ways of matching the variables (B covers cases that A excludes); 4 are undecided among the remaining matchings ✓
    Witness: `p := 2`, `q := 3`, `n := 2` satisfies B's premises but not A's.
  Conclusions differ without assuming the premises under 3 of 6 ways of matching the variables; 3 are undecided among the remaining matchings ✓
    Witness: `p := 1`, `q := 2`, `n := 3` makes A's conclusion true and B's false without assuming the premises.
    Witness: `p := 0`, `q := 3`, `n := 2` makes B's conclusion true and A's false without assuming the premises.

✓ = checked by the Lean kernel.
~~~~

## 14. Decomposition fallback

Validation suite `valid6`, record `valid_1147`.

*Empty selection. The renderer returns an empty string.*

## 15. Equivalence with a recorded advisory

Native v2 rerun of FormalRx record `frx_pair_formalrx_2816`. A includes the premise `hn : 0 < n`. B omits it. The report explains that the proof compares the two statements as a whole.

~~~~text
Verdict: A ↔ B proved ✓. Their premises differ ✓

Relation
  A → B proved ✓
  B → A proved ✓
  A ↔ B has a direct proof ✓

Difference
  Premises differ: B covers cases that A excludes ✓
    Witness: `n := 0` satisfies B's premises but not A's.

✓ = checked by the Lean kernel.
~~~~

## 16. A universe-specialized refutation

Validation suite `valid6`, record `valid_0847`.

~~~~text
Verdict: B is false (universe specialization for B) ✓

Each statement
  B  false at the certified universe specialization — counterexample: `α := False` ✓

✓ = checked by the Lean kernel.
~~~~

## 17. An implication with a specialized premise

Validation suite `valid6`, record `valid_1471`.

~~~~text
Verdict: B → A proved with a universe-specialized premise ✓

Relation
  B → A proved with a universe-specialized premise ✓

✓ = checked by the Lean kernel.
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
