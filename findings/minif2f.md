# miniF2F Audit & Cross-Fork Tracker

- **Upstream repositories:**
  - `yangky11/miniF2F-lean4`: audited at [`6306b5f`](https://github.com/yangky11/miniF2F-lean4/tree/6306b5f); cross-checked below against HEAD [`5746b7d6`](https://github.com/yangky11/miniF2F-lean4/tree/5746b7d6) (2026-12-11)
  - `roozbeh-mohit/miniF2F_v2`: `miniF2F-v2s` at [`905eca84`](https://github.com/roozbeh-mohit/miniF2F_v2/blob/905eca84f37cf38a49ec54f0f03e7bf99b510168/datasets/miniF2F_v2s.jsonl)
- **v3.0 findings.** LeanDiff on Lean and Mathlib 4.36.0 flagged [11 statements in v2s](catalog.jsonl#L438-L448) and [six at `6306b5f`](catalog.jsonl#L449-L454). The newly flagged case is [`mathd_numbertheory_200`](repros/minif2f_v2s_mathd_numbertheory_200.lean).
- **Earlier comparison.** The [14 cross-fork differences](archive/v2.0/catalog.jsonl#L295-L308) belong to a separate v2.0 comparison. The single-statement counts above exclude them.

---

## Upstream Reporting Tracker

The status entries below reflect the December 2026 audit. The links identify community fixes and independent reviews.

| Target repo | Item / group | Upstream status | Reference |
| :--- | :--- | :--- | :--- |
| `yangky11/miniF2F-lean4` | `aime_1988_p3` (`0 < x` → `1 < x`) | `reported` (2026-12-11; matches `miniF2F-v2s`) | [PR #35](https://github.com/yangky11/miniF2F-lean4/pull/35) · [repro + proof of fix](repros/minif2f_aime_1988_p3.lean) |
| `yangky11/miniF2F-lean4` | `mathd_algebra_289` (`ℕ` subtraction vacuity → `ℤ`) | `known_in_external_audit` (still on `5746b7d6`; documented by Anchor, revised in `miniF2F-v2s`) | [`jonwashburn/anchor`](https://github.com/jonwashburn/anchor) |
| `yangky11/miniF2F-lean4` | `algebra_ineq_nto1onlt2m1on`, `amc12a_2020_p10` (2) | `fixed_by_others_in_upstream_pr` (merged 2026-03-25) | [PR #33](https://github.com/yangky11/miniF2F-lean4/pull/33) (`5746b7d6`) |
| `yangky11/miniF2F-lean4` | `mathd_algebra_208`, `mathd_algebra_275` (2) | `pending_external_pr` (opened 2026-12-05) | [PR #34](https://github.com/yangky11/miniF2F-lean4/pull/34) |
| `roozbeh-mohit/miniF2F_v2` | The 10 `miniF2F-v2s` findings in the v2.0 catalog | `confirmed_in_external_manual_audit` (community audit + open PR) | [Issue #2](https://github.com/roozbeh-mohit/miniF2F_v2/issues/2) · [PR #4](https://github.com/roozbeh-mohit/miniF2F_v2/pull/4) · [`minif2f-v2-audit`](https://github.com/ibrahimmian36/minif2f-v2-audit) |

---

<a id="yangky11"></a>
## 1. `yangky11/miniF2F-lean4` Single-Statement Findings (6)

At `6306b5f`, LeanDiff checked 486 of 488 statements. Both tools checked 472. Upstream status was checked against `5746b7d6` on December 11, 2026.

| Problem ID (upstream file) | Verdict | LeanDiff evidence | Status at `5746b7d6` | Reference |
| :--- | :--- | :--- | :--- | :--- |
| [`aime_1988_p3`](https://github.com/yangky11/miniF2F-lean4/blob/5746b7d6/MiniF2F/Valid/aime_1988_p3.lean) | `FALSIFIED` | `x := (1 : ℝ)` | **PR opened (2026-12-11)** (`0 < x` admits `x = 1`, giving `0 = 27`; `miniF2F-v2s` uses `1 < x`) | [PR #35](https://github.com/yangky11/miniF2F-lean4/pull/35) · [repro](repros/minif2f_aime_1988_p3.lean) |
| [`mathd_algebra_289`](https://github.com/yangky11/miniF2F-lean4/blob/5746b7d6/MiniF2F/Test/mathd_algebra_289.lean) | `VACUOUS` | `env_forward_saturate` | **Unfixed at `5746b7d6`** (`ℕ` truncated subtraction makes premises unsatisfiable; `miniF2F-v2s` uses `ℤ`) | [`jonwashburn/anchor`](https://github.com/jonwashburn/anchor) |
| [`mathd_algebra_208`](https://github.com/yangky11/miniF2F-lean4/blob/5746b7d6/MiniF2F/Test/mathd_algebra_208.lean) | `FALSIFIED` | kernel-checked proof of `¬S` (closed proposition) | Pending external PR (`1/3 = 0` in `ℕ`) | [PR #34](https://github.com/yangky11/miniF2F-lean4/pull/34) |
| [`mathd_algebra_275`](https://github.com/yangky11/miniF2F-lean4/blob/5746b7d6/MiniF2F/Test/mathd_algebra_275.lean) | `VACUOUS` | `norm_num` | Pending external PR (`1/4 = 0` in `ℕ`) | [PR #34](https://github.com/yangky11/miniF2F-lean4/pull/34) |
| [`algebra_ineq_nto1onlt2m1on`](https://github.com/yangky11/miniF2F-lean4/blob/6306b5f/MiniF2F/Test/algebra_ineq_nto1onlt2m1on.lean) | `FALSIFIED` | `n := 1` | **Fixed upstream** (merged 2026-03-25) | [PR #33](https://github.com/yangky11/miniF2F-lean4/pull/33) |
| [`amc12a_2020_p10`](https://github.com/yangky11/miniF2F-lean4/blob/6306b5f/MiniF2F/Test/amc12a_2020_p10.lean) | `FALSIFIED` | `n := 1` | **Fixed upstream** (merged 2026-03-25) | [PR #33](https://github.com/yangky11/miniF2F-lean4/pull/33) |

---

<a id="v2s"></a>
## 2. `miniF2F-v2s` single-statement findings (11)

At [`905eca84`](https://github.com/roozbeh-mohit/miniF2F_v2/blob/905eca84f37cf38a49ec54f0f03e7bf99b510168/datasets/miniF2F_v2s.jsonl), LeanDiff checked 484 of 488 statements. Both tools checked 471.

In `mathd_numbertheory_200`, the constant zero function satisfies periodicity with period zero and both required equalities at `x = 0`, but the conclusion requires `x = 7`. [Run the counterexample in Lean](repros/minif2f_v2s_mathd_numbertheory_200.lean).

The [independent audit](https://github.com/ibrahimmian36/minif2f-v2-audit) and [Issue #2](https://github.com/roozbeh-mohit/miniF2F_v2/issues/2) cover the ten previously cataloged cases. Their status does not extend to the new finding.

| Problem ID | Split (`v2s`) | Verdict | LeanDiff evidence |
| :--- | :--- | :--- | :--- |
| `algebra_ineq_nto1onlt2m1on` | `valid` | `FALSIFIED` | `n := 1` |
| `imo_1959_p1` | `valid` | `FALSIFIED` | `n := 0` |
| `mathd_algebra_275` | `valid` | `VACUOUS` | `norm_num` |
| `mathd_algebra_398` | `valid` | `FALSIFIED` | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ), x := (0 : ℝ)` |
| `numbertheory_notequiv2i2jasqbsqdiv8` | `valid` | `FALSIFIED` | `a := (0 : ℤ), b := (0 : ℤ)` |
| `aime_1988_p4` | `test` | `FALSIFIED` | `S := ∅, a := 0` |
| `imo_2006_p3` | `test` | `FALSIFIED` | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ), S := (Set.univ : Set ℝ)` |
| [`mathd_numbertheory_200`](repros/minif2f_v2s_mathd_numbertheory_200.lean) | `test` | `FALSIFIED` | `x := 0, p := 0, f := (fun _ : ℕ => (0 : ℝ))` |
| `mathd_algebra_393` | `test` | `FALSIFIED` | `refuted by norm_num (⊢ ¬S)` |
| `mathd_algebra_437` | `test` | `FALSIFIED` | `n := (-1 : ℤ)` |
| `mathd_numbertheory_780` | `test` | `FALSIFIED` | `refuted by aesop (⊢ ¬S)` |

---

## 3. Archived v2.0 cross-fork component differences (`6306b5f` ↔ `miniF2F-v2s`, 14 Pairs)

Certified across 484 completed pairs (`S₁` = `yangky11/miniF2F-lean4 @ 6306b5f`, `S₂` = `miniF2F-v2s @ 905eca84`). All 14 entries are categorized as **`version_difference`** rather than bugs: some reflect intentional revisions (`aime_1988_p3`, `mathd_numbertheory_582`), while others highlight domain or structural changes between forks.

| Problem ID | Component relation | Whole-stmt verdict | Both true? | LeanDiff evidence |
| :--- | :--- | :--- | :---: | :--- |
| `mathd_numbertheory_582` | `RIGHT_BROADER_DOMAIN` | `BOTH_TRUE` | **Yes** | `domain: n := 0` ([repro](repros/minif2f_mathd_numbertheory_582.lean)) |
| `mathd_algebra_245` | `RIGHT_BROADER_DOMAIN` | `BOTH_TRUE` | **Yes** | `domain: x := (0 : ℝ)` |
| `mathd_algebra_327` | `SEPARATED_COMPONENTS` | `BOTH_TRUE` | **Yes** | `domain: a := (0 : ℝ), conclusion: a := (0 : ℝ)` |
| `mathd_algebra_440` | `SEPARATED_COMPONENTS` | `BOTH_TRUE` | **Yes** | `domain: x := (1 / 2 : ℝ), conclusion: x := (1 / 2 : ℝ)` |
| `aime_1988_p3` | `LEFT_BROADER_DOMAIN` | `LEFT_FALSIFIED` | No | `domain: x := (1 : ℝ), ¬S₁: x := (1 : ℝ)` ([repro](repros/minif2f_aime_1988_p3.lean)) |
| `amc12a_2020_p10` | `LEFT_BROADER_DOMAIN` | `LEFT_FALSIFIED` | No | `domain: n := 1, ¬S₁: n := 1` |
| `algebra_ineq_nto1onlt2m1on` | `LEFT_BROADER_DOMAIN` | `BOTH_FALSIFIED` | No | `¬S₁: n := 1, ¬S₂: n := 1, domain: n := 0` |
| `imo_1959_p1` | `SEPARATED_COMPONENTS` | `RIGHT_FALSIFIED` | No | `domain: n := 0, conclusion: n := 1, ¬S₂: n := 0` |
| `mathd_algebra_208` | `DISJOINT_CONCLUSIONS` | `RIGHT_TRUE_LEFT_FALSE` | No | `conclusion: (closed proposition), ¬S₁: (closed proposition)` |
| `imo_1978_p5` | `RIGHT_BROADER_DOMAIN` | `IMPLIES_RIGHT_ONLY` | No | `domain: n := 1, a := (fun x => x + 1)` |
| `induction_divisibility_9div10tonm1` | `RIGHT_BROADER_DOMAIN` | `EQUIVALENT` | No | `RIGHT_BROADER_DOMAIN` (certified) |
| `induction_sum2kp1npqsqm1` | `LEFT_BROADER_DOMAIN` | `IMPLIES_LEFT_ONLY` | No | `domain: n := 0` |
| `induction_sum_1oktkp1` | `LEFT_BROADER_DOMAIN` | `IMPLIES_LEFT_ONLY` | No | `domain: n := 0` |
| `induction_1pxpownlt1pnx` | `RIGHT_BROADER_DOMAIN` | `IMPLIES_RIGHT_ONLY` | No | `domain: x := (0 : ℝ), n := 0` |
