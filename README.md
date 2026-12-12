# LeanDiff: Kernel-Checked Differential Analysis of Lean 4 Statements

[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](https://github.com/leanprover/lean4)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-blue.svg)](https://github.com/leanprover-community/mathlib4)
[![Release](https://img.shields.io/badge/release-v2.0-green.svg)](https://github.com/grenadeComing/LeanDiff/releases/tag/v2.0)
[![License](https://img.shields.io/badge/License-Apache_2.0-lightgrey.svg)](LICENSE)

**LeanDiff** (`lean-stat-diff`) is a zero-LLM analyzer for Lean 4 / Mathlib (`v4.36.0`) that checks individual statements for counterexamples or contradictory hypotheses, compares pairs of statements at the level of premises and conclusions—even when both statements are true—and reduces remaining comparisons to smaller kernel-certified Lean propositions (*residuals*) checked by the same refuter. Every proof it reports is verified synchronously by Lean's kernel (`Environment.addDeclCore`) under the standard axioms `{propext, Classical.choice, Quot.sound}`.

```bash
python3 scripts/report_v2.py compare \
  '∀ n : ℕ, n > 0 → n + 1 > 0' \
  '∀ n : ℕ, n + 1 > 0'
```

```text
Verdict: A and B are both true. Their premises differ.

Each statement
  A  true
  B  true

Relation
  No direct proof of A ↔ B was found (holds only trivially because both are true).
  B → A proved.

Difference
  Premises differ: B covers cases that A excludes
    Witness: `n := 0` satisfies B's premises but not A's.
  Conclusions: no difference found.

Residual
  R: `∀ (n : ℕ), 0 < n ↔ True`
  The aligned premises and conclusions are equivalent exactly when R holds
  R is false at `n := 0`, so the aligned premises and conclusions differ

Every result stated above as proved, true, false, or differing is checked by the Lean kernel.
```

---

## Quick Start

> **Branch vs. release tag:** `main` carries the exact same Lean engine source tree (`LeanStatDiff/`) as tag [`v2.0`](https://github.com/grenadeComing/LeanDiff/releases/tag/v2.0) (`cbaed0c`, 79 Lean unit checks and 22 Python report tests; [release acceptance docs](docs/releases/v2.0/README.md)), plus the finalized paper summaries in [`benchmarks/`](benchmarks/README.md) and verified audit reproductions in [`findings/`](findings/README.md). Stay on `main` to run the examples and reproductions below; check out `git checkout --detach v2.0` only if you specifically want the frozen release tag without later documentation additions.

### Native Build (Lean `v4.36.0` + Mathlib Cache)

Install [`elan`](https://github.com/leanprover/elan) (`lean-toolchain` selects `leanprover/lean4:v4.36.0` automatically), then build and test:

```bash
git clone https://github.com/grenadeComing/LeanDiff.git
cd LeanDiff

lake exe cache get
lake build stat-diff stat-diff-test
lake test
lake env lean Examples.lean
```

Run single-statement checks, pairwise comparisons, or batch JSONL evaluations:

```bash
# Single-statement refutation / vacuity check
./stat-diff sanity "∀ (n : ℕ), n < n"

# Human-readable modular report (add --full-mathlib for Mathlib statements; see docs/modular-report/README.md)
python3 scripts/report_v2.py compare '∀ n : ℕ, n > 0 → n + 1 > 0' '∀ n : ℕ, n + 1 > 0'

# Batch JSONL evaluation (see docs/releases/v2.0/GCP.md for multi-shard runs)
./stat-diff eval-jsonl examples/demo.jsonl --out demo_results.jsonl
python3 scripts/aggregate_eval_jsonl.py demo_results.jsonl
```

### Docker

```bash
docker build -t lean-stat-diff:v2.0 .
docker run --rm lean-stat-diff:v2.0 compare \
  "∀ (n : ℕ), n < n + 1" \
  "∀ (n : ℕ), n < n"
```

---

## Reading an Output

### 1. Open Exact Residual When All Checkers Stop Undecided (`FormalRx 5440`)

Both versions of `FormalRx 5440` assert that a finite set `S : Finset ℕ` whose elements have no prime factor greater than `3` contains three distinct elements whose product is a perfect cube—differing only in `S.card = 9` versus `S.card = 8`. BEq+ does not certify equivalence, SemantEq returns `Inconclusive`, `atp-checkers` reports no findings on either side, and LeanDiff's own whole-statement and refutation checks leave the pair open. LeanDiff still cancels the shared cube-product conclusion while retaining the prime-factor restriction, shrinking the component comparison from **613 to 117 AST nodes**:

```text
Verdict: Undecided as whole statements.

Each statement
  A  undecided (none found within budget)
  B  undecided (none found within budget)

Relation
  A → B open.
  B → A open.

Difference
  Premises: no difference found.
  Conclusions: no difference found.

Residual
  R: `∀ (S : Finset ℕ), (∀ n ∈ S, ∀ p ∈ n.primeFactors, p ≤ 3) → (S.card = 9 ↔ S.card = 8)`
  The aligned premises and conclusions are equivalent exactly when R holds
  R is sufficient for A ↔ B
  R is open.

Every result stated above as proved, true, false, or differing is checked by the Lean kernel.
```

- **What LeanDiff certified:** LeanDiff returned `R` and certified that it is equivalent to the original component comparison (and sufficient for `A ↔ B`). The run left `R` open.
- **What a reader can do next:** take the nine powers of two `{1, 2, 4, 8, 16, 32, 64, 128, 256}`—every element has prime factors at most `3`, so `S.card = 9` admits this set and `S.card = 8` excludes it, without proving anything about cubes.

### 2. Separating Two True Theorems via a Refuted Exact Residual (`test_0219`, Herstein Ex. 2.1.18)

`A` states that every finite group of **even order** has an involution; `B` restricts the premise to **order 2**. Both theorems are true, and BEq+, SemantEq, and `atp-checkers` return no verdict. LeanDiff cancels the equivalent conclusions and refutes the exact residual with the order-6 symmetric group `S₃` (`Equiv.Perm (Fin 3)`):

```text
Verdict: A → B proved. B → A open. Their premises differ.

Relation
  A → B proved.
  B → A open.

Difference
  Premises differ: A covers cases that B excludes
    Witness: `G := Equiv.Perm (Fin 3)` satisfies A's premises but not B's.
  Conclusions: no difference found.

Residual
  R: `∀ {G : Type u_1} [Group G] [inst : Fintype G], Even (Fintype.card G) ↔ Fintype.card G = 2`
  The aligned premises and conclusions are equivalent exactly when R holds
  R is false at `G := Equiv.Perm (Fin 3)`, so the aligned premises and conclusions differ

Every result stated above as proved, true, false, or differing is checked by the Lean kernel.
```

---

## Real-World Auditing Results

All counts below are from the frozen `v2.0` engine (`cbaed0c`, Lean `v4.36.0`) and link directly to their machine-readable JSON summaries in [`benchmarks/`](benchmarks/README.md). Verified per-problem findings, minimal Lean reproductions (including Lean Workbook Plus `#26685` and DeepSeek-ProverBench `column_full_rank`), and cross-fork differences are collected in **[`findings/`](findings/README.md)**.

### 1. Screening Published Lean 4 Benchmarks (Paper §5.1, Table 8)

Under a 120 s per-statement cap across six external Lean 4 corpora (**3,973** statements total; **3,769** jointly checked by LeanDiff on Lean `v4.36.0` and `atp-checkers` `3e7e99d0` on Lean `v4.30.0-rc2`, counting target-declaration `proven` counterexample or vacuity findings):

| External benchmark | Input | Both checked | `atp-checkers` | **LeanDiff** (% both) |
| :--- | ---: | ---: | ---: | ---: |
| Lean Workbook Plus (`sample 1000, seed=42`) | 1,000 | 950 | 34 | **183** (19.3%) |
| DeepSeek-ProverBench | 325 | 301 | 4 | **31** (10.3%) |
| NuminaMath-LEAN · `autoformalizer` (`seed=42`) | 800 | 757 | 26 | **60** (7.9%) |
| miniF2F-v2s (`905eca84`) | 488 | 471 | 3 | **10** (2.1%) |
| miniF2F (`6306b5f`) | 488 | 472 | 0 | **6** (1.3%) |
| NuminaMath-LEAN · `human` (`seed=42`) | 200 | 176 | 1 | **2** (1.1%) |
| PutnamBench (`5fb50bbc`, answers inlined) | 672 | 642 | 0 | **0** (0.0%) |
| **Total across all 6 corpora** | **3,973** | **3,769** | **68** | **292** (7.7%) |

- **Sensitivity check:** Excluding DeepSeek-ProverBench's 13 missing-`include` items (under Lean `v4.36.0`) and 2 global-`axiom` declarations from both tools leaves **277 vs. 66** across **3,754** jointly checked statements.
- **Vacuous statements shipped with upstream proofs:** **11** findings were vacuous theorems accompanied by upstream proofs (**3 / 79** in Lean Workbook Plus; **8 / 248** in NuminaMath-LEAN `autoformalizer`).
- **Independent manual audit:** All **10 / 10** miniF2F-v2s findings appear in an [independent manual audit](https://github.com/ibrahimmian36/minif2f-v2-audit) of the same release.
- **Summary JSON:** [`benchmarks/v2.0_external_audit_single.json`](benchmarks/v2.0_external_audit_single.json)

### 2. Reviewing Changes Between miniF2F Versions (Paper §5.2, Table 9)

Full 488-problem pairwise Diff audits comparing forks (`yangky11/miniF2F-lean4 6306b5f` ↔ `miniF2F-v2s 905eca84`) and snapshots (`7a2d40b` JSONL → `6306b5f` Lean):

| miniF2F pairwise audit | Checked | Refuted / vacuous | Prem. or concl. difference | Of these, both proved true | Strong on 3-way both-undec. |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `6306b5f` ↔ `v2s` (cross-fork) | 484 / 488 | 14 | **14** | **4** | **9 / 88** *(434 3-way common)* |
| `7a2d40b` JSONL → `6306b5f` Lean | 474 / 488 | 12 | **2** | 0 | **3 / 11** *(464 3-way common)* |

- On the 434 3-way common cross-fork pairs, LeanDiff certifies **309** strict equivalences vs. **302** (`BEq+`) and **305** (`SemantEq`), while adding **9 / 88** strong-evidence verdicts where both baselines abstain.
- **Summary JSON:** [`benchmarks/v2.0_minif2f_diff_audit.json`](benchmarks/v2.0_minif2f_diff_audit.json)

### 3. Controlled Evaluation & Ablations

Full tables indexed by paper table number live in **[`benchmarks/README.md`](benchmarks/README.md)**:

- **ProofNetVerif `test` & FormalRx (Tables 3, 5–7):** **4.2×** (`157 vs. 37`) and **3.2×** (`214 vs. 66`) more refutations/vacuities than `atp-checkers`, and **180 / 809 (22.2%)** and **159 / 1,113 (14.3%)** strong evidence where BEq+ and SemantEq both abstain (with open exact residuals, equivalence parity, label/location alignment, ProofNet-Verified, and `SemantEq-Verif` indexed in [`benchmarks/README.md`](benchmarks/README.md)).
- **Non-scalar witness ablation (Tables 4 & 13, 8,705 statements on Lean `v4.36.0`):** restricting LeanDiff to scalar witnesses cuts standalone candidate findings from **133 → 54** (−59.4%; exercise coverage **58 → 24 / 161**) on ProofNetVerif `test`, **195 → 157** (−19.5%) on FormalRx, and **292 → 256** (**277 → 249** excluding 15 DeepSeek environment/axiom items) on the external common set, totaling **+174** refutations (`459 → 633`, **0** reverse hits, **41** unchanged vacuities; [`benchmarks/v2.0_nonscalar_ablation.json`](benchmarks/v2.0_nonscalar_ablation.json)).
- **Component-splitting vs. exact-residual ablation (Table 14, 683 pairs across 6 paired suites):** applying the same single-statement refuter under a uniform 120 s budget certifies **27** in-domain differences on whole target $T$, **89** after splitting aligned components, and **74** after exact residual reduction (**0 vs. 4** timeouts, **358.0 s vs. 479.5 s** wall-clock, and **−38.4%** median AST reduction across the 586 open pairs).

---

## Capability Comparison & Method

| System | Scope | Equiv. | One-way | Refute+Wit. | Vacuity | Residual | Proof / def-eq cert. | Public Code |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Lean Disprove (2026) | Single (agent) | — | — | ✓ | — | — | ✓ | ✓ |
| atp-checkers (ICML '26) | Single | — | — | ✓ | ✓ | — | Partial | ✓ |
| BEq+ (EMNLP '25) | Pairwise | ✓ | — | — | — | — | ✓ | ✓ |
| ACE (2026) | Pairwise | ✓ | — | `SAE-Ineq.` | — | — | Partial | — |
| SemantEq-Eval (2026) | Pairwise | ✓ | ✓ | — | — | — | ✓ | ✓ |
| **LeanDiff (Ours)** | **Single + Pair.** | **✓** | **✓** | **✓** | **✓** | **✓** | **✓** | **✓** |

LeanDiff combines four stages in one kernel-checked report (Paper §3):

| Stage | What it checks | Kernel certificate |
| :--- | :--- | :--- |
| **1. Single-statement (§3.1)** | Decomposes `Sᵢ ↔ ∀ x⃗ᵢ, Preᵢ → Concᵢ`; searches for vacuity, direct proof, or dependent counterexample witnesses (numbers, sets, functions, finite groups/rings, AST & generic templates) | `⊢ ∀ x⃗ᵢ, ¬Preᵢ`, `⊢ Sᵢ`, or `⊢ ¬Sᵢ` |
| **2. Whole-statement (§3.2)** | Checks `S₁ → S₂`, `S₂ → S₁`, and `S₁ ↔ S₂` via definitional equality, aligned proofs, FOL skeleton reasoning, and bounded tactics | `⊢ S₁ → S₂`, `⊢ S₂ → S₁`, or `⊢ S₁ ↔ S₂` |
| **3. Components & residuals (§3.3)** | Aligns variables (`≤ 24` matchings per universe alignment), searches for premise/conclusion separation witnesses, and applies **24 reduction rules** (**13 exact + 11 sufficient-only**) to form a smaller proposition `R` checked by Stage 1 | `⊢ R → (S₁ ↔ S₂)`, `⊢ R ↔ T` (exact), `⊢ ¬R` (and `⊢ ¬T` for an exact residual) |
| **4. Certificate aggregation (§3.4)** | Propagates proofs via modus ponens / modus tollens, assigns a priority-ordered verdict, and reports structural decomposition when alignment fails | Synchronous C++ kernel check (`{propext, Classical.choice, Quot.sound}`) |

---

## Limitations

- **Coverage under fixed search & budgets:** LeanDiff certifies only what its fixed candidate library and tactic budgets can prove; on competition problems such as PutnamBench, neither LeanDiff nor `atp-checkers` found refutations within 120 s.
- **Variable alignment & equivalent reformulations:** Component comparison requires type-compatible variable alignment (unavailable on 47.6% of independent ProofNetVerif rewrites vs. 9.9% of local FormalRx edits), and a faithful rewrite that reorganizes premises and conclusion can still trigger a component difference.
- **Runtime & toolchain differences:** Full-pipeline medians are 42.5 s (ProofNetVerif `test`) and 88.7 s (FormalRx); cross-tool comparisons span Lean `v4.36.0` (LeanDiff) and `v4.8.0`/`v4.30` (archived baselines).
- **Open residuals & search order:** Whether open residuals speed up human review or downstream provers requires separate user/prover studies, and descending into top-level conjunctions of `R` before refuting them is left to future work.

---

## Benchmarks & Third-Party Licensing

Third-party benchmark datasets and external tools are **not redistributed** inside this repository. Use [`scripts/download_benchmarks.py`](scripts/download_benchmarks.py) (`--all`) to fetch ProofNetVerif, ProofNet-Verified, and LeanInteract's `beq_plus.py`; other external datasets and baselines are fetched directly from their upstream sources:

| Resource | Upstream Source | License | Redistribution Status |
| :--- | :--- | :--- | :--- |
| `ProofNetVerif` | `PAug/ProofNetVerif` (HuggingFace) | MIT (card) + textbook informal problems | Downloaded via script |
| `ProofNet-Verified` | `marcusm117/ProofNet-Verified` (`57c4e00`) | Apache-2.0 | Downloaded via script |
| `FormalRx-Test` | [`LARK-Lab/FormalRx-Test`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test) | Upstream dataset terms | Download separately from Hugging Face |
| `LeanInteract` (`beq_plus.py`) | `augustepoiroux/LeanInteract` | MIT | Downloaded via script |
| `SemantEq` (`pnv_test_verdicts.jsonl`, `SemantEq-Verif`) | `hlxr89/SemantEq` (`v1.4.2`, `31947564`) | Apache-2.0 | Not bundled; see `--print-semanteq-info` |
| `atp-checkers` | `Shashi456/atp-checkers` (`3e7e99d0`, Lean `v4.30.0-rc2`) | Upstream repo terms | Run externally |
| External §5 corpora | Lean Workbook Plus, NuminaMath-LEAN, DeepSeek-ProverBench, miniF2F (`6306b5f`/`7a2d40b`), miniF2F-v2s (`905eca84`), PutnamBench (`5fb50bbc`) | Respective upstream terms | Not bundled |

All bundled synthetic examples in [`examples/demo.jsonl`](examples/demo.jsonl) and [`Examples.lean`](Examples.lean) are original to this repository.

---

## Historical Results

- Earlier engine release: [`v1.0`](https://github.com/grenadeComing/LeanDiff/releases/tag/v1.0)
- `v2.0` validation acceptance suite (40 single-statement cases, 22 residual cases, 200 validation pairs): [`docs/releases/v2.0/README.md`](docs/releases/v2.0/README.md) · [`GCP.md`](docs/releases/v2.0/GCP.md) · [`fields.md`](docs/releases/v2.0/fields.md)
- Archived `v1.0` and legacy downstream-judge summaries preserved in [`benchmarks/`](benchmarks/README.md#historical-v10--legacy-summaries): [`v1.0_paper_metrics.json`](benchmarks/v1.0_paper_metrics.json), [`postfreeze_summary.json`](benchmarks/postfreeze_summary.json), [`pnv_judge_8models_summary.json`](benchmarks/pnv_judge_8models_summary.json), [`semanteq_verif_judge_8models_summary.json`](benchmarks/semanteq_verif_judge_8models_summary.json).

---

## Citation & License

- **License:** [Apache License 2.0](LICENSE)
- **Citation:** See [CITATION.cff](CITATION.cff)
