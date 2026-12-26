# FormalMATH-All

Of 5,560 statements in [FormalMATH-All](https://huggingface.co/datasets/SphereLab/FormalMATH-All/tree/8eea2550f174ce8b95444334da18a7473c2d169c), both tools checked 5,212. LeanDiff v3.0 refuted **173** and found **11** with contradictory assumptions. [Five more refutations](additional.jsonl#L3-L7) fall outside this comparison because the baseline did not complete those checks.

The v2.0 public catalog omitted FormalMATH. A separate v2.0 run had already flagged 175 of the 184 statements below. The other nine comprise eight refutations and one proof of contradictory assumptions.

## Two examples from the paper

- **A missing condition on a map.** In `olymid-ref-base_2774` the set can consist of just the point `(0, 0)`. The constant function with value `(1, 1)` satisfies the distance condition on that set, yet it fixes no point in the set. The assumptions allow the function to send points outside the set.
- **Incompatible equations.** In `aime_all_2007_II_4`, one assumption forces `100a = 300` and another forces `120a = 240`. The first requires `a = 3` and the second requires `a = 2`.

[Check both examples](repros/formalmath.lean) from the repository root.

```sh
lake env lean findings/repros/formalmath.lean
```

The tables use the upstream problem IDs. The corresponding Lean declaration names are in the `declaration` field. For example, `olymid-ref-base_2774` becomes `olymid_ref_base_2774`.

Each problem ID links to its [catalog record](catalog.jsonl). The evidence column shows a witness or a proof method. **First run** gives the earliest of the two frozen LeanDiff runs that found the issue. The v3.0 run verified every row.

## `olympid` (71)

| Problem ID | Finding | Witness or proof method | First run |
| --- | --- | --- | --- |
| [`olymid-ref-base_5988`](catalog.jsonl#L287) | False | `n := 0` | v2.0 |
| [`olymid-ref-base_5192`](catalog.jsonl#L288) | False | `n := 7` | v2.0 |
| [`olymid-ref-base_6092`](catalog.jsonl#L289) | False | `env_forward_saturate (⊢ ¬S)` | v2.0 |
| [`olymid-ref-base_5105`](catalog.jsonl#L290) | False | `x1 := (0 : ℝ), x2 := (0 : ℝ), x3 := (0 : ℝ), x4 := (0 : ℝ)` | v2.0 |
| [`olymid-ref-base_6296`](catalog.jsonl#L291) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`olymid-ref-base_2420`](catalog.jsonl#L292) | False | `n := 0, m := 0` | v2.0 |
| [`olymid-ref-base_3054`](catalog.jsonl#L293) | False | `k := 2, n := 4` | v2.0 |
| [`olymid-ref-base_8490`](catalog.jsonl#L294) | False | `M := 2` | v2.0 |
| [`olymid-ref-base_568`](catalog.jsonl#L295) | False | `X := 0, p := 0, x := (0 : ℝ)` | v2.0 |
| [`olymid-ref-base_9952`](catalog.jsonl#L296) | Vacuous | `simp_all` | v2.0 |
| [`olymid-ref-base_2472`](catalog.jsonl#L297) | False | `a := 3` | v2.0 |
| [`olymid-ref-base_3668`](catalog.jsonl#L298) | False | `I := (0 : ℝ)` | v2.0 |
| [`olymid-ref-base_506`](catalog.jsonl#L299) | False | `n := 1` | v2.0 |
| [`olymid-ref-base_9260`](catalog.jsonl#L300) | False | `x := (0 : ℝ)` | v2.0 |
| [`olymid-ref-base_2124`](catalog.jsonl#L301) | False | `x := (0 : ℝ)` | v2.0 |
| [`olymid-ref-base_9254`](catalog.jsonl#L302) | False | `x := (1 : ℝ)` | v2.0 |
| [`olymid-ref-base_9922`](catalog.jsonl#L303) | False | `m := 0, n := 1, A := (∅ : Finset ℕ)` | v2.0 |
| [`olymid-ref-base_3497`](catalog.jsonl#L304) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`olymid-ref-base_2012`](catalog.jsonl#L305) | Vacuous | `aesop` | v2.0 |
| [`olymid-ref-base_11810`](catalog.jsonl#L319) | False | `N := 0` | v2.0 |
| [`olymid-ref-base_4875`](catalog.jsonl#L320) | False | `f := (fun _ => 0), n := 1` | v2.0 |
| [`olymid-ref-base_11348`](catalog.jsonl#L321) | False | `f := (fun _ => 0)` | v2.0 |
| [`olymid-ref-base_11296`](catalog.jsonl#L322) | False | `x := (0 : ℤ), y := (1 : ℤ)` | v2.0 |
| [`olymid-ref-base_11252`](catalog.jsonl#L323) | False | `n := 0` | v2.0 |
| [`olymid-ref-base_11239`](catalog.jsonl#L324) | Vacuous | Proof of contradictory assumptions | v2.0 |
| [`olymid-ref-base_4753`](catalog.jsonl#L325) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`olymid-ref-base_7189`](catalog.jsonl#L326) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`olymid-ref-base_11149`](catalog.jsonl#L327) | False | `f := (fun _ : ℝ => 0)` | v2.0 |
| [`olymid-ref-base_2552`](catalog.jsonl#L331) | False | `m := 1, n := 2` | v2.0 |
| [`olymid-ref-base_2558`](catalog.jsonl#L332) | False | `m := 1, n := 2` | v2.0 |
| [`olymid-ref-base_1860`](catalog.jsonl#L333) | False | `grind (⊢ ¬S)` | v2.0 |
| [`olymid-ref-base_1859`](catalog.jsonl#L334) | False | `a := (0 : ℝ), b := (1 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`olymid-ref-base_1770`](catalog.jsonl#L335) | False | `π := (0 : ℝ), A := 0, B := 0, C := 0, D := 0, E := 0` | **v3.0** |
| [`olymid-ref-base_1698`](catalog.jsonl#L336) | False | `n := 0` | v2.0 |
| [`olymid-ref-base_9826`](catalog.jsonl#L337) | False | `l := [0]` | v2.0 |
| [`olymid-ref-base_9813`](catalog.jsonl#L338) | False | `k := 0` | v2.0 |
| [`olymid-ref-base_9798`](catalog.jsonl#L339) | False | `n := 0` | v2.0 |
| [`olymid-ref-base_9782`](catalog.jsonl#L340) | False | `n := 0, a := (fun _ : ℕ => (0 : ℝ)), c := (1 : ℝ)` | **v3.0** |
| [`olymid-ref-base_9760`](catalog.jsonl#L341) | False | `a := (fun _ : ℕ => (0 : ℝ)), k := 0` | v2.0 |
| [`olymid-ref-base_435`](catalog.jsonl#L356) | False | `n := 0` | v2.0 |
| [`olymid-ref-base_317`](catalog.jsonl#L366) | False | `x := (0 : ℤ), y := (1 : ℤ)` | v2.0 |
| [`olymid-ref-base_4635`](catalog.jsonl#L385) | False | `a := (0 : ℤ), b := (0 : ℤ), c := (0 : ℤ)` | v2.0 |
| [`olymid-ref-base_4521`](catalog.jsonl#L386) | False | `n := (-2 : ℤ)` | v2.0 |
| [`olymid-ref-base_7572`](catalog.jsonl#L387) | False | `S := Equiv.Perm (Fin 3)` | v2.0 |
| [`olymid-ref-base_2721`](catalog.jsonl#L388) | False | `m := 1, n := 2` | v2.0 |
| [`olymid-ref-base_2758`](catalog.jsonl#L389) | False | `S := (1 : ℝ), A := 0, B := 0, C := 0, D := 0, x := (MeasureTheory.volume ((convexHull ℝ) {0, 0, 0, 0})).toReal` | **v3.0** |
| [`olymid-ref-base_1073`](catalog.jsonl#L390) | False | `n := 0` | v2.0 |
| [`olymid-ref-base_2774`](catalog.jsonl#L391) · [Lean](repros/formalmath.lean) | False | `n := 1, S := {0}, f := 1` | v2.0 |
| [`olymid-ref-base_9492`](catalog.jsonl#L392) | False | `a := 0, b := 0` | v2.0 |
| [`olymid-ref-base_10433`](catalog.jsonl#L405) | False | `x := (0 : ℝ), y := (-1 : ℝ), z := (1 / 2 : ℝ)` | v2.0 |
| [`olymid-ref-base_10839`](catalog.jsonl#L407) | False | `p := 0` | v2.0 |
| [`olymid-ref-base_10819`](catalog.jsonl#L408) | False | `p := 0, q := 0, r := 0` | v2.0 |
| [`olymid-ref-base_10794`](catalog.jsonl#L409) | False | `n := 0` | v2.0 |
| [`olymid-ref-base_10792`](catalog.jsonl#L410) | False | `x := 0, y := 0` | v2.0 |
| [`olymid-ref-base_10181`](catalog.jsonl#L411) | False | `n := 0, f := ⊥` | v2.0 |
| [`olymid-ref-base_10079`](catalog.jsonl#L412) | False | `n := 0` | v2.0 |
| [`olymid-ref-base_10622`](catalog.jsonl#L413) | False | Proof of `¬S` (closed proposition) | **v3.0** |
| [`olymid-ref-base_5439`](catalog.jsonl#L414) | False | `n := 0` | v2.0 |
| [`olymid-ref-base_10553`](catalog.jsonl#L415) | False | `a := (1 : ℝ), b := (-1 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`olymid-ref-base_9486`](catalog.jsonl#L416) | False | `p := 0, q := 0, A := 0` | v2.0 |
| [`olymid-ref-base_995`](catalog.jsonl#L417) | False | `aesop (⊢ ¬S)` | v2.0 |
| [`olymid-ref-base_957`](catalog.jsonl#L418) | False | `n := 1` | v2.0 |
| [`olymid-ref-base_918`](catalog.jsonl#L419) | False | `x := (0 : ℝ)` | v2.0 |
| [`olymid-ref-base_904`](catalog.jsonl#L421) | False | `P := 0, r := (1 : ℤ)` | v2.0 |
| [`olymid-ref-base_2929`](catalog.jsonl#L423) | False | `n := 0` | v2.0 |
| [`olymid-ref-base_795`](catalog.jsonl#L424) | False | `a := 1, b := 1, c := 3` | v2.0 |
| [`olymid-ref-base_701`](catalog.jsonl#L425) | False | `m := 1, n := 2` | v2.0 |
| [`olymid-ref-base_4187`](catalog.jsonl#L426) | False | `x := (0 : ℝ), A := (1 / 2 : ℝ), C := (4 : ℝ)` | **v3.0** |
| [`olymid-ref-base_8987`](catalog.jsonl#L427) | False | `n := 0, A := {0, 1}` | v2.0 |
| [`olymid-ref-base_3256`](catalog.jsonl#L428) | False | `n := 2` | v2.0 |
| [`olymid-ref-base_3929`](catalog.jsonl#L429) | False | Proof of `¬S` (closed proposition) | v2.0 |

## `omni` (52)

| Problem ID | Finding | Witness or proof method | First run |
| --- | --- | --- | --- |
| [`omni_theorem_1748`](catalog.jsonl#L258) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`omni_theorem_1615`](catalog.jsonl#L259) | Vacuous | `norm_num` | v2.0 |
| [`omni_theorem_1576`](catalog.jsonl#L260) | False | `n := 0` | v2.0 |
| [`omni_theorem_1527`](catalog.jsonl#L261) | False | `n := 0` | v2.0 |
| [`omni_theorem_1490`](catalog.jsonl#L262) | False | `S := (∅ : Finset ℕ)` | v2.0 |
| [`omni_theorem_1686`](catalog.jsonl#L263) | False | `x1 := (0 : ℝ), x2 := (0 : ℝ), x3 := (0 : ℝ), x4 := (0 : ℝ)` | v2.0 |
| [`omni_theorem_1467`](catalog.jsonl#L264) | False | `k := 1` | v2.0 |
| [`omni_theorem_1435`](catalog.jsonl#L265) | False | `n := 1` | v2.0 |
| [`omni_theorem_1365`](catalog.jsonl#L266) | False | `aesop (⊢ ¬S)` | v2.0 |
| [`omni_theorem_4233`](catalog.jsonl#L267) | False | `X := 0, P := 0` | v2.0 |
| [`omni_theorem_4152`](catalog.jsonl#L268) | False | `k := 0` | v2.0 |
| [`omni_theorem_4351`](catalog.jsonl#L269) | False | `x := (0 : ℝ), m := (0 : ℝ)` | v2.0 |
| [`omni_theorem_4109`](catalog.jsonl#L271) | False | `f := (fun _ : ℝ => 0), x := (1 : ℝ)` | v2.0 |
| [`omni_theorem_4013`](catalog.jsonl#L273) | False | `x := 0, y := 0, p := 3` | v2.0 |
| [`omni_theorem_4220`](catalog.jsonl#L274) | False | `n := 0` | v2.0 |
| [`omni_theorem_4006`](catalog.jsonl#L275) | False | `n := 0` | v2.0 |
| [`omni_theorem_3951`](catalog.jsonl#L278) | False | `X := 1, n := 2, P := 0` | v2.0 |
| [`omni_theorem_3873`](catalog.jsonl#L279) | False | `n := 0` | v2.0 |
| [`omni_theorem_61`](catalog.jsonl#L280) | False | `f := (fun x : ℝ => x), x := (1 : ℝ)` | v2.0 |
| [`omni_theorem_57`](catalog.jsonl#L281) | False | `m := 1, n := 2` | v2.0 |
| [`omni_theorem_2926`](catalog.jsonl#L314) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`omni_theorem_2887`](catalog.jsonl#L315) | Vacuous | `norm_num` | v2.0 |
| [`omni_theorem_2672`](catalog.jsonl#L316) | False | `grind (⊢ ¬S)` | v2.0 |
| [`omni_theorem_957`](catalog.jsonl#L329) | False | `r := 2, b := 2, w := 2, x := 1` | v2.0 |
| [`omni_theorem_745`](catalog.jsonl#L330) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`omni_theorem_4047`](catalog.jsonl#L342) | False | `n := 0` | v2.0 |
| [`omni_theorem_3794`](catalog.jsonl#L344) | False | `grind (⊢ ¬S)` | v2.0 |
| [`omni_theorem_3824`](catalog.jsonl#L345) | False | `n := 0, A := 1, a := (1 : ℝ), d := (0 : ℝ)` | v2.0 |
| [`omni_theorem_3941`](catalog.jsonl#L346) | False | `a := (1 : ℤ), b := (1 : ℤ)` | v2.0 |
| [`omni_theorem_3700`](catalog.jsonl#L348) | False | `f := 0, x := (0 : ℝ)` | v2.0 |
| [`omni_theorem_3699`](catalog.jsonl#L349) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`omni_theorem_3662`](catalog.jsonl#L352) | False | `f := (fun _ => 0), x := 1` | v2.0 |
| [`omni_theorem_3759`](catalog.jsonl#L354) | False | `n := 1, A := 0` | v2.0 |
| [`omni_theorem_3647`](catalog.jsonl#L355) | False | `k := 0` | v2.0 |
| [`omni_theorem_3473`](catalog.jsonl#L357) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`omni_theorem_2374`](catalog.jsonl#L360) | Vacuous | `grind` | v2.0 |
| [`omni_theorem_2528`](catalog.jsonl#L362) | False | `env_forward_saturate (⊢ ¬S)` | v2.0 |
| [`omni_theorem_1723`](catalog.jsonl#L371) | False | `x := (100 : ℝ)` | v2.0 |
| [`omni_theorem_1712`](catalog.jsonl#L372) | False | `k := (0 : ℝ), f := (fun _ : ℕ => (0 : ℝ))` | v2.0 |
| [`omni_theorem_4276`](catalog.jsonl#L380) | False | `x := 2, y := 2` | v2.0 |
| [`omni_theorem_4271`](catalog.jsonl#L381) | False | `n := 1, m := 2` | v2.0 |
| [`omni_theorem_4388`](catalog.jsonl#L382) | False | `a := 0, b := 0, c := 0` | v2.0 |
| [`omni_theorem_4254`](catalog.jsonl#L384) | False | `n := 0, C := (0 : ℝ)` | v2.0 |
| [`omni_theorem_578`](catalog.jsonl#L393) | False | `n := 0` | v2.0 |
| [`omni_theorem_664`](catalog.jsonl#L394) | False | `X := 1, P := 4 * 1 ^ 10 - 7 * 1 ^ 9 + 5 * 1 ^ 8 - 8 * 1 ^ 7 + 12 * 1 ^ 6 - 12 * 1 ^ 5 + 12 * 1 ^ 4 - 8 * 1 ^ 3 + 5 * 1 ^ 2 - 7 * 1 + 4` | **v3.0** |
| [`omni_theorem_515`](catalog.jsonl#L395) | False | `x := (0 : ℝ), y := (0 : ℝ)` | v2.0 |
| [`omni_theorem_325`](catalog.jsonl#L396) | False | `X := 0, N := 1` | v2.0 |
| [`omni_theorem_298`](catalog.jsonl#L397) | False | `x := 1, y := 1` | v2.0 |
| [`omni_theorem_372`](catalog.jsonl#L398) | False | `v1 := 9, v2 := 7, e1 := 16, e2 := 14, f1 := 9, f2 := 9` | v2.0 |
| [`omni_theorem_3705`](catalog.jsonl#L403) | False | `n := 1, x := 1, x := 0` | **v3.0** |
| [`omni_theorem_3461`](catalog.jsonl#L404) | False | `x := (0 : ℝ)` | v2.0 |
| [`omni_theorem_3537`](catalog.jsonl#L406) | False | `S := Set.univ` | v2.0 |

## `blue_prove` (21)

| Problem ID | Finding | Witness or proof method | First run |
| --- | --- | --- | --- |
| [`theorem_proving_zh_blue_681`](catalog.jsonl#L254) | False | `f := 1, m := 2, n := 0` | v2.0 |
| [`theorem_proving_zh_blue_679`](catalog.jsonl#L255) | False | `n := 0` | v2.0 |
| [`theorem_proving_zh_blue_671`](catalog.jsonl#L256) | False | `n := 0, F := ∅, x := 1` | v2.0 |
| [`theorem_proving_zh_blue_245`](catalog.jsonl#L257) | False | `p := 3, n := (2 ^ (2 * 3) - 1) / 3` | v2.0 |
| [`theorem_proving_zh_blue_1269`](catalog.jsonl#L282) | False | `a := (1 : ℝ), b := (1 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`theorem_proving_zh_blue_1245`](catalog.jsonl#L283) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`theorem_proving_zh_blue_1183`](catalog.jsonl#L284) | False | `n := 1` | v2.0 |
| [`theorem_proving_zh_blue_1176`](catalog.jsonl#L285) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`theorem_proving_zh_blue_1159`](catalog.jsonl#L286) | False | `a := (-1 : ℝ), b := (1 / 2 : ℝ), n := 2` | v2.0 |
| [`theorem_proving_zh_blue_81`](catalog.jsonl#L317) | False | `n := 0` | v2.0 |
| [`theorem_proving_zh_blue_19`](catalog.jsonl#L318) | False | `r := 0, A := ⊥` | v2.0 |
| [`theorem_proving_zh_blue_1022`](catalog.jsonl#L328) | False | `x := (0 : ℝ), y := (1 : ℝ), z := (-1 : ℝ)` | v2.0 |
| [`theorem_proving_zh_blue_988`](catalog.jsonl#L358) | False | `x := (0 : ℝ), y := (-1 : ℝ), z := (-1 : ℝ)` | v2.0 |
| [`theorem_proving_zh_blue_896`](catalog.jsonl#L359) | False | `x := (0 : ℝ)` | v2.0 |
| [`theorem_proving_zh_blue_1577`](catalog.jsonl#L374) | False | `n := 1, P := 0` | v2.0 |
| [`theorem_proving_zh_blue_1524`](catalog.jsonl#L376) | Vacuous | `grind` | v2.0 |
| [`theorem_proving_zh_blue_1454`](catalog.jsonl#L378) | False | `n := 1` | v2.0 |
| [`theorem_proving_zh_blue_1421`](catalog.jsonl#L379) | False | `n := 0, a := (fun n : ℕ => (-1 : ℝ) ^ n)` | v2.0 |
| [`theorem_proving_zh_blue_1407`](catalog.jsonl#L383) | False | `n := 2, a := 0, x := (0 : ℝ)` | v2.0 |
| [`theorem_proving_zh_blue_1350`](catalog.jsonl#L420) | False | `x := (0 : ℝ), y := (1 : ℝ), z := (1 : ℝ)` | v2.0 |
| [`theorem_proving_zh_blue_1344`](catalog.jsonl#L422) | False | `k := 1, n := 2, x := 1` | v2.0 |

## `aime` (12)

| Problem ID | Finding | Witness or proof method | First run |
| --- | --- | --- | --- |
| [`aime_all_2021_I_14`](catalog.jsonl#L306) | False | `n := 0` | v2.0 |
| [`aime_all_2010_II_3`](catalog.jsonl#L308) | False | `env_forward_saturate (⊢ ¬S)` | v2.0 |
| [`aime_all_2007_I_14`](catalog.jsonl#L309) | Vacuous | `grind` | v2.0 |
| [`aime_all_2007_II_4`](catalog.jsonl#L310) · [Lean](repros/formalmath.lean) | Vacuous | `linarith` | v2.0 |
| [`aime_all_2007_II_7`](catalog.jsonl#L311) | False | `k := 1, n := 1` | v2.0 |
| [`aime_all_2001_I_8`](catalog.jsonl#L312) | False | `env_forward_saturate (⊢ ¬S)` | v2.0 |
| [`aime_all_2004_I_2`](catalog.jsonl#L313) | False | `m := 0, a := (1 : ℤ), b := (100 : ℤ)` | v2.0 |
| [`aime_all_2001_II_14`](catalog.jsonl#L373) | False | `n := 0, θ := (fun _ : ℕ => (0 : ℝ))` | v2.0 |
| [`aime_all_1995_2`](catalog.jsonl#L375) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`aime_all_1997_3`](catalog.jsonl#L377) | False | `n := 0, m := 0` | v2.0 |
| [`aime_all_2020_II_5`](catalog.jsonl#L401) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`aime_all_2014_II_4`](catalog.jsonl#L402) | False | `a := 0, b := 0, c := 0` | v2.0 |

## `u-math` (12)

| Problem ID | Finding | Witness or proof method | First run |
| --- | --- | --- | --- |
| [`u-math_837`](catalog.jsonl#L272) | False | `X := 0, f := 5 * 0 ^ 5 - 4 * 0 ^ 4 + 3 * 0 ^ 3 - 2 * 0 ^ 2 + 0 - 1` | **v3.0** |
| [`u-math_684`](catalog.jsonl#L276) | False | `t := 2` | v2.0 |
| [`u-math_820`](catalog.jsonl#L277) | False | `x := (0 : ℝ)` | v2.0 |
| [`u-math_382`](catalog.jsonl#L307) | False | `X := (0 : ℤ)` | v2.0 |
| [`u-math_552`](catalog.jsonl#L343) | False | `x := (0 : ℝ), θ := (0 : ℝ)` | v2.0 |
| [`u-math_364`](catalog.jsonl#L347) | False | `k := (-1 : ℤ), a := (0 : ℝ), n := 0` | v2.0 |
| [`u-math_404`](catalog.jsonl#L350) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`u-math_413`](catalog.jsonl#L351) | False | `X := 0` | v2.0 |
| [`u-math_291`](catalog.jsonl#L353) | False | `y := (2 : ℝ)` | v2.0 |
| [`u-math_1091`](catalog.jsonl#L370) | False | `x := (3 : ℝ)` | v2.0 |
| [`u-math_64`](catalog.jsonl#L399) | False | `a := (1 / 2 : ℝ), t := (0 : ℝ)` | v2.0 |
| [`u-math_72`](catalog.jsonl#L400) | False | `t := 4` | v2.0 |

## `blue_quant` (8)

| Problem ID | Finding | Witness or proof method | First run |
| --- | --- | --- | --- |
| [`quantitative_reasoning_zh_blue_52`](catalog.jsonl#L430) | False | `I := (0 : ℝ), lambda := (0 : ℝ)` | v2.0 |
| [`quantitative_reasoning_zh_blue_208`](catalog.jsonl#L431) | False | `n := 1` | v2.0 |
| [`quantitative_reasoning_zh_blue_230`](catalog.jsonl#L432) | False | `n := 1` | v2.0 |
| [`quantitative_reasoning_zh_blue_414`](catalog.jsonl#L433) | Vacuous | `grind` | **v3.0** |
| [`quantitative_reasoning_zh_blue_368`](catalog.jsonl#L434) | False | `n := 3` | v2.0 |
| [`quantitative_reasoning_zh_blue_379`](catalog.jsonl#L435) | False | `n := 0` | v2.0 |
| [`quantitative_reasoning_zh_blue_608`](catalog.jsonl#L436) | False | `f := 0, a := (0 : ℚ), b := (0 : ℚ), n := 0` | v2.0 |
| [`quantitative_reasoning_zh_blue_933`](catalog.jsonl#L437) | False | `X := 0, n := 2, k := 1` | v2.0 |

## `hardmath` (5)

| Problem ID | Finding | Witness or proof method | First run |
| --- | --- | --- | --- |
| [`hardmath_572`](catalog.jsonl#L270) | False | `ε := (0 : ℝ), a := (fun _ : ℕ => (1 : ℝ)), x := (1 : ℝ)` | v2.0 |
| [`hardmath_1048`](catalog.jsonl#L361) | False | `ε := (0 : ℝ), a := (fun _ : ℕ => (1 : ℝ)), x := (1 : ℝ)` | v2.0 |
| [`hardmath_817`](catalog.jsonl#L363) | False | `ε := (0 : ℝ), a := (fun _ : ℕ => (1 : ℝ)), x := (1 : ℝ)` | v2.0 |
| [`hardmath_188`](catalog.jsonl#L364) | False | `ε := (0 : ℝ), a := (fun _ : ℕ => (1 : ℝ)), x := (1 : ℝ)` | v2.0 |
| [`hardmath_120`](catalog.jsonl#L365) | False | `ε := (0 : ℝ), a := (fun _ : ℕ => (1 : ℝ)), x := (1 : ℝ)` | v2.0 |

## `DEMIMATH` (3)

| Problem ID | Finding | Witness or proof method | First run |
| --- | --- | --- | --- |
| [`DEMIMathAnalysis_14`](catalog.jsonl#L367) | False | `a := (fun _ : ℕ => (1 : ℝ))` | v2.0 |
| [`DEMIMathAnalysis_13`](catalog.jsonl#L368) | False | `a := 1` | v2.0 |
| [`DEMIMathAnalysis_76`](catalog.jsonl#L369) | Vacuous | `grind` | v2.0 |

[All seven benchmarks](README.md) · [Sources and checksums](sources.json)
