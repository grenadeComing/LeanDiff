# Lean Workbook Plus

We sampled 1,000 problems from [Lean Workbook Plus](https://huggingface.co/datasets/internlm/Lean-Workbook) with seed 42. Both tools checked 950. LeanDiff v3.0 refuted **181** and found **six** with contradictory assumptions.

Three of the six vacuous statements came with upstream proofs. In [problem 26685](repros/lean_workbook_plus_26685.lean), the first equation forces `6y − 4x = −16` while the second requires `6y − 4x = 9`. See [Prove2Me issue #1](https://github.com/wamlat/prove2me-errors/issues/1) for the report. The catalog records 12 exact statement matches with the [Prove2Me audit](https://github.com/wamlat/prove2me-errors/blob/main/audit-data.json).

Each problem ID links to its [catalog record](catalog.jsonl). The evidence column shows a witness or a proof method. **First run** gives the earliest of the two frozen LeanDiff runs that found the issue. The v3.0 run verified every row.

## Vacuously true (6)

| Problem ID | Finding | Witness or proof method | First run |
| --- | --- | --- | --- |
| [`lean_workbook_plus_7492`](catalog.jsonl#L18) | Vacuous | `grind` | v2.0 |
| [`lean_workbook_plus_26685`](catalog.jsonl#L53) · [Lean](repros/lean_workbook_plus_26685.lean) | Vacuous | `linarith` | v2.0 |
| [`lean_workbook_plus_43357`](catalog.jsonl#L96) | Vacuous | `aesop` | v2.0 |
| [`lean_workbook_plus_44473`](catalog.jsonl#L98) | Vacuous | `grind` | v2.0 |
| [`lean_workbook_plus_51990`](catalog.jsonl#L107) | Vacuous | `omega` | v2.0 |
| [`lean_workbook_plus_79997`](catalog.jsonl#L180) | Vacuous | `grind` | v2.0 |

## Refuted (181)

| Problem ID | Finding | Witness or proof method | First run |
| --- | --- | --- | --- |
| [`lean_workbook_plus_74`](catalog.jsonl#L1) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_350`](catalog.jsonl#L2) | False | `n := 1` | v2.0 |
| [`lean_workbook_plus_464`](catalog.jsonl#L3) | False | `x := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_726`](catalog.jsonl#L4) | False | `a := (0 : ℝ), b := (1 : ℝ), c := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_772`](catalog.jsonl#L5) | False | `a := (0 : ℝ), b := (6 : ℝ), c := (-6 : ℝ), x := 0 + 6 + -6` | **v3.0** |
| [`lean_workbook_plus_1854`](catalog.jsonl#L6) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_2552`](catalog.jsonl#L7) | False | `n := 0, x := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_3248`](catalog.jsonl#L8) | False | `n := 1, A := (1 : ℝ), B := (1 : ℝ), a := (fun _ : ℕ => (1 : ℝ)), b := (fun _ : ℕ => (1 : ℝ))` | v2.0 |
| [`lean_workbook_plus_3617`](catalog.jsonl#L9) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_3783`](catalog.jsonl#L10) | False | `p := (0 : ℝ), q := (0 : ℝ), r := (0 : ℝ), s := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_4117`](catalog.jsonl#L11) | False | `a := (0 : ℝ), b := (1 : ℝ), c := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_5014`](catalog.jsonl#L12) | False | `x := (0 : ℝ), y := (6 : ℝ), z := (6 : ℝ)` | v2.0 |
| [`lean_workbook_plus_5075`](catalog.jsonl#L13) | False | `x := 0, y := 0, z := 2` | v2.0 |
| [`lean_workbook_plus_5383`](catalog.jsonl#L14) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_6175`](catalog.jsonl#L15) | False | `x := (0 : ℝ), n := 1` | v2.0 |
| [`lean_workbook_plus_7104`](catalog.jsonl#L16) | False | `x := (0 : ℝ), y := (-1 : ℝ), z := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_7455`](catalog.jsonl#L17) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (3 : ℝ)` | v2.0 |
| [`lean_workbook_plus_8675`](catalog.jsonl#L19) | False | `n := 1, p := 2` | v2.0 |
| [`lean_workbook_plus_9287`](catalog.jsonl#L20) | False | `x := (0 : ℝ), y := (0 : ℝ), z := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_9329`](catalog.jsonl#L21) | False | `A := (∅ : Finset ℕ), a := 0, b := 0` | v2.0 |
| [`lean_workbook_plus_9508`](catalog.jsonl#L22) | False | `a := (0 : ℝ), b := (1 : ℝ), c := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_9545`](catalog.jsonl#L23) | False | `a := (0 : ℝ), b := (1 : ℝ), c := (2 : ℝ)` | v2.0 |
| [`lean_workbook_plus_9961`](catalog.jsonl#L24) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_10328`](catalog.jsonl#L25) | False | `X := 1` | v2.0 |
| [`lean_workbook_plus_10641`](catalog.jsonl#L26) | False | `a := (-1 : ℝ), b := (0 : ℝ), c := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_11959`](catalog.jsonl#L27) | False | `a := 1, b := 4` | v2.0 |
| [`lean_workbook_plus_12240`](catalog.jsonl#L28) | False | `a := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_12704`](catalog.jsonl#L29) | False | `s := (0 : ℝ), a := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_12833`](catalog.jsonl#L30) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_13577`](catalog.jsonl#L31) | False | `n := 1, x := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_13970`](catalog.jsonl#L32) | False | `r := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_14322`](catalog.jsonl#L33) | False | `n := (11 : ℤ)` | v2.0 |
| [`lean_workbook_plus_14592`](catalog.jsonl#L34) | False | `k := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_14662`](catalog.jsonl#L35) | False | `a := (0 : ℝ), b := (1 : ℝ), R := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_14953`](catalog.jsonl#L36) | False | `x := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_15396`](catalog.jsonl#L37) | False | `x := (0 : ℝ), y := (-1 : ℝ), z := (2 : ℝ)` | v2.0 |
| [`lean_workbook_plus_15906`](catalog.jsonl#L38) | False | `F := 0` | v2.0 |
| [`lean_workbook_plus_16299`](catalog.jsonl#L39) | False | `b := (0 : ℝ), c := (0 : ℝ), k := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_16334`](catalog.jsonl#L40) | False | `a := (-1 : ℝ), b := (0 : ℝ), c := (1 / 2 : ℝ)` | v2.0 |
| [`lean_workbook_plus_16544`](catalog.jsonl#L41) | False | `a := (0 : ℝ), b := (1 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_17477`](catalog.jsonl#L42) | False | `a := (fun _ => 1), n := 1` | v2.0 |
| [`lean_workbook_plus_19528`](catalog.jsonl#L43) | False | `a := 1, b := 2, c := 3` | v2.0 |
| [`lean_workbook_plus_20033`](catalog.jsonl#L44) | False | `a := (1 : ℝ), b := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_20181`](catalog.jsonl#L45) | False | `n := 0` | v2.0 |
| [`lean_workbook_plus_20517`](catalog.jsonl#L46) | False | `a := (0 : ℝ), b := (-1 : ℝ), c := (-4 : ℝ)` | v2.0 |
| [`lean_workbook_plus_20758`](catalog.jsonl#L47) | False | `a := (0 : ℝ), b := (-1 : ℝ), c := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_21174`](catalog.jsonl#L48) | False | `r := (fun _ : ℝ => 0)` | v2.0 |
| [`lean_workbook_plus_23086`](catalog.jsonl#L49) | False | `a := 0, b := 0, n := 0` | v2.0 |
| [`lean_workbook_plus_24050`](catalog.jsonl#L50) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (16 : ℝ), d := (-16 : ℝ)` | v2.0 |
| [`lean_workbook_plus_24164`](catalog.jsonl#L51) | False | `A := (0 : ℝ), B := (0 : ℝ), C := (0 : ℝ), w_a := (0 : ℝ), w_b := (0 : ℝ), w_c := (0 : ℝ), T := (0 : ℝ), s := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_25313`](catalog.jsonl#L52) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_27460`](catalog.jsonl#L54) | False | `n := 0, a := 0` | v2.0 |
| [`lean_workbook_plus_27535`](catalog.jsonl#L55) | False | `n := 3` | v2.0 |
| [`lean_workbook_plus_28043`](catalog.jsonl#L56) | False | `N := 1` | v2.0 |
| [`lean_workbook_plus_28361`](catalog.jsonl#L57) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_28534`](catalog.jsonl#L58) | False | `y := 0` | v2.0 |
| [`lean_workbook_plus_28657`](catalog.jsonl#L59) | False | `f := (fun _ : ℝ => 0), x := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_28785`](catalog.jsonl#L60) | False | `a := (1 : ℝ), b := (1 / 2 : ℝ)` | v2.0 |
| [`lean_workbook_plus_28864`](catalog.jsonl#L61) | False | `x := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_29256`](catalog.jsonl#L62) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_29444`](catalog.jsonl#L63) | False | `x := (0 : ℤ)` | v2.0 |
| [`lean_workbook_plus_30161`](catalog.jsonl#L64) | False | `x := (0 : ℝ), y := (1 : ℝ), z := (-5 : ℝ)` | v2.0 |
| [`lean_workbook_plus_30595`](catalog.jsonl#L65) | False | `x := (1 : ℝ), y := (1 : ℝ), z := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_31365`](catalog.jsonl#L66) | False | `r := (1 : ℝ), θ := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_31946`](catalog.jsonl#L67) | False | `n := 3` | v2.0 |
| [`lean_workbook_plus_31979`](catalog.jsonl#L68) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_32177`](catalog.jsonl#L69) | False | `a := (0 : ℝ), b := (1 : ℝ), n := 0` | v2.0 |
| [`lean_workbook_plus_32530`](catalog.jsonl#L70) | False | `x := 6` | v2.0 |
| [`lean_workbook_plus_32914`](catalog.jsonl#L71) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (1 / 2 : ℝ)` | v2.0 |
| [`lean_workbook_plus_33065`](catalog.jsonl#L72) | False | `p := (1 : ℝ), q := (1 : ℝ), r := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_33082`](catalog.jsonl#L73) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_33092`](catalog.jsonl#L74) | False | `x := (0 : ℝ), y := (0 : ℝ), z := (1 / 2 : ℝ)` | v2.0 |
| [`lean_workbook_plus_34687`](catalog.jsonl#L75) | False | `t := (1 : ℝ), x := (-1 ^ 4 + 2 * 1 ^ 2 + 8) / 27` | **v3.0** |
| [`lean_workbook_plus_34760`](catalog.jsonl#L76) | False | `x := (1 : ℝ), y := (-1 : ℝ), z := (1 / 2 : ℝ)` | v2.0 |
| [`lean_workbook_plus_35093`](catalog.jsonl#L77) | False | `a := (0 : ℝ), b := (1 : ℝ), c := (3 : ℝ)` | v2.0 |
| [`lean_workbook_plus_35382`](catalog.jsonl#L78) | False | `a := (0 : ℝ), b := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_35697`](catalog.jsonl#L79) | False | `a := (0 : ℝ), b := (1 : ℝ), c := (-3 : ℝ)` | v2.0 |
| [`lean_workbook_plus_36211`](catalog.jsonl#L80) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_36347`](catalog.jsonl#L81) | False | `k := 0` | v2.0 |
| [`lean_workbook_plus_36463`](catalog.jsonl#L82) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ), u := (0 : ℝ), v := (0 : ℝ), w := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_37056`](catalog.jsonl#L83) | False | `x := 3, y := 4` | v2.0 |
| [`lean_workbook_plus_37093`](catalog.jsonl#L84) | False | `a := 0, b := 0, c := 1` | v2.0 |
| [`lean_workbook_plus_38427`](catalog.jsonl#L85) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_38469`](catalog.jsonl#L86) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_39321`](catalog.jsonl#L87) | False | `a := (0 : ℝ), b := (1 : ℝ), c := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_40319`](catalog.jsonl#L88) | False | `x := (1 : ℝ), y := (2 : ℝ)` | v2.0 |
| [`lean_workbook_plus_40857`](catalog.jsonl#L89) | False | `x := (-1 : ℝ), y := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_41114`](catalog.jsonl#L90) | False | `x := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_42081`](catalog.jsonl#L91) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_42245`](catalog.jsonl#L92) | False | `t := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_42247`](catalog.jsonl#L93) | False | `x := (0 : ℝ), y := (1 : ℝ), a := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_42487`](catalog.jsonl#L94) | False | `n := 0, a := 0` | v2.0 |
| [`lean_workbook_plus_42840`](catalog.jsonl#L95) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_43687`](catalog.jsonl#L97) | False | `a := (0 : ℝ), b := (5 : ℝ), c := (-4 : ℝ), p := 0 + 5 + -4, q := 0 * 5 + 5 * -4 + -4 * 0, r := 0 * 5 * -4` | **v3.0** |
| [`lean_workbook_plus_45508`](catalog.jsonl#L99) | False | `a := (1 : ℝ), b := (1 / 2 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_45745`](catalog.jsonl#L100) | False | `f := (fun _ : ℕ => (0 : ℝ)), n := 0` | v2.0 |
| [`lean_workbook_plus_46112`](catalog.jsonl#L101) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (3 : ℝ)` | v2.0 |
| [`lean_workbook_plus_46357`](catalog.jsonl#L102) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_47301`](catalog.jsonl#L103) | False | `x := (0 : ℝ), y := (0 : ℝ), z := (1 / 2 : ℝ)` | v2.0 |
| [`lean_workbook_plus_47400`](catalog.jsonl#L104) | False | `n := 1, x := (fun _ : ℕ => (1 : ℝ)), a := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_48944`](catalog.jsonl#L105) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (-2015 : ℝ)` | v2.0 |
| [`lean_workbook_plus_49797`](catalog.jsonl#L106) | False | `x := (0 : ℂ), w := Complex.I, u := (0 : ℂ)` | v2.0 |
| [`lean_workbook_plus_52350`](catalog.jsonl#L108) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_52383`](catalog.jsonl#L109) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_52757`](catalog.jsonl#L110) | False | `a := (1 : ℝ), b := (1 / 2 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_52994`](catalog.jsonl#L111) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_53225`](catalog.jsonl#L112) | False | `A := ∅` | v2.0 |
| [`lean_workbook_plus_53271`](catalog.jsonl#L113) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`lean_workbook_plus_53476`](catalog.jsonl#L114) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_53523`](catalog.jsonl#L115) | False | `a := 0` | v2.0 |
| [`lean_workbook_plus_53528`](catalog.jsonl#L116) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (3 : ℝ)` | v2.0 |
| [`lean_workbook_plus_53545`](catalog.jsonl#L117) | False | `f := (fun x => x), n := 1, g := (fun _ => 0)` | v2.0 |
| [`lean_workbook_plus_54987`](catalog.jsonl#L118) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_55069`](catalog.jsonl#L119) | False | `x := (0 : ℝ), y := (0 : ℝ), z := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_55108`](catalog.jsonl#L120) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_55255`](catalog.jsonl#L121) | False | `n := 1` | v2.0 |
| [`lean_workbook_plus_55461`](catalog.jsonl#L122) | False | `x := 0` | v2.0 |
| [`lean_workbook_plus_55518`](catalog.jsonl#L123) | False | `f := (fun x : ℝ => x ^ 2), x := (1 / 2 : ℝ)` | v2.0 |
| [`lean_workbook_plus_56498`](catalog.jsonl#L124) | False | `y := (1 : ℂ)` | v2.0 |
| [`lean_workbook_plus_56626`](catalog.jsonl#L125) | False | `a := (0 : ℝ), b := (1 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_56985`](catalog.jsonl#L126) | False | `m := (0 : ℝ), a := (1 : ℝ), b := (1 : ℝ), c := (1 : ℝ), k := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_57080`](catalog.jsonl#L127) | False | `x := (0 : ℝ), y := (1 : ℝ), z := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_57733`](catalog.jsonl#L128) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_58028`](catalog.jsonl#L129) | False | `n := 1, a := (fun n : ℕ => (-1 : ℝ) ^ n)` | v2.0 |
| [`lean_workbook_plus_58082`](catalog.jsonl#L130) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_58446`](catalog.jsonl#L131) | False | `a₁ := (1 : ℝ), aₙ := (0 : ℝ), n := 0, d := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_58800`](catalog.jsonl#L132) | False | `x := (-1 : ℝ), y := (1 / 2 : ℝ), z := (1 / 2 : ℝ)` | v2.0 |
| [`lean_workbook_plus_58878`](catalog.jsonl#L133) | False | `a := (fun _ : ℕ => (0 : ℝ)), a0 := (0 : ℝ), a1 := (1 : ℝ), n := 0` | v2.0 |
| [`lean_workbook_plus_59598`](catalog.jsonl#L134) | False | `a := 0` | v2.0 |
| [`lean_workbook_plus_60142`](catalog.jsonl#L135) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_60258`](catalog.jsonl#L136) | False | `n := 2, m := 1, p := 3` | v2.0 |
| [`lean_workbook_plus_60515`](catalog.jsonl#L137) | False | `x := (0 : ℝ), y := (1 : ℝ), z := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_60952`](catalog.jsonl#L138) | False | `n := 0, t := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_61348`](catalog.jsonl#L139) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_61894`](catalog.jsonl#L140) | False | `n := 0` | v2.0 |
| [`lean_workbook_plus_62070`](catalog.jsonl#L141) | False | `n := 2` | v2.0 |
| [`lean_workbook_plus_62402`](catalog.jsonl#L142) | False | `x := (0 : ℝ), y := (1 : ℝ), z := (-3 : ℝ)` | v2.0 |
| [`lean_workbook_plus_64038`](catalog.jsonl#L143) | False | `x := (0 : ℝ), y := (0 : ℝ), z := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_64799`](catalog.jsonl#L144) | False | `θ := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_66317`](catalog.jsonl#L145) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_66540`](catalog.jsonl#L146) | False | `n := 1, a := (fun _ : ℕ => (1 : ℝ))` | v2.0 |
| [`lean_workbook_plus_66542`](catalog.jsonl#L147) | False | `a := (0 : ℝ), b := (1 : ℝ), c := (1 : ℝ), d := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_66616`](catalog.jsonl#L148) | False | `a := (-1 : ℤ)` | v2.0 |
| [`lean_workbook_plus_66698`](catalog.jsonl#L149) | False | `I := (0 : ℝ), m := 2` | v2.0 |
| [`lean_workbook_plus_67033`](catalog.jsonl#L150) | False | `x := (0 : ℝ), y := (1 : ℝ), z := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_69163`](catalog.jsonl#L151) | False | `α := (0 : ℝ), β := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_69329`](catalog.jsonl#L152) | False | `n := 0, k := 0` | v2.0 |
| [`lean_workbook_plus_69822`](catalog.jsonl#L153) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (67 : ℝ)` | v2.0 |
| [`lean_workbook_plus_70010`](catalog.jsonl#L154) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_70545`](catalog.jsonl#L155) | False | `p := 2, q := 3` | v2.0 |
| [`lean_workbook_plus_70702`](catalog.jsonl#L156) | False | `a := (fun _ : ℕ => (1 : ℝ)), b := (fun n : ℕ => (-1 : ℝ) ^ n), n := 3` | v2.0 |
| [`lean_workbook_plus_70776`](catalog.jsonl#L157) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_71118`](catalog.jsonl#L158) | False | `a := (0 : ℝ), b := (1 : ℝ), c := (-4 : ℝ)` | v2.0 |
| [`lean_workbook_plus_71121`](catalog.jsonl#L159) | False | `x := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_71482`](catalog.jsonl#L160) | False | `x := 1, m := 0, n := 0` | v2.0 |
| [`lean_workbook_plus_72384`](catalog.jsonl#L161) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ), d := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_72667`](catalog.jsonl#L162) | False | `a := (-1 : ℝ), b := (2 : ℝ)` | v2.0 |
| [`lean_workbook_plus_72845`](catalog.jsonl#L163) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_72848`](catalog.jsonl#L164) | False | `x := (0 : ℝ), y := (1 : ℝ), z := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_73147`](catalog.jsonl#L165) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_73975`](catalog.jsonl#L166) | False | `x := (0 : ℝ), y := (0 : ℝ), z := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_75392`](catalog.jsonl#L167) | False | `a := (fun n : ℕ => (-1 : ℝ) ^ n), n := 2` | v2.0 |
| [`lean_workbook_plus_75849`](catalog.jsonl#L168) | False | `n := 3` | v2.0 |
| [`lean_workbook_plus_75914`](catalog.jsonl#L169) | False | `a := (0 : ℝ), b := (1 : ℝ), c := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_76019`](catalog.jsonl#L170) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (1 : ℝ), d := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_77110`](catalog.jsonl#L171) | False | `a := (0 : ℝ), b := (1 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_77924`](catalog.jsonl#L172) | False | `x := (0 : ℝ), y := (-1 : ℝ), z := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_77993`](catalog.jsonl#L173) | False | `X := 0, f := 0 ^ 4 - 4 * 0 + 1` | **v3.0** |
| [`lean_workbook_plus_78047`](catalog.jsonl#L174) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_78104`](catalog.jsonl#L175) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_78697`](catalog.jsonl#L176) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (-1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_78907`](catalog.jsonl#L177) | False | `x := (0 : ℝ), y := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_79129`](catalog.jsonl#L178) | False | `x := (0 : ℝ), y := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_79131`](catalog.jsonl#L179) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ)` | v2.0 |
| [`lean_workbook_plus_80676`](catalog.jsonl#L181) | False | `x := 1` | v2.0 |
| [`lean_workbook_plus_81167`](catalog.jsonl#L182) | False | `grind (⊢ ¬S)` | v2.0 |
| [`lean_workbook_plus_81351`](catalog.jsonl#L183) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`lean_workbook_plus_81973`](catalog.jsonl#L184) | False | `n := 1, x := (fun _ : ℕ => (0 : ℝ))` | v2.0 |
| [`lean_workbook_plus_82149`](catalog.jsonl#L185) | False | `a := (0 : ℝ), b := (1 : ℝ), c := (3 : ℝ)` | v2.0 |
| [`lean_workbook_plus_82578`](catalog.jsonl#L186) | False | `a := (1 : ℝ), b := (1 / 2 : ℝ)` | v2.0 |
| [`lean_workbook_plus_82719`](catalog.jsonl#L187) | False | `x := (0 : ℝ), y := (0 : ℝ)` | v2.0 |

[All seven benchmarks](README.md) · [Sources and checksums](sources.json)
