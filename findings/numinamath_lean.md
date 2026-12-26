# NuminaMath-LEAN

We sampled 800 automatic and 200 human formalizations from [NuminaMath-LEAN](https://huggingface.co/datasets/AI-MO/NuminaMath-LEAN) with seed 42. Both tools checked 929 statements. LeanDiff v3.0 refuted **56** and found **ten** with contradictory assumptions. Eight of the ten were automatic formalizations with upstream proofs.

[Two more refutations](additional.jsonl#L1-L2) fall outside this comparison because the baseline did not complete those checks. The tables use the upstream UUIDs.

Each problem ID links to its [catalog record](catalog.jsonl). The evidence column shows a witness or a proof method. **First run** gives the earliest of the two frozen LeanDiff runs that found the issue. The v3.0 run verified every row.

## Automatic formalizations (64)

| Problem ID | Finding | Witness or proof method | First run |
| --- | --- | --- | --- |
| [`0112610c-0e14-515e-97c0-7495a8cbd0f6`](catalog.jsonl#L188) | False | `a := (0 : ℤ), b := (0 : ℤ), x := 0` | v2.0 |
| [`03060939-ac61-5b02-a0f7-4d3825282153`](catalog.jsonl#L189) | False | `n := 0, k := 0` | v2.0 |
| [`03bec13d-7c50-580c-9060-1a9437db989a`](catalog.jsonl#L190) | False | `M := 1, v := 1` | v2.0 |
| [`10b720a9-5550-53b2-8c08-4b5f825edd3c`](catalog.jsonl#L191) | False | `n := 1, k := 0` | v2.0 |
| [`15bdf149-8eee-575d-a638-e66b9d7a83c8`](catalog.jsonl#L192) | False | `t := (1 : ℝ), a := (2 : ℝ)` | v2.0 |
| [`1627dc9e-3c95-5929-9691-5f5e6864df63`](catalog.jsonl#L193) | False | `norm_num (⊢ ¬S)` | v2.0 |
| [`1b0f059f-4490-573e-a446-e3b1e14a4fbb`](catalog.jsonl#L194) | False | `v := (1 : ℝ), t := 18 / 3600, l := 30 * 15.8 + 29 * 1.2 + 10` | **v3.0** |
| [`236a17e4-1c98-5c97-90fb-16fd40809211`](catalog.jsonl#L195) | False | `a := (2 : ℤ), b := (1 : ℤ)` | v2.0 |
| [`2d6e7e16-d362-522a-9a93-8bcf5d45f10b`](catalog.jsonl#L196) | Vacuous | `grind` | v2.0 |
| [`3159c905-97ac-5143-a08f-16be185537da`](catalog.jsonl#L197) | False | `n := 0, a := 2 ^ (2 * 0 + 2) * 7 ^ (0 + 3) + 11 * 2 ^ (2 * 0 + 5) * 7 ^ 0 + 2 ^ (2 * 0) * 7 ^ (0 + 3) - 27 * 2 ^ (2 * 0 + 1) * 7 ^ 0, b := 2 ^ (2 * 0 + 1) * 7 ^ (0 + 2) + 11 * 2 ^ (2 * 0 + 4) * 7 ^ 0 + 2 ^ (2 * 0) * 7 ^ (0 + 2) - 27 * 2 ^ (2 * 0 + 1) * 7 ^ 0` | v2.0 |
| [`3429978c-14d5-5307-8c34-9dbb42112d12`](catalog.jsonl#L198) | False | `a := (0 : ℝ), b := (1 : ℝ), c := (1 : ℝ), d := (1 : ℝ)` | v2.0 |
| [`3446f9d1-4fc5-5f0d-9607-71eff557547c`](catalog.jsonl#L199) | False | `x := (0 : ℝ), y := (-2013 : ℝ), a := (0 : ℝ), b := (2013 : ℝ), c := (0 : ℝ), d := 0 + 0, e := 2013 + 0, f := 0 + 0 + -2013` | **v3.0** |
| [`3f160cfd-3da7-55a1-8166-ee3642b547b6`](catalog.jsonl#L200) | False | `a := 0, b := 0, c := 0, d := 130, e := 7, f := 0, g := 140, h := 0` | v2.0 |
| [`44cd2566-b2d5-596d-864b-c1660af152dc`](catalog.jsonl#L201) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`452179bc-c13e-5fa1-a63a-0d0b47c536c7`](catalog.jsonl#L202) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`45f1daf3-9c0d-57eb-9059-1cb95bfa1cfb`](catalog.jsonl#L203) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (1 : ℝ)` | v2.0 |
| [`46263b5c-1b8f-56f3-b3e0-9ac6b1908417`](catalog.jsonl#L204) | False | `env_forward_saturate (⊢ ¬S)` | v2.0 |
| [`492bff00-3b7b-5b38-979e-1208b5493f47`](catalog.jsonl#L205) | False | `a := (1 : ℝ), x := (0 : ℝ), p := 0, q := 0, n := 0` | v2.0 |
| [`49947b9e-c2ec-5739-90e5-60305bb08a38`](catalog.jsonl#L206) | False | `x := (9 : ℝ)` | v2.0 |
| [`4e19c36e-b5a9-5ea6-93bc-a554e33bfc39`](catalog.jsonl#L207) | False | `n := 6` | v2.0 |
| [`4ef5a977-9c04-59fe-bbd1-ef56534db0ac`](catalog.jsonl#L208) | Vacuous | `norm_num` | v2.0 |
| [`5796845b-be4e-534f-8b3f-0a1c61a40c21`](catalog.jsonl#L209) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`5989657d-bc89-59d9-ab3b-fe49d8b1fb14`](catalog.jsonl#L210) | False | `a := 0, b := 0, n := 2, p := 2` | v2.0 |
| [`65047e57-a246-5c2d-9562-75fadb463566`](catalog.jsonl#L211) | False | `h := (40 : ℝ), ρ_w := (1000 : ℝ), ρ_o := (700 : ℝ)` | v2.0 |
| [`65740aa9-4bea-531e-96a3-6b760888acff`](catalog.jsonl#L212) | False | `π := (0 : ℝ), r := (1 : ℝ)` | v2.0 |
| [`69956986-6c26-5d6d-bbac-a77eb4168139`](catalog.jsonl#L213) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`6c7c2107-7fb9-5824-a6fa-663bd2755711`](catalog.jsonl#L214) | False | `k := 0` | v2.0 |
| [`70cb1a5c-2be7-5303-8017-2779c14796a6`](catalog.jsonl#L215) | Vacuous | `linarith` | v2.0 |
| [`80dafc1d-d805-572e-94cd-45c5f3fb2ad9`](catalog.jsonl#L216) | False | `a := (1 : ℝ), b := (-1 : ℝ)` | v2.0 |
| [`815e283f-e43b-5bcd-9493-56122fbd1afe`](catalog.jsonl#L217) | False | `n := 1` | v2.0 |
| [`87779a69-cc34-5841-bd9e-17e3abed46f1`](catalog.jsonl#L218) | Vacuous | `omega` | v2.0 |
| [`8c87d8f7-27b5-544c-8c19-bd19be4db3dc`](catalog.jsonl#L219) | False | `a := ⊥` | v2.0 |
| [`8dbc8478-8a41-5c52-b2ed-11d70984f6f3`](catalog.jsonl#L220) | False | `k := 0, n := 1, a := (fun x => x)` | v2.0 |
| [`8dc0dafa-d0a0-5f15-8599-b88ea598b721`](catalog.jsonl#L221) | False | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ)` | v2.0 |
| [`8dfca926-a0c5-549a-9b5a-562f03bca843`](catalog.jsonl#L222) | False | `n := 0` | v2.0 |
| [`920bcd2d-ade5-5b0a-8d87-4f3214c43699`](catalog.jsonl#L223) | False | `a := 1, b := 0, c := 0` | v2.0 |
| [`925f721d-cfc1-5b1c-84c9-3b024e6b0d58`](catalog.jsonl#L224) | False | `norm_num (⊢ ¬S)` | v2.0 |
| [`94510257-d63a-5cbb-a740-1657216058cd`](catalog.jsonl#L225) | False | `norm_num (⊢ ¬S)` | v2.0 |
| [`a610064b-ba85-56c7-8fbb-46a9169e7f43`](catalog.jsonl#L226) | False | `X := 0, f := 0 ^ 4 + 0 ^ 3 + 0 ^ 2 + 0 + 1` | **v3.0** |
| [`a837b011-e225-5e64-9ac7-70e7b6481491`](catalog.jsonl#L227) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`aaea9842-9682-5334-a452-968eb9e57f00`](catalog.jsonl#L228) | False | `a := (0 : ℝ), b := (0 : ℝ), p := (1 : ℝ), q := (0 : ℝ)` | v2.0 |
| [`abe998ad-bec7-5537-8dc4-5de833d22d0a`](catalog.jsonl#L229) | False | `A := (1 / 2 : ℝ), B := (1 / 2 : ℝ)` | v2.0 |
| [`b119cf78-3cee-548f-91c6-fbd9cb4e415c`](catalog.jsonl#L230) | Vacuous | `decide` | v2.0 |
| [`b1cad91e-6956-5d30-8709-097c962c9b9a`](catalog.jsonl#L231) | False | `L := (1 : ℝ), a := (1 : ℝ), d := 4 / 3 * 1` | **v3.0** |
| [`b36a176f-96a3-5548-8760-cc5f546bd7c1`](catalog.jsonl#L232) | Vacuous | `grind` | v2.0 |
| [`b43e9dcb-2ca3-51e5-9cab-469fa7706716`](catalog.jsonl#L233) | False | `x := (1 : ℝ), y := (2 : ℝ)` | v2.0 |
| [`b928fcdc-7fa1-596e-8a26-66d41de0c4de`](catalog.jsonl#L234) | False | `x := (1 : ℝ)` | v2.0 |
| [`bd6577dc-d75b-5cf0-abac-06dfdfeba35f`](catalog.jsonl#L235) | Vacuous | `aesop` | v2.0 |
| [`c2262b14-e2f4-5836-bf48-561fe0b1b230`](catalog.jsonl#L237) | False | `α := (0 : ℝ)` | v2.0 |
| [`c9ea9440-ff7e-527f-a31e-fd4b09fc3661`](catalog.jsonl#L238) | False | `x := 0, y := 1` | v2.0 |
| [`cd34771d-8b9b-512b-9c2d-193eade30884`](catalog.jsonl#L239) | False | `p := 2, q := 3` | v2.0 |
| [`cee8625b-7e44-5bd2-8b12-4d823e7ecbbf`](catalog.jsonl#L240) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`d5152e59-7941-5501-9773-8192684c8bf4`](catalog.jsonl#L241) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`d5a9f3b7-ca2a-5932-a260-ff7b0f4124a1`](catalog.jsonl#L242) | False | `x := 2, π := 0` | v2.0 |
| [`d5ec058f-5160-5feb-8cd2-9d30c3f267a3`](catalog.jsonl#L243) | False | `n := 0` | v2.0 |
| [`d6fb3630-37fb-5640-a02e-69fca9cd8496`](catalog.jsonl#L244) | False | `p := 2, a := 1` | v2.0 |
| [`d8d309f6-4614-50b5-90ab-62b12df14f3c`](catalog.jsonl#L245) | Vacuous | `linarith` | v2.0 |
| [`db2570f9-b238-58b6-b5e6-da873a1640d3`](catalog.jsonl#L246) | False | `x := (2 : ℝ), y := (1 : ℝ)` | v2.0 |
| [`e7122349-a386-568e-bfea-71593c41b149`](catalog.jsonl#L247) | False | `n := 0` | v2.0 |
| [`eda4b2b7-95b4-5d62-a133-c87daeedf9b0`](catalog.jsonl#L249) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`f52c1cda-a721-5e95-99d0-a19c1262a75f`](catalog.jsonl#L250) | False | Proof of `¬S` (closed proposition) | v2.0 |
| [`fc529b76-6541-5f58-8d54-8e67a2f1ca2f`](catalog.jsonl#L251) | Vacuous | `norm_num` | v2.0 |
| [`ff660318-286b-5373-9707-bd5743c6d4bd`](catalog.jsonl#L252) | False | `l := (1 : ℝ)` | v2.0 |
| [`ffa68dad-0ad0-54c8-9caf-ec4697233e43`](catalog.jsonl#L253) | False | `n := 0` | v2.0 |

## Human formalizations (2)

| Problem ID | Finding | Witness or proof method | First run |
| --- | --- | --- | --- |
| [`bfddbf7e-2124-55a7-9088-523af0a1c05c`](catalog.jsonl#L236) | Vacuous | `grind` | v2.0 |
| [`ed202560-4aee-5280-887a-ffcc70aa36f9`](catalog.jsonl#L248) | False | `n := 0` | v2.0 |

[All seven benchmarks](README.md) · [Sources and checksums](sources.json)
