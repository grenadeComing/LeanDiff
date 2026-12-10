# LeanDiff v2 提交 2 验收

提交 `861fdcf`。功能对照为 `04e1fd7`，包含加固提交 `cdf0b94`。单元检查通过 73 项。

## 反驳和见证

### A 组原命题新增反驳 6/40

- `orig_vs_ver_018`，Axler|exercise_4_4。见证 `p := 0 [pass2: p=fallback_zero]`。
- `orig_vs_ver_019`，Axler|exercise_5_4。见证 `F := ZMod 2, V := ZMod 2, S := 0, T := 0, c := (0 : ZMod 2) [pass2: S=fallback_zero, T=fallback_zero]`。
- `orig_vs_ver_027`，Axler|exercise_7_14。见证 `𝕜 := ℝ, V := Unit, T := 0, l := (0 : ℝ), ε := (1 : ℝ) [pass2: 𝕜=ast_type, V=type_unit, T=fallback_zero]`。
- `orig_vs_ver_036`，Dummit-Foote|exercise_1_6_17。见证 `G := Equiv.Perm (Fin 3), f := fun g => g⁻¹, x := (1 : Equiv.Perm (Fin 3)), y := (1 : Equiv.Perm (Fin 3)) [pass2: f=equality_premise]`。
- `orig_vs_ver_038`，Dummit-Foote|exercise_2_4_4。见证 `G := Equiv.Perm (Fin 3), H := ⊥ [pass2: H=fallback_bottom]`。
- `orig_vs_ver_163`，Rudin|exercise_3_22。见证 `X := Empty, G := ⊥ [pass2: X=type_empty, G=fallback_bottom]`。

### B 组新增域内残差反驳 2/22

- `orig_vs_ver_123`，Munkres|exercise_26_11。见证 `X := Unit, A := ∅ [pass2: X=type_unit, A=container_set_empty]`。
- `orig_vs_ver_147`，Putnam|exercise_2020_b5。见证 `z := 0 [pass2: z=fallback_zero]`。

B 组单独开启最终残差反驳入口。残差文本、目标、精确性或构造状态发生变化的样本为 无。

## 结论与证书对照

| 组 | 顶层结论变化 | 部件关系变化 | 新增域内残差反驳 | 待复核项 |
|---|---:|---:|---:|---:|
| A | 6 | 0 | 0 | 0 |
| B | 0 | 0 | 2 | 0 |
| valid6 | 4 | 1 | 0 | 0 |

### A 的逐条变化

- `orig_vs_ver_018`，Axler|exercise_4_4。UNKNOWN → LEFT_FALSIFIED。变化字段 a_implies_b, cert_kind, has_cert, has_overall_cert, logical_relation, method, overall_cert_kind, overall_cert_theorem, overall_status, s1_refute_witness, s1_refuted, statement_truth, verdict, witnesses。
- `orig_vs_ver_019`，Axler|exercise_5_4。IMPLIES_LEFT_ONLY → LEFT_FALSIFIED。变化字段 cert_kind, logical_relation, method, overall_cert_kind, overall_cert_theorem, overall_status, s1_refute_witness, s1_refuted, statement_truth, verdict, witnesses。
- `orig_vs_ver_027`，Axler|exercise_7_14。UNKNOWN → LEFT_FALSIFIED。变化字段 a_implies_b, cert_kind, has_cert, has_overall_cert, logical_relation, method, overall_cert_kind, overall_cert_theorem, overall_status, s1_refute_witness, s1_refuted, statement_truth, verdict, witnesses。
- `orig_vs_ver_036`，Dummit-Foote|exercise_1_6_17。IMPLIES_LEFT_ONLY → LEFT_FALSIFIED。变化字段 cert_kind, logical_relation, method, overall_cert_kind, overall_cert_theorem, overall_status, s1_refute_witness, s1_refuted, statement_truth, verdict, witnesses。
- `orig_vs_ver_038`，Dummit-Foote|exercise_2_4_4。UNKNOWN → RIGHT_TRUE_LEFT_FALSE。变化字段 b_implies_a, cert_kind, has_cert, logical_relation, method, overall_cert_kind, overall_cert_theorem, overall_status, s1_refute_witness, s1_refuted, statement_truth, verdict, witnesses。
- `orig_vs_ver_163`，Rudin|exercise_3_22。IMPLIES_LEFT_ONLY → LEFT_FALSIFIED。变化字段 cert_kind, logical_relation, method, overall_cert_kind, overall_cert_theorem, overall_status, s1_refute_witness, s1_refuted, statement_truth, verdict, witnesses。

### B 的逐条变化

- `orig_vs_ver_123`，Munkres|exercise_26_11。变化字段 compact_lossy_ast_nodes, compact_lossy_ops, compact_lossy_stmt, has_compact_lossy_cert, has_residual_refute_cert, residual_refute_status, residual_refute_witness, residual_refuted, structural_diff。
- `orig_vs_ver_147`，Putnam|exercise_2020_b5。变化字段 compact_lossy_ast_nodes, compact_lossy_ops, compact_lossy_stmt, has_compact_lossy_cert, has_residual_refute_cert, residual_refute_status, residual_refute_witness, residual_refuted, structural_diff。

### valid6 的逐条变化

- `valid_1710`，Artin|exercise_11_4_6b。UNKNOWN → RIGHT_FALSIFIED。变化字段 b_implies_a, cert_kind, has_cert, has_overall_cert, logical_relation, method, overall_cert_kind, overall_cert_theorem, overall_status, s2_refute_witness, s2_refuted, statement_truth, verdict, witnesses。
- `valid_2169`，Putnam|exercise_2020_b5。UNKNOWN → RIGHT_FALSIFIED。变化字段 b_implies_a, cert_kind, has_cert, has_overall_cert, logical_relation, method, overall_cert_kind, overall_cert_theorem, overall_status, s2_refute_witness, s2_refuted, statement_truth, verdict, witnesses。
- `valid_0842`，Munkres|exercise_13_4b1。部件 NONE → SEPARATED_COMPONENTS。变化字段 alignment, all_alignments_refuted, contract_rel, has_contract_cert, structural_diff, witnesses。
- `valid_1931`，Munkres|exercise_27_4。UNKNOWN → RIGHT_FALSIFIED。变化字段 b_implies_a, cert_kind, has_cert, has_overall_cert, logical_relation, method, overall_cert_kind, overall_cert_theorem, overall_status, s2_refute_witness, s2_refuted, statement_truth, verdict, witnesses。
- `valid_1162`，Munkres|exercise_27_4。UNKNOWN → RIGHT_FALSIFIED。变化字段 b_implies_a, cert_kind, has_cert, has_overall_cert, logical_relation, method, overall_cert_kind, overall_cert_theorem, overall_status, s2_refute_witness, s2_refuted, statement_truth, verdict, witnesses。

## 搜索诊断

| 组 | 送验 | 证出 | 已判假 | 未判定 | 核验的最终证书 | 提升失败 |
|---|---:|---:|---:|---:|---:|---:|
| A | 479 | 6 | 41 | 432 | 6 | 0 |
| B | 254 | 2 | 19 | 233 | 2 | 0 |
| valid6 | 2537 | 5 | 198 | 2334 | 5 | 0 |

每项来源按参与赋值的变量计数。以下数字依次为地面验证成功 / 最终证书核验成功 / 未判定代入中出现的次数。同一证书可用到多个候选。

| 候选来源 | A | B | valid（6 路） |
|---|---:|---:|---:|
| `fallback_bottom` | 2 / 2 / 49 | 0 / 0 / 64 | 5 / 5 / 719 |
| `fallback_top` | 0 / 0 / 25 | 0 / 0 / 48 | 0 / 0 / 396 |
| `fallback_zero` | 4 / 4 / 96 | 1 / 1 / 39 | 1 / 1 / 402 |
| `fallback_one` | 0 / 0 / 85 | 0 / 0 / 39 | 0 / 0 / 300 |
| `fallback_empty` | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `fallback_set_univ` | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `fallback_default` | 0 / 0 / 8 | 0 / 0 / 0 | 0 / 0 / 50 |
| `fallback_identity` | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 66 |
| `fallback_const_zero` | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `fallback_const_one` | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `fallback_const_true` | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `fallback_const_false` | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `fallback_const_default` | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `container_set_empty` | 0 / 0 / 88 | 1 / 1 / 75 | 0 / 0 / 533 |
| `container_set_univ` | 0 / 0 / 96 | 0 / 0 / 63 | 0 / 0 / 543 |
| `container_set_singleton` | 0 / 0 / 68 | 0 / 0 / 0 | 0 / 0 / 255 |
| `container_finset_empty` | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `container_finset_univ` | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `container_finset_singleton` | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `container_list_empty` | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `container_list_singleton` | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `container_option_none` | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `container_option_some` | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `equality_premise` | 1 / 1 / 100 | 0 / 0 / 5 | 0 / 0 / 255 |
| `type_unit` | 1 / 1 / 65 | 1 / 1 / 77 | 5 / 5 / 701 |
| `type_empty` | 1 / 1 / 23 | 0 / 0 / 57 | 0 / 0 / 526 |
| `ast_type` | 1 / 1 / 116 | 0 / 0 / 0 | 0 / 0 / 183 |

## 分片一致性与性能

4 路与 6 路比对同一批 200 对。排除耗时和运行提交号后，有 0 条输出不同。
差异编号 无。

| 配置 | 全部样本墙钟时间（含预热） |
|---|---:|
| 861fdcf_component_off | 27.09 分钟 |
| 861fdcf_valid4 | 33.23 分钟 |
| 861fdcf_A | 13.24 分钟 |
| 4ca3089_valid6 | 20.83 分钟 |
| 861fdcf_B | 8.30 分钟 |
| 861fdcf_valid6 | 26.18 分钟 |
| 提交 1，6 路（已归档） | 19.90 分钟 |

同机 6 路相比冻结版变化 +25.7%，门槛为 +20%。
关闭部件第二轮用时 27.09 分钟，相比冻结版 +30.0%。同机顺序各测一次，全开相对关闭的墙钟差为 -54.17 秒。此次对照不足以把超限归因到部件入口。
开关部件入口后，已有语义字段发生变化的编号为 `valid_0842`。
- Munkres|exercise_13_4b1。部件开启时为 `SEPARATED_COMPONENTS`，关闭时为 `NONE`。见证 `domain: X := Unit, I := Unit, T := ⊥ [pass2: X=type_unit, I=type_unit, T=fallback_bottom]`。

154 条输入状态为 OK。逐题比较，有 130/154 条在 4 路运行时用时更短，两次耗时比值的中位数为 0.940。整批 4 路相对 6 路用时增加 26.9%。

## 通用兜底通过类型检查但验证未判定

下表每个完整代入只计一次。它要求至少一个变量使用 fallback 系列写法，并且地面目标未判定，已被证假的目标另列在上面的搜索诊断表。

| 组 | 含通用兜底的未判定代入 | 全部未判定代入 |
|---|---:|---:|
| A | 165 | 432 |
| B | 190 | 233 |
| valid6 | 1620 | 2334 |

各组使用的入口配置有所不同。四路复跑与六路使用同一批输入，命中数仅按六路计一次。

## 后续事项

当前耗时门槛仍为冻结版六路耗时的 120%。评审提示词脚本对单向标签与 BOTH_TRUE 的迁移已记入 worktree 的 docs/TODO.md。

冻结版可执行文件 SHA-256 为 `57e99cd3e289731300d15da5675cdaffb32e760e799b28ebeb1b257f0ff7c59b`。

仅使用预先归档的验证清单。所有未判定代入的值和目标保存在各版本 JSONL 的 pass2_diag 中。未判定表示现有验证过程没有定论。

## 验收决定

预定上限为同机 6 路端到端耗时增加 20%。冻结版 1249.74 秒，提交 2 1571.04 秒，实测增加 25.7%，超过上限。

项目负责人接受本次耗时超限，提交 2 通过，保留全部候选。兜底写法是按结构给出的通用边界值。验证集上未命中不代表其他题目用不上，增加的耗时是为保留这种通用性付出的成本。

可选优化已记入待办：候选尝试顺序、第二轮单个代入的证明预算。

验收状态 `accepted_with_timing_exception`。
