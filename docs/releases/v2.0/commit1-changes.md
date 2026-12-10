# 提交 1 的验证样本变化

下表按验证组分别计数。同一样本可以触发多条规则。完整旧值、新值和逐字段编号另见 audit.json、all-field-differences.json。

## A（40 条）

| 变化类别 | 条数 | 样本编号 |
|---|---:|---|
| 整体状态与事实同步 | 17 | orig_vs_ver_013, orig_vs_ver_019, orig_vs_ver_024, orig_vs_ver_036, orig_vs_ver_038, orig_vs_ver_074, orig_vs_ver_087, orig_vs_ver_091, orig_vs_ver_123, orig_vs_ver_128, orig_vs_ver_138, orig_vs_ver_163, orig_vs_ver_170, orig_vs_ver_176, orig_vs_ver_177, orig_vs_ver_179, orig_vs_ver_180 |

| 顶层 verdict 变化 | 冻结版 | 提交 1 | 左右两侧的证据来源 |
|---|---|---|---|
| 本组顶层结论均相同 | — | — | — |

| 由蕴含推得的事实 | 侧别 | 单句状态 | 证书类型 | 具体赋值数 |
|---|---|---|---|---:|
| 本组无此来源 | — | — | — | 0 |

## B（22 条）

| 变化类别 | 条数 | 样本编号 |
|---|---:|---|
| 整体状态与事实同步 | 10 | orig_vs_ver_004, orig_vs_ver_047, orig_vs_ver_052, orig_vs_ver_123, orig_vs_ver_128, orig_vs_ver_148, orig_vs_ver_170, orig_vs_ver_176, orig_vs_ver_177, orig_vs_ver_180 |
| 双真证书汇总 | 1 | orig_vs_ver_148 |
| 方法或摘要来源变化 | 1 | orig_vs_ver_148 |

| 顶层 verdict 变化 | 冻结版 | 提交 1 | 左右两侧的证据来源 |
|---|---|---|---|
| orig_vs_ver_148 | IMPLIES_LEFT_ONLY | BOTH_TRUE | standalone / standalone |

| 由蕴含推得的事实 | 侧别 | 单句状态 | 证书类型 | 具体赋值数 |
|---|---|---|---|---:|
| 本组无此来源 | — | — | — | 0 |

## valid_200_v2（200 条）

| 变化类别 | 条数 | 样本编号 |
|---|---:|---|
| 整体状态与事实同步 | 45 | valid_0950, valid_0686, valid_1964, valid_2103, valid_0847, valid_0846, valid_0837, valid_1008, valid_0387, valid_0555, valid_0439, valid_1760, valid_0894, valid_0683, valid_0909, valid_1902, valid_2105, valid_1086, valid_0117, valid_1742, valid_0411, valid_0469, valid_0547, valid_0881, valid_0260, valid_1390, valid_0582, valid_1237, valid_1591, valid_1171, valid_0169, valid_0784, valid_0440, valid_1471, valid_2126, valid_1703, valid_0520, valid_1056, valid_1345, valid_1850, valid_0344, valid_1663, valid_0125, valid_2206, valid_1845 |
| 双真证书汇总 | 2 | valid_1008, valid_2105 |
| 方法或摘要来源变化 | 10 | valid_1008, valid_0439, valid_0683, valid_0909, valid_2105, valid_1742, valid_1390, valid_1171, valid_0520, valid_1056 |
| 由蕴含推得 | 1 | valid_2105 |
| 方向证据变化 | 2 | valid_1742, valid_0517 |
| 部件和对齐证据变化（逐条复核） | 4 | valid_1422, valid_1390, valid_0422, valid_0520 |

| 顶层 verdict 变化 | 冻结版 | 提交 1 | 左右两侧的证据来源 |
|---|---|---|---|
| valid_1008 | IMPLIES_LEFT_ONLY | BOTH_TRUE | standalone / standalone |
| valid_2105 | IMPLIES_RIGHT_ONLY | BOTH_TRUE | 由蕴含推得 / standalone |

| 由蕴含推得的事实 | 侧别 | 单句状态 | 证书类型 | 具体赋值数 |
|---|---|---|---|---:|
| valid_2105 | left | PROVED_TRUE | true_from_implication | 0 |
