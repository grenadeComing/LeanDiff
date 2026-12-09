# frozen-v2 字段迁移

| 字段 | v2 含义 | 受影响的消费者 |
|---|---|---|
| schema_version | CLI 比较结果和批处理记录为 2，包括批处理失败记录 | 读取历史 JSON 时缺失即为旧格式 |
| verdict | 新增 BOTH_TRUE；该标签持有 A ∧ B。直接等价与双真并存时仍可为 EQUIVALENT，双假优先显示 BOTH_FALSIFIED | scripts/llm_judge_prompts*.py 和使用 verdict 分流的脚本须区分真值与直接等价 |
| overall_status、has_overall_cert | 单侧证真（LEFT_PROVED_TRUE 或 RIGHT_PROVED_TRUE）、单侧反驳、单侧空真有对应状态和证书；一真一假可由两个相容的已核验事实合成 | 汇总未知数时检查实际 status；不等价计数须检查 INEQUIVALENT 及其证书 |
| a_implies_b、b_implies_a | PROVED 表示找到直接方向证明（含直接等价的投影）；PROVED_TRIVIALLY 表示方向由真值推出。单向状态用 A_IMPLIES_B_REVERSE_OPEN 或 B_IMPLIES_A_REVERSE_OPEN | 老脚本须同时认识旧方向代码和新状态 |
| logical_relation | 对两个方向分别给出 *_by_truth、*_proved_directly 与直接证书，可同时为真。equiv_cert 保存直接双向证书。只推翻某些层级时，真值层面的双向关系描述全称声明的有效性；具体适用层级见单侧证书 | 新的方向性和直接等价统计读取本层 |
| statement_truth | 两侧的最终证书、来源、是否特化、归一化是否回退，以及实际取得的见证及赋值。推导来源的 JSON 枚举为 derived_from_implication | standalone 来源用于单句搜索收益；全部已证假用于工具的反驳覆盖率 |
| s1_proved、s2_proved、s1_refuted、s2_refuted | 反映证据汇总后的真假，空真归入已真。*_refute_witness 允许为空；可推得否定而没有具体赋值 | 源自独立 sanity 的证据用 statement_truth.*.source 单独筛选 |
| method、certKind | method 对反驳类统一使用连字符；certKind 描述证书本身的模板 | 按方法分组的报表需迁移历史别名 |
| structural_diff | 汇总关系、残差和逐对应的部件关系与证书。所有对应被反驳须枚举非空且完整，每个对应有有效反驳证据 | 区分针对对应的证书和整句证书；归档的 frozen-v1 统计脚本保持原版本语义 |
| residual_* | 保留原有结构/逻辑目标及域内外。BOTH_TRUE 晋升前搜索已产生的残差信息继续保存在结构层 | 下游按 residual_target 和 residual_refute_status 检查，不从真假标签猜测目标 |

## 提交 2 和 3 的增量字段

| 字段 | 读取方式 |
|---|---|
| pass2_diag | 按查询与送验代入计数。leaf_sent 等于已证、已判假和未判定之和，完整证书另计。 |
| structural_diff.observation | 在 CLI JSON 中父字段为 structuralDiff。reason 使用英文枚举，左右各列变量、实例、前提与结论。 |
| structural_diff.{left,right}_decomposition_kernel_checked | 任一相关规范化或拆分步骤回退时为 false。批处理未进入比较时结构层可为空。 |

详见 [完整证据规格](../../V2_EVIDENCE.md) 和 [顶层优先级表](../../VERDICT_PRIORITY.tsv)。
