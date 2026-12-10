# 提交 1 验收协议

基线为 v1.0（公开提交 1b6097f，开发归档提交 4ca3089）。验证输入固定为原型已封存的 A 组 40、B 组 22 和 proofnetverif_valid_200_v2，不读混合划分归档。只在 v2-clean 的独立构建目录编译。依次通过合成单元测试、验证集语义检查、换序换分片检查和性能检查后停止，冻结及后续提交另行确认。

## 证据与结论

每张证书保留原始命题模板和层级范围。方向证书可从直接蕴含或直接等价的投影获得。单侧真假可来自独立检查、空真、共同输入下的证据、已核验的整句证书或由蕴含推得。用已知 A 和 A → B 证明 B，用 ¬B 和 A → B 证明 ¬A；交换左右同理。推导结果单独核验，来源标为由蕴含推得；不合成具体赋值。存在特例反驳足以反驳全称声明；不把两个特例的反驳写为所有层级的直接等价证书。未知没有证书。

| 事实（按优先级） | verdict |
|---|---|
| 空真证书 | 保留 VACUOUS_LEFT、VACUOUS_RIGHT 或 VACUOUS_BOTH；逻辑层另据另一侧真假报告双向、单侧或不等价 |
| 一真一假 | LEFT_TRUE_RIGHT_FALSE 或 RIGHT_TRUE_LEFT_FALSE |
| 两侧已假 | BOTH_FALSIFIED，同时保留直接证书 |
| 有直接等价，或有原命题两方向的直接证明并完成 Iff.intro 核验 | EQUIVALENT |
| 两侧已真 | BOTH_TRUE；附 A ∧ B 证书 |
| 一侧已假 | LEFT_FALSIFIED 或 RIGHT_FALSIFIED |
| 两方向均有证书，前件特化范围使其不能合成原始 Iff | BOTH_DIRECTIONS_PROVED；核验两个方向的合取，保留各自适用范围 |
| 只证出一个方向 | 保留方向枚举的旧代码；显示该方向已证、反向未决 |
| 其余 | UNKNOWN；各层保留已有事实以及针对特定目标的精确残差证据 |

每一方向分别标记直接证据和真值推论。直接等价可与双真、双假或结构差异并存。部件分离须有同一对应下的见证，结论分离须满足共同前提。仅证明两个整句都假、结论不相交、或抽象替换后的分离，均不算该对应被反驳。全体反驳要求非空且完整枚举。原有未决和单向结果的残差入口不应仅因双真摘要变化而丢失结构残差信息。精确残差保留目标、域内外和证书。

## 允许变化

在跑前固定以下类别，报告逐项附样本编号。双假优先；双真统一；单向措辞澄清；有证书的真值传播（正向证真及逆否证假，左右对称）；后来取得的反驳证书回填；总状态及方法同步；直接蕴含保留；双假或纯不相交不再计部件分离；保留已有具体分离见证；依固定 12M exact? 预算或预热产生的差异单列且需因果复核。其余实质变化列为禁止回归；不通过时不进入下一提交。既有文件和报告均不覆盖。实际反例赋值命中数与新增 ¬S 证书数分别统计。

## 运行条件

沿用冻结基准的 full-mathlib、6 分片、6 worker、关闭 downstream。valid_200_v2 端到端墙钟包含每个进程预热，同机同参数交替对照，v2/frozen ≤1.20。小组按 valid_200_v2 输入顺序取前 6 条 OK 样本，比较单分片顺序和倒序两分片的全部语义字段及证书，排除耗时和无语义的行序。先运行 Test.lean 和新增合成用例，再运行三组验证。记录 SHA-256、源码树/补丁、二进制、参数、实际进程退出状态与运行结果。

## 字段迁移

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
| structural_diff | 汇总关系、残差和逐对应的部件关系与证书。所有对应被反驳须枚举非空且完整，每个对应有有效反驳证据 | 区分针对对应的证书和整句证书；归档的 v1.0 统计脚本保持原版本语义 |
| residual_* | 保留原有结构/逻辑目标及域内外。BOTH_TRUE 晋升前搜索已产生的残差信息继续保存在结构层 | 下游按 residual_target 和 residual_refute_status 检查，不从真假标签猜测目标 |

## 后续事项

- 提交 2 的新候选仅使用验证划分衡量。B 组残差对照固定为仅启用最终残差反驳；部件第二轮和全部入口另行观测。
- 提交 3 补充未对齐时的中立观察和原因。此处没有冻结 v2。

## 汇总加固

VERDICT_PRIORITY.tsv 是顶层 verdict 的有序规格表。星号接受任一侧状态，各行按顺序匹配。pair 代表与当前两侧状态相应、已通过内核核验的合取证书；both_dir 代表两个方向的合取证书。测试穷举两个四值状态和十个证书位，包括运行时不会出现的组合。JSON 的四个状态值沿用提交 1。机器来源枚举为 standalone、vacuity、whole_statement 和 derived_from_implication。

universe_mismatch_inferences 是本次整句汇总中，因宇宙层级不兼容而放弃的不同推论数。正向证真和逆否证假按方向、蕴含定理及已知单句定理去重。尝试从两个方向构造原命题的 Iff 时，原定理结构匹配、宇宙实例不同也记一次。普通模板不匹配、缺证书、内核核验失败各有独立含义，均不计入。未进入汇总的批处理行输出 null。

## 提交 2 的来源与搜索诊断

statement_truth 的 source 枚举为 standalone、vacuity、whole_statement、derived_from_implication，未知时为 null。提交 1 的中文枚举“由蕴含推得”对应 derived_from_implication。赋值字段保留 Lean 原始写法。第二轮命中在见证中逐变量标为 [pass2: 变量=来源]，来源使用固定英语枚举。类型种子最多四个，按绑定变量类型、目标表达式的出现顺序取得；另外尝试 Unit 和 Empty。类型之间的等式不用于强制赋值。

pass2_diag 的 leaf_sent 等于 leaf_proved、leaf_disproved 和 leaf_unresolved 之和（正常完成的查询）。leaf_disproved 只统计地面验证时获得否定证明的代入；其余失败代入在 unresolved_assignments 中保留，其 queryId 指向 unresolved_goals 中同号量化目标。一个命中可以用到多个新变量来源，来源赋值次数与证书张数分别统计。cert_lift_failed 单独记录地面成功后的证书提升失败。


## 提交 3 的结构观察

在 CLI JSON 的 `structuralDiff` 和批处理的 `structural_diff` 中，`observation` 给出实际用于对齐的两侧命题。每侧保留对象变量与类型、实例、具名的前提和结论。显示中的名字和类型来自同一局部上下文。原始命题的 elaboration 字段继续保留规范化前的形式。对应已建立时 observation 为 null；整句提前返回且没有对齐时，仅说明枚举未启动。两个 `*_decomposition_kernel_checked` 布尔值指明从原句规范化到分解合约的路径是否经过核验。规范化或合约拆分任何一处回退都为 false。没有比较结果的行沿用原有的空结构层。

| reason | 枚举情况及含义 |
|---|---|
| object_variable_count_mismatch | 两侧对象数量不同，实例单列 |
| premise_proof_dependency | 变量类型、前提类型或结论引用了前提的证明项，由 depends_on_premise_proofs 列出涉及的证明名 |
| no_type_compatible_mapping | 引擎已穷尽本次生成的宇宙、类型和实例对应范围 |
| search_budget_exhausted | 对应为空且枚举被截断 |
| alignment_not_attempted | 对应枚举未启动，例如空真分支 |

`enumeration_exhausted` 分别以 true、false、null 表示枚举已完成、被截断、未启动。原有的 `all_alignments_complete` 同时要求至少一个对应，仍用于原口径的覆盖率计算。
