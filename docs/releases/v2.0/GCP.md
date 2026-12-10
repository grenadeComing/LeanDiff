# 在 GCP 从 v2.0 重跑 LeanDiff

从公开 tag 编译同一份内核、Mathlib 和单测。先复现三个已验收的验证集，再生成全量结果。本文给出可执行命令；仓库中的论文主表仍有自己的 v1.0 版本标识。

## 1. 准备 Linux VM 和锁定源码

下例使用 Bash、Ubuntu 24.04 x86-64、与历史补充实验同系列的 CPU VM。示例选 200 GB 启动盘以容纳 Mathlib 缓存、构建和分片日志。已有 VM 可直接从安装依赖开始。建机和存储会产生费用，本文档不启动实例。[Compute Engine 建机参数](https://docs.cloud.google.com/sdk/gcloud/reference/compute/instances/create)

```bash
# 操作者终端，先按项目设置 PROJECT 和 ZONE。
gcloud compute instances create leandiff-v2 --project="$PROJECT" --zone="$ZONE" \
  --machine-type=c2d-highcpu-56 --boot-disk-size=200GB \
  --image-project=ubuntu-os-cloud --image-family=ubuntu-2404-lts-amd64
gcloud compute ssh leandiff-v2 --project="$PROJECT" --zone="$ZONE"
```

```bash
# 以下在 VM 上运行
set -euo pipefail
sudo apt-get update
sudo apt-get install -y build-essential ca-certificates curl git python3 zstd
git clone --branch v2.0 --single-branch https://github.com/grenadeComing/LeanDiff.git
cd LeanDiff
git checkout --detach v2.0
test "$(git rev-parse HEAD)" = "cbaed0c378f163473fc88435883554ef3b25a26a"
test "$(git rev-parse HEAD)" = "$(git rev-parse 'v2.0^{commit}')"
export REPO="$PWD" REV="$(git rev-parse HEAD)"
# 从已固定的标签检出定位随源码一起发布的脚本和指纹。
driver=$(git ls-files 'scripts/*/check_regression.py')
manifest=$(git ls-files 'docs/releases/*/inputs.sha256')
test -f "$driver"
test -f "$manifest"
export DRIVERS="$REPO/$(dirname "$driver")"
export RELEASE_DATA="$REPO/$(dirname "$manifest")"
command -v elan >/dev/null || \
  curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install "$(cat lean-toolchain)"
lake exe cache get
lake build stat-diff stat-diff-test
lake env .lake/build/bin/stat-diff-test    # 79 个 [PASS]，退出码为 0
git diff --exit-code -- lake-manifest.json lean-toolchain lakefile.toml
export BIN="$REPO/.lake/build/bin/stat-diff"
export IN="$HOME/leandiff-inputs" OUT="$HOME/leandiff-runs/$REV"
mkdir -p "$IN" "$OUT"
{ git rev-parse HEAD; git rev-parse 'v2.0^{tree}'; lake env lean --version; \
  python3 -V; uname -a; lscpu; free -h; sha256sum "$BIN" lake-manifest.json; } > "$OUT/environment.txt"
```

`lean-toolchain` 锁定 Lean v4.36.0，`lake-manifest.json` 锁定 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。Linux 二进制保存它自己的哈希；跨平台复现检查使用逐题语义指纹。

## 2. 准备输入并校验

所有相对目标路径均从 VM 上的 `$IN`（默认为 `$HOME/leandiff-inputs`）算起。表中的文件名直接放在该目录下，Beyond Compilation 的四个文件保留 `beyond/` 子目录。公开仓库提供 SHA-256 和逐题验收指纹，数据从下表的实验归档或指定上游取得。[18 份输入的完整清单](inputs.sha256)

| 数据来源与版本 | 实验归档中的源目录 | VM 上的目标，相对于 `$IN/` |
|---|---|---|
| A、B 验收集，来自 367 对原命题与修正版的固定验证 ID，分别为 40、22 对 | `results/pass2_prototype/manifests/` | `group_a_valid_false_unrefuted_40.jsonl`、`group_b_valid_exact_unrefuted_22.jsonl` |
| 200 对固定回归集，取自 ProofNetVerif valid | `data/` | `proofnetverif_valid_200_v2.jsonl` |
| ProofNetVerif 全量 valid 2300 对、test 1452 对。冻结 JSONL 含 `nl_statement`。[上游 Parquet](https://huggingface.co/datasets/PAug/ProofNetVerif) | `data/` | `proofnetverif_valid_full.jsonl`、`proofnetverif_test_full.jsonl` |
| ProofNet-Verified，按题对齐的原命题、ProofNet# 和专家修正版；四份输入各 367 条。[上游固定版本](https://github.com/marcusm117/ProofNet-Verified/tree/57c4e00534b242138713909050dcaf2162e34c4b) | `data/stage1/` | `task2_single_{orig,sharp}_367.jsonl`、`task3_pair_{orig,sharp}_vs_verified_367.jsonl` |
| FormalRx-Test，从 5239 个 misaligned 样本按简单 header 和定理声明筛出 1776 对，修正版为参考侧。[上游固定版本](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/tree/94c1d649764473f694c85a88a5b9d3986c61b8a8) | `data/formalrx/` | `frx_simple_1776.jsonl` |
| 单句消融与外部对照，从 ProofNetVerif test 和 FormalRx 输入去重，各 4732 个命题；映射文件保留配对关系 | `results/postfreeze_supplement/inputs/` | `sanity_unique_stmts.jsonl`、`atp_unique_stmts.jsonl`、`manifest_map.json` |
| SemantEq-Verif，226 对，按下方命令补全 38 份候选并转换。[上游 v1.4.2](https://github.com/hlxr89/SemantEq/tree/3194756489eb3fd9986dd51ec86620e54424a00b) | 从上游重建或取同 SHA 的归档 | `semanteq_verif_226.jsonl` |
| Beyond Compilation，227 题及各题译文；数据包的 `release_manifest.json` 记录原始项目提交 `12495cea1e327be776ea3c428eeb64dca50095ec`。[已核对的数据包版本](https://huggingface.co/datasets/grenadeComing/beyond-compilation-benchmark/tree/a18ef128091a9800ba7a1160a4cbe949cf05c441) | 数据包内同名相对路径 | `beyond/benchmark/benchmark.jsonl`、`beyond/benchmark/known_issues.csv`、`beyond/translations/agent_outputs.jsonl`、`beyond/release_manifest.json` |

**已有整理好的 GCS 输入包。** 在 VM 上设置 `INPUT_GCS_PREFIX` 为包含上述文件的目录，例如 `gs://YOUR_BUCKET/leandiff/v2.0/inputs`，执行下面的命令后直接进行 SHA-256 校验。[Cloud Storage rsync](https://docs.cloud.google.com/sdk/gcloud/reference/storage/rsync)

```bash
gcloud storage rsync --recursive "${INPUT_GCS_PREFIX:?请设置输入目录的 gs:// 路径}" "$IN"
```

**使用已有实验归档。** 在 VM 上挂载或解包包含 `data/` 和 `results/` 的实验归档，将环境变量 `ARCHIVE` 设为归档根目录。以下命令复制表中 13 份归档文件，保留它们的原始字节。另外 5 份可从已锁定的公开版本取得。若手头只有父清单，A、B 和 200 对回归集可用后文的 ID 提取命令生成。

```bash
: "${ARCHIVE:?请设置已挂载实验归档的根目录}"
mkdir -p "$IN"
cp "$ARCHIVE"/data/proofnetverif_{valid_full,test_full,valid_200_v2}.jsonl "$IN/"
cp "$ARCHIVE"/data/stage1/task2_single_{orig,sharp}_367.jsonl "$IN/"
cp "$ARCHIVE"/data/stage1/task3_pair_{orig,sharp}_vs_verified_367.jsonl "$IN/"
cp "$ARCHIVE/data/formalrx/frx_simple_1776.jsonl" "$IN/"
cp "$ARCHIVE"/results/pass2_prototype/manifests/{group_a_valid_false_unrefuted_40,group_b_valid_exact_unrefuted_22}.jsonl "$IN/"
cp "$ARCHIVE"/results/postfreeze_supplement/inputs/{sanity_unique_stmts.jsonl,atp_unique_stmts.jsonl,manifest_map.json} "$IN/"
```

从 Hugging Face 的固定数据包版本下载 Beyond Compilation 的四份文件。

```bash
beyond_url=https://huggingface.co/datasets/grenadeComing/beyond-compilation-benchmark/resolve/a18ef128091a9800ba7a1160a4cbe949cf05c441
for rel in benchmark/benchmark.jsonl benchmark/known_issues.csv translations/agent_outputs.jsonl release_manifest.json; do
  dest="$IN/beyond/$rel"
  mkdir -p "$(dirname "$dest")"
  curl --fail --location --retry 3 "$beyond_url/$rel" --output "$dest"
done
```

```bash
# 取得 SemantEq 的 226 对并验证上游未随库分发的 38 份候选。
git clone --branch v1.4.2 --depth 1 https://github.com/hlxr89/SemantEq.git "$HOME/semanteq-v142"
test "$(git -C "$HOME/semanteq-v142" rev-parse HEAD)" = 3194756489eb3fd9986dd51ec86620e54424a00b
python3 "$HOME/semanteq-v142/test/semanteq_verif/fetch_second_formalizations.py"
python3 "$DRIVERS/convert_semanteq_verif.py" "$HOME/semanteq-v142/test/data/semanteq_verif.jsonl" "$IN/semanteq_verif_226.jsonl"
```

若只有 367 对原命题与修正版、以及 2300 条验证全集，下面从父清单按已冻结的 ID 顺序取原始行。三个派生文件已在发布准备时验证为逐字节相同。

```bash
python3 - <<'PYROWS'
import hashlib, json, os
from pathlib import Path
root = Path(os.environ["IN"])
spec = json.loads((Path(os.environ["RELEASE_DATA"]) / "regression.json").read_text())
for group, parent in (("A", "task3_pair_orig_vs_verified_367.jsonl"),
                      ("B", "task3_pair_orig_vs_verified_367.jsonl"),
                      ("valid6", "proofnetverif_valid_full.jsonl")):
    rows = {json.loads(line)["sample_id"]: line for line in (root/parent).read_bytes().splitlines(keepends=True)}
    item = spec[group]
    data = b"".join(rows[sid] for sid in item["rows"])
    assert hashlib.sha256(data).hexdigest() == item["input_sha256"]
    dest = root/item["input_file"]
    if dest.exists():
        assert dest.read_bytes() == data, dest
    else:
        dest.write_bytes(data)
PYROWS
```

在 VM 上从冻结标签读取预期 SHA-256。以下命令只读输入，在 `$OUT` 留存校验日志。使用第 1 节的 Bash 设置（含 `pipefail`），任一文件缺失或摘要不符都会返回非零。修复日志列出的输入后重新校验，再运行评测。

```bash
set -euo pipefail
manifest="$RELEASE_DATA/inputs.sha256"
# 全量重跑应看到 18 项 OK。
(cd "$IN" && sha256sum --strict --check "$manifest") | tee "$OUT/input-check-all.txt"
```

只复现 A、B 和 200 对回归集时，用下面的三文件检查代替全量校验，预期三项均为 `OK`。

```bash
set -euo pipefail
manifest="$RELEASE_DATA/inputs.sha256"
(cd "$IN" && grep -E '  (group_[ab]_valid_|proofnetverif_valid_200_v2)' "$manifest" \
  | sha256sum --strict --check -) | tee "$OUT/input-check-validation.txt"
```

上游原始数据与 LeanDiff 实验输入的字段、顺序或换行可能不同。核对失败时，按表取回相应归档文件或使用固定版本重新转换，保留标签中的预期摘要。

## 3. 先核对 A、B 和 200 对的复现结果

工作目录为 `$REPO`。所有配置使用完整 Mathlib，显式设置三个第二轮入口。验收关闭下游 prover。重复运行时给输出另起目录，便于比较同机相同负载的端到端时间。

```bash
export LEANDIFF_PASS2_SINGLE=1 LEANDIFF_PASS2_RESIDUAL=1 LEANDIFF_PASS2_COMPONENT=1
run_pairs() {
  local input="$1" label="$2" shards="$3" workers="$4"
  shift 4
  python3 "$DRIVERS/eval.py" --bin "$BIN" --lake-dir "$REPO" --commit "$REV" \
    --input "$IN/$input" --out "$OUT/$label.jsonl" --label "$label" \
    --full-mathlib --shards "$shards" --workers "$workers" "$@"
}
A=group_a_valid_false_unrefuted_40.jsonl
B=group_b_valid_exact_unrefuted_22.jsonl
V=proofnetverif_valid_200_v2.jsonl
LEANDIFF_PASS2_RESIDUAL=0 LEANDIFF_PASS2_COMPONENT=0 run_pairs "$A" A 6 6
LEANDIFF_PASS2_SINGLE=0 LEANDIFF_PASS2_COMPONENT=0 run_pairs "$B" B 6 6
run_pairs "$V" valid6 6 6
run_pairs "$V" valid4 4 4
verify_regressions() {
  local binary_sha
  test "$REV" = "cbaed0c378f163473fc88435883554ef3b25a26a" || return 1
  binary_sha=$(sha256sum "$BIN" | cut -d' ' -f1) || return 1
  python3 - "$OUT" "$REV" "$binary_sha" <<'PYMETA' || return 1
import hashlib, json, sys
from pathlib import Path
out, rev, binary_sha = sys.argv[1:]
for label in ("A", "B", "valid6", "valid4"):
    prefix = Path(out) / label
    meta = json.loads(prefix.with_name(label + "_meta.json").read_text())
    result_sha = hashlib.sha256(prefix.with_suffix(".jsonl").read_bytes()).hexdigest()
    if (meta["eval_commit"] != rev or meta["bin_sha256"] != binary_sha or
            meta["output_sha256"] != result_sha or meta["crash_event_count"] != 0):
        raise SystemExit(f"{label}: revision, binary, result checksum or crash count differs")
PYMETA
  python3 "$DRIVERS/check_regression.py" A "$IN/$A" "$OUT/A.jsonl" || return 1
  python3 "$DRIVERS/check_regression.py" B "$IN/$B" "$OUT/B.jsonl" || return 1
  python3 "$DRIVERS/check_regression.py" valid6 "$IN/$V" "$OUT/valid6.jsonl" || return 1
  python3 "$DRIVERS/check_regression.py" valid6 "$IN/$V" "$OUT/valid4.jsonl" || return 1
}
verify_regressions
```

预期四次检查均为零差异。检查输入 SHA、唯一 ID、完整 ID 集，以及包含结论、证书、见证、结构观察、诊断和输入状态的逐行指纹。仅排除 `elapsed_ms` 和 `eval_commit`。各组 `*_meta.json` 另查行数和崩溃数（验收基线为 0）。保留 JSONL、分片日志和 meta 便于逐项定位差异。[提交 3 验收报告](commit3.md)

## 4. 全量 LeanDiff 运行

以下命令承接前节的环境和函数。两组成对 ProofNet-Verified 输入沿用 Task 3 的完整 Mathlib 配置。PNV test 的冻结全量运行使用 30 片、最多同时 6 个 worker，打开下游 prover。PNV 全验证的 6/6 是本说明指定的运行配置。各数据集依次运行，计时包含各进程预热。

```bash
set -euo pipefail
verify_regressions || exit 1
run_pairs proofnetverif_valid_full.jsonl pnv_valid 6 6 --eval-downstream
run_pairs proofnetverif_test_full.jsonl pnv_test 30 6 --eval-downstream
for edition in orig sharp; do
  run_pairs "task3_pair_${edition}_vs_verified_367.jsonl" "task3_$edition" 4 4
  for k in 0 1 2 3; do
    lake env lean --run "$DRIVERS/sanity.lean" "$IN/task2_single_${edition}_367.jsonl" \
      "$OUT/task2_${edition}_$k.jsonl" "$k" 4
  done
done
python3 "$DRIVERS/watchdog.py" pairs --repo "$REPO" --input "$IN/frx_simple_1776.jsonl" \
  --out "$OUT/formalrx.jsonl" --shards 24 --timeout 2100
python3 "$DRIVERS/watchdog.py" pairs --repo "$REPO" --input "$IN/semanteq_verif_226.jsonl" \
  --out "$OUT/semanteq_verif.jsonl" --shards 16 --timeout 2100
python3 "$DRIVERS/watchdog.py" sanity --repo "$REPO" --input "$IN/sanity_unique_stmts.jsonl" \
  --out "$OUT/sanity_unique.jsonl" --shards 18 --timeout 120
```

两个 watchdog 成对任务均启用 `--full-mathlib --eval-downstream`。2100 秒为进程中连续两条结果之间的无进展上限，进程启动后首条多给 90 秒；单句消融使用 120 秒，首条多给 60 秒。超时和意外退出单独计数。保留分片文件、错误记录、硬件信息、输入及结果 SHA。Task 2 和 4732 条单句消融都使用 v2 单句入口，读同一个 formal_stmt 字段，保留声明原有的宇宙参数。比较历史 Task 2 数字时，须注明旧入口将宇宙参数特化为零。统计按 sample_id 和 manifest_map 回填。v1 的 loadable 和多工具交集是历史分母；v2 结果应分别报告总数、输入状态、共同加载分母和超时数。

工具自带的合成与 Mathlib 基准也可从同一二进制调用：

```bash
for suite in bench mathlib-bench mathlib-cluster audit-public; do
  lake env "$BIN" "$suite" --json > "$OUT/$suite.json"
done
```

**Beyond Compilation。** 已锁定的 227 行 benchmark 是自然语言题目和来源，agent_outputs 是译文及其检查记录。按 `id` 与来源材料和人工审计关联。要运行成对比较，还需确定独立的 Lean 参考陈述、共享 header、候选配置及配对清单。现有冻结材料没有该清单的 SHA。形成后先归档 `sample_id/problem_id/header/ref_stmt/pred_stmt` 及清单摘要，再用 `run_pairs` 运行。报告需区分人工审计与内核比较的分母。

**外部基线与八模型评审。** BEq+、SemantEq-Eval、atp-checkers 有各自版本、预算和输入。单句外部对照在其 Lean v4.30.0-rc2 环境使用 `atp_unique_stmts.jsonl`、每句 60 秒。历史 BEq+/SemantEq-Eval 使用其 v4.30 配置。先生成 v2 工具结果，再按 ID 为 PNV 与 SemantEq-Verif 生成评审输入。v2.0 的 `scripts/judge_v2.py` 使用模块化证据，并在无证据时使用 v1.0 原始提示词。锁定模型 ID、提示词字节、采样参数和轮次后再发起模型调用；仅完全相同的请求可复用旧响应。应将 v2 评审和时间分开记账。[待办](../../TODO.md)

## 5. 保存运行记录

```bash
(cd "$OUT" && find . -type f ! -name SHA256SUMS -print0 | sort -z | xargs -0 sha256sum > SHA256SUMS)
```

随结果保存 GCP 机器型号、磁盘与内存、Lean 版本、tag 所指的公开提交、Linux 二进制 SHA、入口开关、耗时、挂起或超时样本 ID。本文的全量命令供操作者执行；v2 发布验收仅使用三组指定验证输入。
