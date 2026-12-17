import Lean
import LeanStatDiff

open Lean Meta Elab Term LeanStatDiff

/-- Initialize a standalone Lean 4 + Mathlib environment (subset or full Mathlib). -/
unsafe def loadBaseEnv (fullMathlib : Bool := false) : IO Environment := do
  Lean.initSearchPath (← Lean.findSysroot)
  enableInitializersExecution
  let mods :=
    if fullMathlib then #[{ module := `Mathlib }, { module := `LeanStatDiff.Residual }, { module := `Lean }]
    else #[{ module := `LeanStatDiff.MathlibEnv }, { module := `LeanStatDiff.Residual }, { module := `Lean }]
  importModules mods {} 0 (loadExts := true)

/-- Run a `TermElabM` computation inside an initialized Lean + Mathlib environment, failing on any logged error messages. -/
unsafe def runTermElab (act : TermElabM α) (fullMathlib : Bool := false) : IO α := do
  let env ← loadBaseEnv fullMathlib
  let coreCtx : Core.Context := {
    fileName := "<stat-diff-cli>"
    fileMap := FileMap.ofString ""
    maxHeartbeats := 0
  }
  let coreState : Core.State := { env }
  let checkedAct : TermElabM α := do
    let res ← act
    let msgs ← Core.getMessageLog
    if msgs.hasErrors then
      let mut errs : Array String := #[]
      for m in msgs.toList do
        if m.severity == .error then
          errs := errs.push (← m.toString)
      if !errs.isEmpty then
        throwError (String.intercalate "\n" errs.toList)
    return res
  let (res, _, _) ← (checkedAct.run' {} {}).toIO coreCtx coreState
  return res

def printUsage : IO Unit := do
  IO.println "lean-stat-diff (v2.1.0) — Zero-TCB Kernel-Certified Contract Differential Analyzer for Lean 4"
  IO.println ""
  IO.println "USAGE:"
  IO.println "  stat-diff compare \"<S1>\" \"<S2>\" [--json]"
  IO.println "  stat-diff sanity \"<S>\" [--json]"
  IO.println "  stat-diff cluster \"<S1>\" \"<S2>\" ... [--json]"
  IO.println "  stat-diff eval-jsonl <in.jsonl> --out <out.jsonl> [--limit <N>] [--shard <k>/<M>] [--resume] [--eval-downstream] [--full-mathlib]"
  IO.println "  stat-diff check-compile-jsonl <in.jsonl> [--full-mathlib]"
  IO.println "  stat-diff audit-public [--json] [--out <file.json>]"
  IO.println "  stat-diff mathlib-cluster [--json]"
  IO.println "  stat-diff mathlib-bench [--json] [--out <file.json>]"
  IO.println "  stat-diff bench [--json] [--out <file.json>]"
  IO.println "  stat-diff demo-cluster [--json]"

def padRight (s : String) (width : Nat) : String := Id.run do
  let mut out := s
  while out.length < width do
    out := out.push ' '
  return out

def printBenchmarkSummary (title : String) (records : Array PairEvalRecord) : IO Unit := do
  let total := records.size
  let passed := records.filter (·.passed) |>.size
  let fpEquiv := records.filter (·.falsePositiveEquiv) |>.size
  let totalMs := records.foldl (fun acc r => acc + r.elapsedMs) 0
  let avgMs := if total == 0 then 0 else totalMs / total

  IO.println "================================================================================"
  IO.println s!"  {title} ({total} Statement Pairs)"
  IO.println "================================================================================"
  IO.println s!"  Overall Semantic Category Match : {passed} / {total} ({(passed * 100) / max 1 total}%)"
  IO.println s!"  False-Positive EQUIVALENT       : {fpEquiv} / {records.filter (·.category != "equivalent") |>.size} (Soundness check: target = 0)"
  IO.println s!"  Total / Avg Latency         : {totalMs} ms total ({avgMs} ms / pair)"
  IO.println "--------------------------------------------------------------------------------"
  IO.println s!"  {padRight "Category" 18} | {padRight "Passed" 12} | {padRight "Witnesses" 12} | Avg ms"
  IO.println "--------------------------------------------------------------------------------"

  let categories := #["equivalent", "left_subsumes", "right_subsumes", "vacuous", "incomparable", "unrelated_true"]
  for cat in categories do
    let sub := records.filter (·.category == cat)
    let subPass := sub.filter (·.passed) |>.size
    let subWit := sub.filter (·.hasWitness) |>.size
    let subMs := if sub.isEmpty then 0 else (sub.foldl (fun a r => a + r.elapsedMs) 0) / sub.size
    let passStr := s!"{subPass}/{sub.size}"
    let witStr := s!"{subWit}/{sub.size}"
    IO.println s!"  {padRight cat 18} | {padRight passStr 12} | {padRight witStr 12} | {subMs} ms"

  IO.println "--------------------------------------------------------------------------------"
  let mismatches := records.filter (!·.passed)
  if mismatches.isEmpty then
    IO.println "  All benchmark pairs matched expected ground-truth verdicts!"
  else
    IO.println s!"  Mismatches / Unresolved ({mismatches.size}):"
    for m in mismatches do
      IO.println s!"    - [{m.id}] ({m.category}) expected={m.expected}, got={m.actual} | {m.note}"
      IO.println s!"        explanation: {m.explanation}"
  IO.println "================================================================================"

private def parseShardFlag (s : String) : IO (Nat × Nat) := do
  match s.splitOn "/" with
  | [kStr, nStr] =>
    let some k := kStr.toNat? | throw <| IO.userError s!"Invalid shard index in `--shard {s}`"
    let some n := nStr.toNat? | throw <| IO.userError s!"Invalid shard count in `--shard {s}`"
    if n == 0 || k >= n then
      throw <| IO.userError s!"Invalid shard `{s}`: require 0 ≤ k < N"
    return (k, n)
  | _ => throw <| IO.userError s!"Invalid `--shard {s}` syntax; expected `<k>/<N>` (e.g. `0/16`)"

unsafe def main (args : List String) : IO UInt32 := do
  let jsonFlag := args.contains "--json"
  let resumeFlag := args.contains "--resume"
  let evalDownstreamFlag := args.contains "--eval-downstream"
  let fullMathlibFlag := args.contains "--full-mathlib"

  let rec extractFlagVal (flag : String) : List String → Option String
    | [] => none
    | f :: val :: rest => if f == flag then some val else extractFlagVal flag (val :: rest)
    | _ :: rest => extractFlagVal flag rest

  let outPath := extractFlagVal "--out" args
  let armFlag := (extractFlagVal "--arm" args).getD "all"
  let limit? := (extractFlagVal "--limit" args).bind (·.toNat?)
  let shardFlag? := extractFlagVal "--shard" args

  let rec stripFlags : List String → List String
    | [] => []
    | "--json" :: rest => stripFlags rest
    | "--resume" :: rest => stripFlags rest
    | "--eval-downstream" :: rest => stripFlags rest
    | "--full-mathlib" :: rest => stripFlags rest
    | "--out" :: _ :: rest => stripFlags rest
    | "--arm" :: _ :: rest => stripFlags rest
    | "--limit" :: _ :: rest => stripFlags rest
    | "--shard" :: _ :: rest => stripFlags rest
    | x :: rest => x :: stripFlags rest
  let pos := stripFlags args

  match pos with
  | ["compare", s1, s2] =>
    try
      let res ← runTermElab (compareStmtStrings s1 s2) fullMathlibFlag
      if jsonFlag then
        IO.println (toJson res).pretty
      else
        IO.println res.prettyPrint
      return 0
    catch ex =>
      IO.eprintln s!"Error: {ex}"
      return 1

  | ["sanity", s] =>
    try
      let san ← runTermElab (do
        let e ← parsePropStringWithSide s (some "input")
        withCurrHeartbeats do
          withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 900000 * 1000 }) do
            analyzeSanity e) fullMathlibFlag
      if jsonFlag then
        IO.println (toJson san).pretty
      else
        IO.println (san.prettyPrint s)
      return 0
    catch ex =>
      IO.eprintln s!"Error: {ex}"
      return 1

  | "cluster" :: stmts =>
    if stmts.length < 2 then
      IO.eprintln "Error: `cluster` requires at least 2 statements."
      return 1
    try
      let rep ← runTermElab (clusterStatements stmts.toArray) fullMathlibFlag
      if jsonFlag then
        IO.println (toJson rep).pretty
      else
        IO.println rep.prettyPrint
      return 0
    catch ex =>
      IO.eprintln s!"Error: {ex}"
      return 1

  | ["eval-jsonl", inPath] =>
    let some oPath := outPath | do
      IO.eprintln "Error: `eval-jsonl` requires `--out <out.jsonl>`."
      return 1
    let (shardIdx, numShards) ← match shardFlag? with
      | some s => parseShardFlag s
      | none => pure (0, 1)
    let baseEnv ← loadBaseEnv fullMathlibFlag
    runBatchEvalJsonl baseEnv inPath oPath limit? shardIdx numShards resumeFlag evalDownstreamFlag
    return 0

  | ["exp-b", inPath] =>
    let some oPath := outPath | do
      IO.eprintln "Error: `exp-b` requires `--out <out.jsonl>`."
      return 1
    let (shardIdx, numShards) ← match shardFlag? with
      | some s => parseShardFlag s
      | none => pure (0, 1)
    let baseEnv ← loadBaseEnv fullMathlibFlag
    runExpBJsonl baseEnv inPath oPath armFlag limit? shardIdx numShards resumeFlag
    return 0

  | ["check-compile-jsonl", inPath] =>
    let baseEnv ← loadBaseEnv fullMathlibFlag
    runCheckCompileJsonl baseEnv inPath limit?
    return 0

  | ["audit-public"] =>
    let recs ← runTermElab runPublicAuditSuite fullMathlibFlag
    if let some path := outPath then
      IO.FS.writeFile path (toJson recs).pretty
    if jsonFlag then
      IO.println (toJson recs).pretty
    else
      printPublicAuditSummary recs
    return 0

  | ["demo-cluster"] =>
    let rep ← runTermElab (clusterStatements demoCandidateGroup) fullMathlibFlag
    if jsonFlag then
      IO.println (toJson rep).pretty
    else
      IO.println rep.prettyPrint
    return 0

  | ["mathlib-cluster"] =>
    let rep ← runTermElab (clusterStatements mathlibAlgebraClusterDemo) fullMathlibFlag
    if jsonFlag then
      IO.println (toJson rep).pretty
    else
      IO.println rep.prettyPrint
    return 0

  | ["mathlib-bench"] =>
    let records ← runTermElab runMathlibBenchmark fullMathlibFlag
    if let some path := outPath then
      IO.FS.writeFile path (toJson records).pretty
    if jsonFlag then
      IO.println (toJson records).pretty
    else
      printBenchmarkSummary "MATHLIB v0.3 BENCHMARK REPORT (ProofNet + miniF2F)" records
    return 0

  | ["bench"] =>
    let records ← runTermElab runPilotBenchmark fullMathlibFlag
    if let some path := outPath then
      IO.FS.writeFile path (toJson records).pretty
    if jsonFlag then
      IO.println (toJson records).pretty
    else
      printBenchmarkSummary "CORE PILOT BENCHMARK REPORT" records
    return 0

  | _ =>
    printUsage
    return 0
