import Lean
import LeanStatDiff

open Lean Meta Elab Term Command LeanStatDiff

private structure Task2Row where
  sampleId   : String
  problemId  : String
  index      : Nat
  name       : String
  header     : String
  formalStmt : String
  deriving Inhabited

private def parseTask2Row (line : String) (rowIdx : Nat) : Except String Task2Row := do
  let j ← Json.parse line
  let sid ← j.getObjValAs? String "sample_id" <|> .ok s!"t2_{rowIdx}"
  let pid ← j.getObjValAs? String "problem_id" <|> .ok s!"prob_{rowIdx}"
  let idx ← j.getObjValAs? Nat "index" <|> .ok rowIdx
  let nm  ← j.getObjValAs? String "name" <|> .ok ""
  let hdr ← j.getObjValAs? String "header" <|> .ok ""
  let stmt ← j.getObjValAs? String "formal_stmt"
  return {
    sampleId := sid
    problemId := pid
    index := idx
    name := nm
    header := hdr
    formalStmt := stmt
  }

private def cleanHeaderLinesT2 (hdr : String) : String := Id.run do
  let lines := hdr.splitOn "\n"
  let mut kept : Array String := #[]
  for l in lines do
    let t := l.trimAscii.toString
    if !t.startsWith "import " && !t.startsWith "@[expose]" then
      kept := kept.push l
  return String.intercalate "\n" kept.toList

private def normalizeDeclSourceT2 (src : String) : String :=
  let t := src.trimAsciiEnd.toString
  if t.endsWith ":=" then t ++ " sorry"
  else if t.endsWith ":= by" then t ++ " sorry"
  else t

private def elaborateSourceInFreshEnvT2 (baseEnv : Environment) (src : String) :
    IO (Except String Environment) := do
  let inputCtx := Parser.mkInputContext src "<batch-eval>"
  let mut parserState : Parser.ModuleParserState := {}
  let mut cmdState : Command.State := Command.mkState baseEnv {} {}
  let cmdCtx : Command.Context := {
    fileName := "<batch-eval>"
    fileMap := FileMap.ofString src
    snap? := none
    cancelTk? := none
  }
  for _ in [0:256] do
    let scope := cmdState.scopes.headD { header := "" }
    let pmctx : Parser.ParserModuleContext := {
      env := cmdState.env
      options := scope.opts
      currNamespace := scope.currNamespace
      openDecls := scope.openDecls
    }
    let (cmdStx, nextParserState, parseMsgs) := Parser.parseCommand inputCtx pmctx parserState MessageLog.empty
    if parseMsgs.hasErrors then
      let mut err := ""
      for m in parseMsgs.toList do
        if m.severity == .error then err := err ++ (← m.toString) ++ "\n"
      return .error err.trimAscii.toString
    if Parser.isTerminalCommand cmdStx then
      return .ok cmdState.env
    let resElab ← (((Command.elabCommandTopLevel cmdStx).run cmdCtx).run cmdState).toBaseIO
    match resElab with
    | Except.error ex =>
      return .error (← ex.toMessageData.toString)
    | Except.ok (_, nextState) =>
      if nextState.messages.hasErrors then
        let mut err := ""
        for m in nextState.messages.toList do
          if m.severity == .error then err := err ++ (← m.toString) ++ "\n"
        return .error err.trimAscii.toString
      cmdState := nextState
      parserState := nextParserState
  return .error "Exceeded 256 commands in single input item"

private def isTheoremOrLemmaCmdT2 (cmdStx : Syntax) : Bool :=
  let head := (cmdStx.reprint.getD "").trimAsciiStart.toString
  head.startsWith "theorem " || head.startsWith "lemma " ||
    (cmdStx.getKind == ``Lean.Parser.Command.declaration &&
      cmdStx[1].getKind == ``Lean.Parser.Command.theorem)

private def elaborateSourceKeepNonSorryThmsT2 (baseEnv : Environment) (src : String) :
    IO (Except String Environment) := do
  let inputCtx := Parser.mkInputContext src "<batch-eval-nosorry>"
  let mut parserState : Parser.ModuleParserState := {}
  let mut cmdState : Command.State := Command.mkState baseEnv {} {}
  let cmdCtx : Command.Context := {
    fileName := "<batch-eval-nosorry>"
    fileMap := FileMap.ofString src
    snap? := none
    cancelTk? := none
  }
  for _ in [0:256] do
    let scope := cmdState.scopes.headD { header := "" }
    let pmctx : Parser.ParserModuleContext := {
      env := cmdState.env
      options := scope.opts
      currNamespace := scope.currNamespace
      openDecls := scope.openDecls
    }
    let (cmdStx, nextParserState, parseMsgs) := Parser.parseCommand inputCtx pmctx parserState MessageLog.empty
    if parseMsgs.hasErrors then
      let mut err := ""
      for m in parseMsgs.toList do
        if m.severity == .error then err := err ++ (← m.toString) ++ "\n"
      return .error err.trimAscii.toString
    if Parser.isTerminalCommand cmdStx then
      return .ok cmdState.env
    let resElab ← (((Command.elabCommandTopLevel cmdStx).run cmdCtx).run cmdState).toBaseIO
    match resElab with
    | Except.error ex =>
      return .error (← ex.toMessageData.toString)
    | Except.ok (_, nextState) =>
      if nextState.messages.hasErrors then
        let mut err := ""
        for m in nextState.messages.toList do
          if m.severity == .error then err := err ++ (← m.toString) ++ "\n"
        return .error err.trimAscii.toString
      if !isTheoremOrLemmaCmdT2 cmdStx then
        cmdState := nextState
      parserState := nextParserState
  return .error "Exceeded 256 commands in single input item"

private def isAuxOrInternalNameT2 (n : Name) : Bool :=
  n.isInternalDetail || match n with | .str _ s => s.startsWith "_proof_" || s.startsWith "_aux" | _ => false

private def findLastSubstrBytePosT2 (haystack needle : String) : Option Nat := Id.run do
  let hBytes := haystack.toUTF8
  let nBytes := needle.toUTF8
  if nBytes.size == 0 || nBytes.size > hBytes.size then
    return none
  let mut last? : Option Nat := none
  for i in [0 : hBytes.size - nBytes.size + 1] do
    let mut matched := true
    for j in [0 : nBytes.size] do
      if hBytes[i + j]! != nBytes[j]! then
        matched := false
        break
    if matched then
      last? := some i
  return last?

private def extractTargetStmtTypeT2 (env : Environment) (nsPrefix : Name) (declSrc : String) :
    Option (Name × ConstantInfo) := Id.run do
  let mut cands : Array (Name × ConstantInfo) := #[]
  for (n, ci) in env.constants.map₂.toList do
    if nsPrefix.isPrefixOf n && !isAuxOrInternalNameT2 n then
      match ci with
      | .thmInfo _ => cands := cands.push (n, ci)
      | .axiomInfo _ => cands := cands.push (n, ci)
      | _ => pure ()
  if cands.isEmpty then
    return none
  if cands.size == 1 then
    return some cands[0]!
  let mut best := cands[0]!
  let mut bestPos : Nat := 0
  for c in cands do
    let short := match c.1 with | .str _ s => s | _ => c.1.toString
    if let some pos := findLastSubstrBytePosT2 declSrc short then
      if pos >= bestPos then
        bestPos := pos
        best := c
  return some best

private def elaborateSingleTypeT2 (baseEnv : Environment) (row : Task2Row) :
    IO (Except String (Environment × Expr)) := do
  let hdr := cleanHeaderLinesT2 row.header
  let declNorm := normalizeDeclSourceT2 row.formalStmt
  let optsBlock := "set_option warningAsError false\nset_option checkBinderAnnotations false\nset_option relaxedAutoImplicit false\n"
  let fullSrc := s!"{hdr}\n{optsBlock}\nnamespace StatDiffRef\n{declNorm}\nend StatDiffRef\n"
  match ← elaborateSourceInFreshEnvT2 baseEnv fullSrc with
  | .error errMsg => return .error errMsg
  | .ok fullEnv =>
    let some (_, ci1) := extractTargetStmtTypeT2 fullEnv `StatDiffRef declNorm
      | return .error "No theorem/lemma declaration found in formal_stmt (`StatDiffRef`)"
    let ty1 := ci1.type
    if ty1.hasSorry || ty1.hasExprMVar then
      return .error "Elaborated formal_stmt type contains `sorry` or unresolved metavariables"
    let usedConsts := ty1.getUsedConstants
    let hdrOnlySrc := s!"{hdr}\n{optsBlock}\n"
    let hdrEnv? ← elaborateSourceInFreshEnvT2 baseEnv hdrOnlySrc
    let evalEnv ←
      match hdrEnv? with
      | .ok hdrEnv =>
        if usedConsts.all (hdrEnv.contains ·) then
          pure hdrEnv
        else
          match ← elaborateSourceKeepNonSorryThmsT2 baseEnv fullSrc with
          | .ok defEnv =>
            if usedConsts.all (defEnv.contains ·) then pure defEnv else pure fullEnv
          | .error _ => pure fullEnv
      | .error _ =>
        match ← elaborateSourceKeepNonSorryThmsT2 baseEnv fullSrc with
        | .ok defEnv =>
          if usedConsts.all (defEnv.contains ·) then pure defEnv else pure fullEnv
        | .error _ => pure fullEnv
    return .ok (evalEnv, ty1)

private def buildRawVacuousPairT2 (sRaw hCanon cForm hDecomp negPreG negPreP : Expr) :
    MetaM (Option (Expr × Expr)) := do
  tryCatchRuntimeEx
    (do
      let hTotal ← mkIffTrans hCanon hDecomp
      let iffGoal := mkApp2 (mkConst ``Iff) sRaw cForm
      let goal := mkApp2 (mkConst ``And) iffGoal negPreG
      let prf ← mkAndIntro hTotal negPreP
      return some (goal, prf))
    (fun _ => return none)

private def enrichSanityReportCertsT2 (sRaw sCanon hCanon : Expr) (san : SanityWithCert) :
    MetaM (SanityReport × Bool) := do
  let mut vacTplOk := false
  let truthCert? ←
    if san.report.isVacuous then
      match san.vacuousCert? with
      | some (cForm, hDecomp, negPreG, negPreP) =>
        match ← buildRawVacuousPairT2 sRaw hCanon cForm hDecomp negPreG negPreP with
        | some (vg, vp) =>
          vacTplOk := checkVacuousTemplate sRaw vg
          mkKernelCert "vacuous_assumptions" vg vp
        | none => pure none
      | none => pure none
    else
      match san.report.truthStatus, san.truthProof? with
      | .provedTrue _, some (_, p) =>
        let rp ← liftTrueToRaw sRaw hCanon p
        mkKernelCert "proved_true" sRaw rp
      | .refutedFalse _, some (ng, p) =>
        match ← liftFalseGoalToRaw sRaw sCanon hCanon ng p with
        | some (rg, rp) => mkKernelCert "proved_false" rg rp
        | none => pure none
      | _, _ => pure none
  let redCert? ←
    match san.redundantCert? with
    | some (rg, rp) => mkKernelCert "redundant_assumptions" rg rp
    | none => pure none
  return ({
    san.report with
    truthCert := truthCert?
    redundantCert := redCert?
  }, vacTplOk)

private def truthStatusKindStr : StmtTruthStatus → String
  | .provedTrue _ => "proved_true"
  | .refutedFalse _ => "refuted_false"
  | .contingentOrOpen => "open_or_contingent"

private def truthStatusDetailStr : StmtTruthStatus → String
  | .provedTrue tac => tac
  | .refutedFalse w => w
  | .contingentOrOpen => ""

private def evaluateSingleRowT2 (baseEnv : Environment) (row : Task2Row) : IO Json := do
  let t0 ← IO.monoMsNow
  match ← elaborateSingleTypeT2 baseEnv row with
  | .error errMsg =>
    let t1 ← IO.monoMsNow
    return Json.mkObj [
      ("sample_id", toJson row.sampleId),
      ("problem_id", toJson row.problemId),
      ("index", toJson row.index),
      ("name", toJson row.name),
      ("compile_status", Json.str "COMPILE_ERROR"),
      ("compile_error", toJson errMsg),
      ("uses_subject_abstraction", Json.bool false),
      ("elapsed_ms", toJson (t1 - t0))
    ]
  | .ok (rowEnv, ty1) =>
    let coreCtx : Core.Context := {
      fileName := s!"<{row.sampleId}>"
      fileMap := FileMap.ofString ""
      maxHeartbeats := 0
    }
    let coreState : Core.State := { env := rowEnv }
    try
      let act : TermElabM Json := do
        let sRaw ← generalizeUniverseMVars ty1
        let ppStmt := toString (← ppExpr sRaw)
        let (sCanon, hCanon) ← canonicalizeStmtWithProof sRaw
        let san ← analyzeSanityCert sCanon
        let (rep, vacTplOk) ← enrichSanityReportCertsT2 sRaw sCanon hCanon san
        let hasFalseCert :=
          match rep.truthStatus, rep.truthCert with
          | .refutedFalse _, some kc => kc.certKind == "proved_false"
          | _, _ => false
        let hasVacCert :=
          match rep.isVacuous, rep.truthCert with
          | true, some kc => kc.certKind == "vacuous_assumptions"
          | _, _ => false
        let hasTrueCert :=
          match rep.truthStatus, rep.truthCert with
          | .provedTrue _, some kc => kc.certKind == "proved_true"
          | _, _ => false
        let hasRedCert := rep.redundantCert.isSome
        let hasViolatedDom := rep.domainHazards.any (·.status == "VIOLATED_ON_ASSUMPTIONS")
        let hasUnprovedDom := rep.domainHazards.any (·.status == "UNPROVED_FROM_ASSUMPTIONS")
        let t1 ← IO.monoMsNow
        return Json.mkObj [
          ("sample_id", toJson row.sampleId),
          ("problem_id", toJson row.problemId),
          ("index", toJson row.index),
          ("name", toJson row.name),
          ("compile_status", Json.str "OK"),
          ("compile_error", Json.null),
          ("pp_stmt", Json.str ppStmt),
          ("truth_status_kind", Json.str (truthStatusKindStr rep.truthStatus)),
          ("truth_status_detail", Json.str (truthStatusDetailStr rep.truthStatus)),
          ("is_vacuous", toJson rep.isVacuous),
          ("vac_template_ok", toJson vacTplOk),
          ("is_anti_valid_on_domain", toJson rep.isAntiValidOnDomain),
          ("has_anti_valid_cert_raw", toJson san.antiValidCert?.isSome),
          ("has_redundant_hyp", toJson rep.hasRedundantHyp),
          ("has_false_cert", toJson hasFalseCert),
          ("has_vacuous_cert", toJson hasVacCert),
          ("has_true_cert", toJson hasTrueCert),
          ("has_redundant_cert", toJson hasRedCert),
          ("has_violated_domain_hazard", toJson hasViolatedDom),
          ("has_unproved_domain_hazard", toJson hasUnprovedDom),
          ("sanity", toJson rep),
          ("uses_subject_abstraction", Json.bool false),
          ("elapsed_ms", toJson (t1 - t0))
        ]
      let (outJson, _, _) ← (act.run' {} {}).toIO coreCtx coreState
      return outJson
    catch e =>
      let t1 ← IO.monoMsNow
      return Json.mkObj [
        ("sample_id", toJson row.sampleId),
        ("problem_id", toJson row.problemId),
        ("index", toJson row.index),
        ("name", toJson row.name),
        ("compile_status", Json.str "EVAL_EXCEPTION"),
        ("compile_error", toJson (toString e)),
        ("uses_subject_abstraction", Json.bool false),
        ("elapsed_ms", toJson (t1 - t0))
      ]

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | inPath :: outPath :: shardStr :: numShardsStr :: rest =>
    let some shardIdx := shardStr.toNat? | throw <| IO.userError s!"Invalid shardIdx: {shardStr}"
    let some numShards := numShardsStr.toNat? | throw <| IO.userError s!"Invalid numShards: {numShardsStr}"
    let limit? : Option Nat :=
      match rest with
      | ["--limit", nStr] => nStr.toNat?
      | _ => none
    Lean.initSearchPath (← Lean.findSysroot)
    enableInitializersExecution
    let mods := #[{ module := `Mathlib }, { module := `LeanStatDiff.Residual }, { module := `Lean }]
    let baseEnv ← importModules mods {} 0 (loadExts := true)

    let contents ← IO.FS.readFile inPath
    let lines := (contents.splitOn "\n").filter fun l => !l.trimAscii.isEmpty
    let totalAll := match limit? with | some lim => min lim lines.length | none => lines.length

    let outFile := System.FilePath.mk outPath
    if let some parent := outFile.parent then
      IO.FS.createDirAll parent

    let handle ← IO.FS.Handle.mk outFile IO.FS.Mode.write
    let mut processed := 0
    for idx in [0:totalAll] do
      if idx % numShards == shardIdx then
        let line := lines[idx]!
        match parseTask2Row line (idx + 1) with
        | .error err =>
          IO.eprintln s!"[shard {shardIdx}/{numShards}] parse error row {idx}: {err}"
        | .ok row =>
          let j ← evaluateSingleRowT2 baseEnv row
          handle.putStrLn j.compress
          handle.flush
          processed := processed + 1
          let st := (j.getObjValAs? String "compile_status").toOption.getD "?"
          let tk := (j.getObjValAs? String "truth_status_kind").toOption.getD "-"
          let ms := (j.getObjValAs? Nat "elapsed_ms").toOption.getD 0
          IO.eprintln s!"[shard {shardIdx}/{numShards}] #{row.index} {row.sampleId} ({row.problemId}) -> {st}/{tk} ({ms} ms)"
    IO.eprintln s!"[shard {shardIdx}/{numShards}] DONE processed={processed}"
    return 0
  | _ =>
    IO.eprintln "Usage: scripts/frozen_v2/sanity.lean <in.jsonl> <out.jsonl> <shardIdx> <numShards> [--limit N]"
    return 1
