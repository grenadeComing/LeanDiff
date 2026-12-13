import Lean
import LeanStatDiff.Types
import LeanStatDiff.Engine
import LeanStatDiff.Residual
import LeanStatDiff.Canonicalize

namespace LeanStatDiff

open Lean Meta Elab Term Command

structure BatchInputRow where
  sampleId : String
  problemId : String
  header : String
  refStmt : String
  predStmt : String
  datasetCorrect : Option Bool
  deriving Inhabited

structure BatchEvalRecord where
  pass2Diag : Option Pass2Diag := none
  universeMismatchInferences : Option Nat := none
  sampleId : String
  problemId : String
  status : String               -- "OK" | "PRED_COMPILE_ERROR" | "REF_ENV_SKIPPED"
  compileError : Option String
  datasetCorrect : Option Bool
  verdict : Option Verdict
  method : String
  hasCert : Bool
  certKind : Option String
  contractRel : ContractRelation
  hasContractCert : Bool
  alignment : Option String := none
  allAlignmentsRefuted : Bool := false
  witnesses : Array String
  junkHazardsRef : Array String
  junkHazardsPred : Array String
  elapsedMs : Nat
  residualStatus : Option ResidualStatus := none
  residualTarget : Option ResidualTargetKind := none
  residualExactness : Option ResidualExactness := none
  residualStmt : Option String := none
  rawAstNodes : Option Nat := none
  residualAstNodes : Option Nat := none
  hasResidualSuffCert : Bool := false
  hasResidualExactCert : Bool := false
  residualOps : Array String := #[]
  residualRefuted : Bool := false
  residualRefuteStatus : Option String := none
  hasResidualRefuteCert : Bool := false
  residualRefuteWitness : Option String := none
  residualBeqLhs : Option String := none
  residualBeqRhs : Option String := none
  downstreamDirectSolved   : Option Bool := none
  downstreamDirectTactic   : Option String := none
  downstreamResidualSolved : Option Bool := none
  downstreamResidualTactic : Option String := none
  compactLossyStmt         : Option String := none
  compactLossyAstNodes     : Option Nat := none
  compactLossyOps          : Array String := #[]
  hasCompactLossyCert      : Bool := false
  s1Proved                      : Bool := false
  s2Proved                      : Bool := false
  anySideProved                 : Bool := false
  refDeclName                   : Option String := none
  predDeclName                  : Option String := none
  levelSpecializedEquiv         : Bool := false
  hasLevelSpecializedEquivCert  : Bool := false
  levelSpecializedEquivCertKind : Option String := none
  overallStatus                 : Option String := none
  aImpliesB                     : Option String := none
  bImpliesA                     : Option String := none
  hasOverallCert                : Bool := false
  overallCertKind               : Option String := none
  overallCertTheorem            : Option String := none
  refElaborated                 : Option StmtElaborationInfo := none
  predElaborated                : Option StmtElaborationInfo := none
  -- v2 3-layer non-overwriting output (Layer 1: statement_truth, Layer 2: logical_relation, Layer 3: structural_diff)
  statementTruth                : Option StatementTruthLayer := none
  logicalRelation               : Option LogicalRelationLayer := none
  structuralDiff                : Option StructuralDiffLayer := none
  s1Refuted                     : Bool := false
  s1RefuteWitness               : Option String := none
  s2Refuted                     : Bool := false
  s2RefuteWitness               : Option String := none
  equivProvedDirectly           : Bool := false
  aImpliesBProvedDirectly       : Bool := false
  bImpliesAProvedDirectly       : Bool := false
  deriving Repr, Inhabited

instance : ToJson BatchEvalRecord where
  toJson r := Json.mkObj [
    ("schema_version", toJson (2 : Nat)),
    ("pass2_diag", toJson r.pass2Diag),
    ("universe_mismatch_inferences", toJson r.universeMismatchInferences),
    ("sample_id", toJson r.sampleId),
    ("problem_id", toJson r.problemId),
    ("status", toJson r.status),
    ("compile_error", toJson r.compileError),
    ("dataset_correct", toJson r.datasetCorrect),
    ("verdict", toJson r.verdict),
    ("method", toJson r.method),
    ("has_cert", toJson r.hasCert),
    ("cert_kind", toJson r.certKind),
    ("contract_rel", toJson r.contractRel),
    ("has_contract_cert", toJson r.hasContractCert),
    ("alignment", toJson r.alignment),
    ("all_alignments_refuted", toJson r.allAlignmentsRefuted),
    ("witnesses", toJson r.witnesses),
    ("junk_hazards_ref", toJson r.junkHazardsRef),
    ("junk_hazards_pred", toJson r.junkHazardsPred),
    ("elapsed_ms", toJson r.elapsedMs),
    ("residual_status", toJson r.residualStatus),
    ("residual_target", toJson r.residualTarget),
    ("residual_exactness", toJson r.residualExactness),
    ("residual_stmt", toJson r.residualStmt),
    ("raw_ast_nodes", toJson r.rawAstNodes),
    ("residual_ast_nodes", toJson r.residualAstNodes),
    ("has_residual_suff_cert", toJson r.hasResidualSuffCert),
    ("has_residual_exact_cert", toJson r.hasResidualExactCert),
    ("residual_ops", toJson r.residualOps),
    ("residual_refuted", toJson r.residualRefuted),
    ("residual_refute_status", toJson r.residualRefuteStatus),
    ("has_residual_refute_cert", toJson r.hasResidualRefuteCert),
    ("residual_refute_witness", toJson r.residualRefuteWitness),
    ("residual_beq_lhs", toJson r.residualBeqLhs),
    ("residual_beq_rhs", toJson r.residualBeqRhs),
    ("downstream_direct_solved", toJson r.downstreamDirectSolved),
    ("downstream_direct_tactic", toJson r.downstreamDirectTactic),
    ("downstream_residual_solved", toJson r.downstreamResidualSolved),
    ("downstream_residual_tactic", toJson r.downstreamResidualTactic),
    ("compact_lossy_stmt", toJson r.compactLossyStmt),
    ("compact_lossy_ast_nodes", toJson r.compactLossyAstNodes),
    ("compact_lossy_ops", toJson r.compactLossyOps),
    ("has_compact_lossy_cert", toJson r.hasCompactLossyCert),
    ("s1_proved", toJson r.s1Proved),
    ("s2_proved", toJson r.s2Proved),
    ("any_side_proved", toJson r.anySideProved),
    ("ref_decl_name", toJson r.refDeclName),
    ("pred_decl_name", toJson r.predDeclName),
    ("level_specialized_equiv", toJson r.levelSpecializedEquiv),
    ("has_level_specialized_equiv_cert", toJson r.hasLevelSpecializedEquivCert),
    ("level_specialized_equiv_cert_kind", toJson r.levelSpecializedEquivCertKind),
    ("overall_status", toJson r.overallStatus),
    ("a_implies_b", toJson r.aImpliesB),
    ("b_implies_a", toJson r.bImpliesA),
    ("has_overall_cert", toJson r.hasOverallCert),
    ("overall_cert_kind", toJson r.overallCertKind),
    ("overall_cert_theorem", toJson r.overallCertTheorem),
    ("ref_elaborated", toJson r.refElaborated),
    ("pred_elaborated", toJson r.predElaborated),
    ("statement_truth", toJson r.statementTruth),
    ("logical_relation", toJson r.logicalRelation),
    ("structural_diff", toJson r.structuralDiff),
    ("s1_refuted", toJson r.s1Refuted),
    ("s1_refute_witness", toJson r.s1RefuteWitness),
    ("s2_refuted", toJson r.s2Refuted),
    ("s2_refute_witness", toJson r.s2RefuteWitness),
    ("equiv_proved_directly", toJson r.equivProvedDirectly),
    ("a_implies_b_proved_directly", toJson r.aImpliesBProvedDirectly),
    ("b_implies_a_proved_directly", toJson r.bImpliesAProvedDirectly)
  ]

private def getJsonStr? (j : Json) (keys : List String) : Option String := do
  for k in keys do
    if let .ok v := j.getObjValAs? String k then
      return v
  none

private def getJsonBool? (j : Json) (keys : List String) : Option Bool := do
  for k in keys do
    if let .ok v := j.getObjValAs? Bool k then
      return v
  none

def parseBatchInputLine (line : String) (rowIdx : Nat) : Except String BatchInputRow := do
  let j ← Json.parse line
  let prob := getJsonStr? j ["problem_id", "problemId", "id"] |>.getD s!"prob_{rowIdx}"
  let sid := getJsonStr? j ["sample_id", "sampleId"] |>.getD s!"row_{rowIdx}"
  let hdr := getJsonStr? j ["header", "lean4_src_header"] |>.getD ""
  let refS := getJsonStr? j ["ref_stmt", "lean4_formalization"] |>.getD ""
  let predS := getJsonStr? j ["pred_stmt", "lean4_prediction"] |>.getD ""
  let dcorr := getJsonBool? j ["dataset_correct", "correct", "human_equiv"]
  return {
    sampleId := sid
    problemId := prob
    header := hdr
    refStmt := refS
    predStmt := predS
    datasetCorrect := dcorr
  }

private def cleanHeaderLines (hdr : String) : String := Id.run do
  let lines := hdr.splitOn "\n"
  let mut kept : Array String := #[]
  for l in lines do
    let t := l.trimAscii.toString
    if !t.startsWith "import " && !t.startsWith "@[expose]" then
      kept := kept.push l
  return String.intercalate "\n" kept.toList

private def normalizeDeclSource (src : String) : String :=
  let t := src.trimAsciiEnd.toString
  if t.endsWith ":=" then t ++ " sorry"
  else if t.endsWith ":= by" then t ++ " sorry"
  else t

private structure ElaboratedSourceResult where
  env : Environment
  targetDecls : Array Name := #[]

private def isAuxOrInternalName (n : Name) : Bool :=
  n.isInternalDetail || match n with | .str _ s => s.startsWith "_proof_" || s.startsWith "_aux" | _ => false

/-- Declarations whose auto-generated `.thmInfo` lemmas (e.g. `*.mk.injEq`) should not become the target theorem. -/
private def isNonTargetDeclCmd (cmdStx : Syntax) : Bool :=
  if cmdStx.getKind == ``Lean.Parser.Command.declaration && cmdStx.getNumArgs >= 2 then
    let k := cmdStx[1].getKind
    k == ``Lean.Parser.Command.abbrev ||
    k == ``Lean.Parser.Command.definition ||
    k == ``Lean.Parser.Command.opaque ||
    k == ``Lean.Parser.Command.inductive ||
    k == ``Lean.Parser.Command.classInductive ||
    k == ``Lean.Parser.Command.structure ||
    k == ``Lean.Parser.Command.instance ||
    k == ``Lean.Parser.Command.example
  else
    false

private def isTargetStmtConstantInfo : ConstantInfo → Bool
  | .thmInfo _ => true
  | .axiomInfo _ => true
  | _ => false

private def collectNewTargetDecls (prevEnv nextEnv : Environment) : Array Name := Id.run do
  let mut added : Array Name := #[]
  for (n, ci) in nextEnv.constants.map₂.toList do
    if !prevEnv.constants.map₂.contains n && !isAuxOrInternalName n then
      if ((`StatDiffRef).isPrefixOf n || (`StatDiffPred).isPrefixOf n) && isTargetStmtConstantInfo ci then
        added := added.push n
  let filtered := added.filter fun n =>
    !added.any fun m => m != n && m.isPrefixOf n
  return filtered.qsort fun a b => a.toString < b.toString

private def lastTargetDeclWithPrefix (decls : Array Name) (nsPrefix : Name) : Option Name := Id.run do
  let mut best? : Option Name := none
  for n in decls do
    if nsPrefix.isPrefixOf n then
      best? := some n
  return best?

private def elaborateSourceInFreshEnv (baseEnv : Environment) (src : String) :
    IO (Except String ElaboratedSourceResult) := do
  let inputCtx := Parser.mkInputContext src "<batch-eval>"
  let mut parserState : Parser.ModuleParserState := {}
  let mut cmdState : Command.State := Command.mkState baseEnv {} {}
  let mut targetDecls : Array Name := #[]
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
      return .ok { env := cmdState.env, targetDecls }
    let prevEnv := cmdState.env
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
      if !isNonTargetDeclCmd cmdStx then
        targetDecls := targetDecls ++ collectNewTargetDecls prevEnv nextState.env
      cmdState := nextState
      parserState := nextParserState
  return .error "Exceeded 256 commands in single input item"

private def isTheoremOrLemmaCmd (cmdStx : Syntax) : Bool :=
  let head := (cmdStx.reprint.getD "").trimAsciiStart.toString
  head.startsWith "theorem " || head.startsWith "lemma " ||
    (cmdStx.getKind == ``Lean.Parser.Command.declaration &&
      cmdStx[1].getKind == ``Lean.Parser.Command.theorem)

private def elaborateSourceKeepNonSorryThms (baseEnv : Environment) (src : String) :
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
      if !isTheoremOrLemmaCmd cmdStx then
        cmdState := nextState
      parserState := nextParserState
  return .error "Exceeded 256 commands in single input item"

private def validatePropExprInEnv (env : Environment) (e : Expr) (sideLabel : String) :
    IO (Except String Unit) := do
  let coreCtx : Core.Context := {
    fileName := s!"<batch-validate-{sideLabel}>"
    fileMap := FileMap.ofString ""
    maxHeartbeats := 0
  }
  let coreState : Core.State := { env }
  let act : TermElabM Unit := do
    let _ ← validatePropExpr e (some sideLabel) none
  match ← ((act.run' {} {}).toIO coreCtx coreState).toBaseIO with
  | .ok _ => return .ok ()
  | .error ex => return .error (toString ex)

private def isProofBodySyntaxKind (k : Name) : Bool :=
  k == ``Lean.Parser.Command.declValSimple ||
  k == ``Lean.Parser.Command.declValEqns ||
  k == ``Lean.Parser.Term.byTactic

private partial def collectSigTermInfos (tree : InfoTree) (acc : Array TermInfo) : Array TermInfo :=
  match tree with
  | .context _ t => collectSigTermInfos t acc
  | .node i cs =>
    if isProofBodySyntaxKind i.stx.getKind then
      acc
    else
      let acc1 := match i with | .ofTermInfo ti => acc.push ti | _ => acc
      cs.foldl (fun a c => collectSigTermInfos c a) acc1
  | .hole _ => acc

private def extractAutoBoundNamesFromTrees (trees : Array InfoTree) : Array Name := Id.run do
  let mut termInfos : Array TermInfo := #[]
  for t in trees do
    termInfos := collectSigTermInfos t termInfos
  let mut binderFVars : Std.HashSet FVarId := {}
  for ti in termInfos do
    if ti.isBinder then
      if let .fvar fvId := ti.expr then
        binderFVars := binderFVars.insert fvId
  let mut seenNames : Std.HashSet Name := {}
  let mut out : Array Name := #[]
  for ti in termInfos do
    for declOpt in ti.lctx.decls do
      if let some d := declOpt then
        if !d.isAuxDecl && !d.isImplementationDetail &&
           d.binderInfo == .implicit &&
           !d.userName.hasMacroScopes && d.userName != .anonymous &&
           !binderFVars.contains d.fvarId &&
           !seenNames.contains d.userName then
          seenNames := seenNames.insert d.userName
          out := out.push d.userName
  return out

private def extractDeclAutoBoundVars (baseEnv : Environment) (src : String) (targetDecls : Array Name) :
    IO (Std.HashMap Name (Array Name)) := do
  try
    let inputCtx := Parser.mkInputContext src "<batch-eval-info>"
    let mut parserState : Parser.ModuleParserState := {}
    let mut cmdState : Command.State := { Command.mkState baseEnv {} {} with infoState := { enabled := true } }
    let mut out : Std.HashMap Name (Array Name) := {}
    let cmdCtx : Command.Context := {
      fileName := "<batch-eval-info>"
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
      if parseMsgs.hasErrors || Parser.isTerminalCommand cmdStx then
        return out
      let prevEnv := cmdState.env
      let prevTreesSize := cmdState.infoState.trees.size
      let resElab ← (((Command.elabCommand cmdStx).run cmdCtx).run cmdState).toBaseIO
      match resElab with
      | .error _ => return out
      | .ok (_, nextState) =>
        if nextState.messages.hasErrors then
          return out
        let newTrees := nextState.infoState.trees.toArray.extract prevTreesSize nextState.infoState.trees.size
        for declName in targetDecls do
          if !prevEnv.constants.map₂.contains declName && nextState.env.constants.map₂.contains declName then
            out := out.insert declName (extractAutoBoundNamesFromTrees newTrees)
        cmdState := nextState
        parserState := nextParserState
    return out
  catch _ =>
    return {}

private def inspectStmtInEnvSafe (baseEnv rowEnv : Environment) (stmtTy : Expr)
    (autoNames? : Option (Array Name)) (label : String) : IO (Option StmtElaborationInfo) := do
  try
    let coreCtx : Core.Context := { fileName := s!"<elab-info-{label}>", fileMap := FileMap.ofString "", maxHeartbeats := 0 }
    let coreState : Core.State := { env := rowEnv }
    let act : TermElabM (Option StmtElaborationInfo) := do
      let tyG ← generalizeUniverseMVars stmtTy
      inspectElaboratedStmt tyG (some baseEnv) autoNames?
    return (← (act.run' {} {}).toIO coreCtx coreState).1
  catch _ =>
    return none

private inductive CompileFailure where
  | refEnvError (msg : String) (refDeclName? : Option Name := none)
  | predError (msg : String) (refDeclName? : Option Name := none) (refElab? : Option StmtElaborationInfo := none)

private def elaboratePairTypes (baseEnv : Environment) (row : BatchInputRow)
    (relaxedAuto : Bool := false) :
    IO (Except CompileFailure (Environment × Expr × Expr × Name × Name × String)) := do
  let hdr := cleanHeaderLines row.header
  let refNorm := normalizeDeclSource row.refStmt
  let predNorm := normalizeDeclSource row.predStmt
  let autoOpt :=
    if relaxedAuto then "set_option relaxedAutoImplicit true\n"
    else "set_option relaxedAutoImplicit false\n"
  let optsBlock := s!"set_option warningAsError false\nset_option checkBinderAnnotations false\n{autoOpt}"

  -- Phase A: Elaborate REF alone to separate Mathlib/version environment drift from PRED errors.
  let refOnlySrc := s!"{hdr}\n{optsBlock}\nnamespace StatDiffRef\n{refNorm}\nend StatDiffRef\n"
  let (refDeclName, refEnv, tyRefTest) ←
    match ← elaborateSourceInFreshEnv baseEnv refOnlySrc with
    | .error refErr => return .error (.refEnvError refErr)
    | .ok refRes =>
      let some refDecl := lastTargetDeclWithPrefix refRes.targetDecls `StatDiffRef
        | return .error (.refEnvError "No theorem/lemma declaration found in ref_stmt (`StatDiffRef`)")
      let some ciRef := refRes.env.find? refDecl
        | return .error (.refEnvError s!"Elaborated target declaration `{refDecl}` not found in `StatDiffRef` environment" (some refDecl))
      let tyRefTest := ciRef.type
      match ← validatePropExprInEnv refRes.env tyRefTest "left" with
      | .error msg => return .error (.refEnvError msg (some refDecl))
      | .ok () => pure (refDecl, refRes.env, tyRefTest)

  -- Phase B: Elaborate REF + PRED together (retrying with `open StatDiffRef` if PRED cites REF defs).
  let buildCombined (openRefInPred : Bool) : String :=
    let openLine := if openRefInPred then "open StatDiffRef\n" else ""
    s!"{hdr}\n{optsBlock}\nnamespace StatDiffRef\n{refNorm}\nend StatDiffRef\n\nnamespace StatDiffPred\n{openLine}{predNorm}\nend StatDiffPred\n"

  let srcFalse := buildCombined false
  let srcTrue := buildCombined true
  let envRes : Except CompileFailure (ElaboratedSourceResult × String) ← do
    let r1 ← elaborateSourceInFreshEnv baseEnv srcFalse
    match r1 with
    | .ok e => pure (Except.ok (e, srcFalse))
    | .error err1 =>
      let r2 ← elaborateSourceInFreshEnv baseEnv srcTrue
      match r2 with
      | .ok e => pure (Except.ok (e, srcTrue))
      | .error _ =>
        let refAutoMap ← extractDeclAutoBoundVars baseEnv refOnlySrc #[refDeclName]
        let refElab? ← inspectStmtInEnvSafe baseEnv refEnv tyRefTest (refAutoMap.get? refDeclName) "ref"
        pure (Except.error (.predError err1 (some refDeclName) refElab?))

  match envRes with
  | .error cf => return .error cf
  | .ok (fullRes, usedCombinedSrc) =>
    let fullEnv := fullRes.env
    let some refDeclCombined := lastTargetDeclWithPrefix fullRes.targetDecls `StatDiffRef
      | return .error (.refEnvError "No theorem/lemma declaration found in ref_stmt (`StatDiffRef`)" (some refDeclName))
    if refDeclCombined != refDeclName then
      return .error (.refEnvError s!"Inconsistent target declaration selected for ref_stmt: `{refDeclName}` alone vs `{refDeclCombined}` combined" (some refDeclName))
    let some ci1 := fullEnv.find? refDeclName
      | return .error (.refEnvError s!"Target declaration `{refDeclName}` missing from combined environment" (some refDeclName))
    let some predDeclName := lastTargetDeclWithPrefix fullRes.targetDecls `StatDiffPred
      | let refAutoMap ← extractDeclAutoBoundVars baseEnv refOnlySrc #[refDeclName]
        let refElab? ← inspectStmtInEnvSafe baseEnv refEnv tyRefTest (refAutoMap.get? refDeclName) "ref"
        return .error (.predError "No theorem/lemma declaration found in pred_stmt (`StatDiffPred`)" (some refDeclName) refElab?)
    let some ci2 := fullEnv.find? predDeclName
      | let refAutoMap ← extractDeclAutoBoundVars baseEnv refOnlySrc #[refDeclName]
        let refElab? ← inspectStmtInEnvSafe baseEnv refEnv tyRefTest (refAutoMap.get? refDeclName) "ref"
        return .error (.predError s!"Elaborated target declaration `{predDeclName}` not found in `StatDiffPred` environment" (some refDeclName) refElab?)
    let ty1 := ci1.type
    let ty2 := ci2.type
    if let .error msg ← validatePropExprInEnv fullEnv ty1 "left" then
      return .error (.refEnvError msg (some refDeclName))
    if let .error msg ← validatePropExprInEnv fullEnv ty2 "right" then
      let refAutoMap ← extractDeclAutoBoundVars baseEnv refOnlySrc #[refDeclName]
      let refElab? ← inspectStmtInEnvSafe baseEnv refEnv tyRefTest (refAutoMap.get? refDeclName) "ref"
      return .error (.predError msg (some refDeclName) refElab?)
    let usedConsts := ty1.getUsedConstants ++ ty2.getUsedConstants
    let hdrOnlySrc := s!"{hdr}\n{optsBlock}\n"
    let hdrRes? ← elaborateSourceInFreshEnv baseEnv hdrOnlySrc
    let evalEnv ←
      match hdrRes? with
      | .ok hdrRes =>
        if usedConsts.all (hdrRes.env.contains ·) then
          pure hdrRes.env
        else
          match ← elaborateSourceKeepNonSorryThms baseEnv usedCombinedSrc with
          | .ok defEnv =>
            if usedConsts.all (defEnv.contains ·) then pure defEnv else pure fullEnv
          | .error _ => pure fullEnv
      | .error _ =>
        match ← elaborateSourceKeepNonSorryThms baseEnv usedCombinedSrc with
        | .ok defEnv =>
          if usedConsts.all (defEnv.contains ·) then pure defEnv else pure fullEnv
        | .error _ => pure fullEnv
    return .ok (evalEnv, ty1, ty2, refDeclName, predDeclName, usedCombinedSrc)

def evaluateBatchRowDetailed (baseEnv : Environment) (row : BatchInputRow)
    (evalDownstream : Bool := false) : IO (BatchEvalRecord × Option KernelCert) := do
  let t0 ← IO.monoMsNow
  match ← elaboratePairTypes baseEnv row false with
  | .error (.refEnvError errMsg refDeclName?) =>
    let t1 ← IO.monoMsNow
    return ({
      sampleId := row.sampleId
      problemId := row.problemId
      status := "REF_ENV_SKIPPED"
      compileError := some errMsg
      datasetCorrect := row.datasetCorrect
      verdict := none
      method := "ref-env-skipped"
      hasCert := false
      certKind := none
      contractRel := .none
      hasContractCert := false
      witnesses := #[]
      junkHazardsRef := #[]
      junkHazardsPred := #[]
      elapsedMs := t1 - t0
      refDeclName := refDeclName?.map Name.toString
      predDeclName := none
    }, none)
  | .error (.predError errMsg refDeclName? refElab?) =>
    let t1 ← IO.monoMsNow
    return ({
      sampleId := row.sampleId
      problemId := row.problemId
      status := "PRED_COMPILE_ERROR"
      compileError := some errMsg
      datasetCorrect := row.datasetCorrect
      verdict := none
      method := "pred-compile-error"
      hasCert := false
      certKind := none
      contractRel := .none
      hasContractCert := false
      witnesses := #[]
      junkHazardsRef := #[]
      junkHazardsPred := #[]
      elapsedMs := t1 - t0
      refDeclName := refDeclName?.map Name.toString
      predDeclName := none
      refElaborated := refElab?
    }, none)
  | .ok (rowEnv, ty1, ty2, refDeclName, predDeclName, usedCombinedSrc) =>
    let autoMap ← extractDeclAutoBoundVars baseEnv usedCombinedSrc #[refDeclName, predDeclName]
    let refElab? ← inspectStmtInEnvSafe baseEnv rowEnv ty1 (autoMap.get? refDeclName) "ref"
    let predElab? ← inspectStmtInEnvSafe baseEnv rowEnv ty2 (autoMap.get? predDeclName) "pred"
    let coreCtx : Core.Context := {
      fileName := s!"<{row.sampleId}>"
      fileMap := FileMap.ofString ""
      maxHeartbeats := 0
    }
    let coreState : Core.State := { env := rowEnv }
    let diag ← IO.mkRef ({} : Pass2Diag)
    try
      let act : TermElabM (DiffResult × Option (Expr × Expr) × Option Bool × Option String × Option Bool × Option String) := do
        let (res, rPair?) ← compareExprsWithResidualProof ty1 ty2 none none (some diag)
        let isOpen :=
          res.verdict == Verdict.unknown || res.verdict == Verdict.impliesLeftOnly || res.verdict == Verdict.impliesRightOnly
        if evalDownstream && isOpen then
          let ty1G ← generalizeUniverseMVars ty1
          let ty2G ← generalizeUniverseMVars ty2
          let rawIffGoal := mkApp2 (Lean.mkConst ``Iff) ty1G ty2G
          let (dSolved, dTac) ←
            match ← runDownstreamBaselineProver rawIffGoal with
            | some (tac, _) => pure (some true, some tac)
            | none => pure (some false, none)
          let (rSolved, rTac) ←
            match rPair? with
            | some (rExpr, suffPrf) =>
              match ← runDownstreamBaselineProver rExpr with
              | some (tacR, prfR) =>
                let liftedPrf := mkApp suffPrf prfR
                let liftedGoal ← inferType liftedPrf
                if (← verifyVerdictCert ty1G ty2G .equivalent "downstream_residual" liftedGoal liftedPrf).isSome then
                  pure (some true, some tacR)
                else
                  pure (some false, none)
              | none => pure (some false, none)
            | none => pure (some false, none)
          return (res, rPair?, dSolved, dTac, rSolved, rTac)
        else
          return (res, rPair?, none, none, none, none)
      let ((res : DiffResult), rPair?, dsDirectSolved?, dsDirectTac?, dsResSolved?, dsResTac?) :=
        (← (act.run' {} {}).toIO coreCtx coreState).1
      let s1Ref := (res.statementTruth.map (fun t => t.left.status == .refutedFalse)).getD false
      let s2Ref := (res.statementTruth.map (fun t => t.right.status == .refutedFalse)).getD false
      let s1RefWit? := res.statementTruth.bind (·.left.witness)
      let s2RefWit? := res.statementTruth.bind (·.right.witness)
      let t1 ← IO.monoMsNow
      return ({
        sampleId := row.sampleId
        problemId := row.problemId
        status := "OK"
        compileError := none
        datasetCorrect := row.datasetCorrect
        verdict := some res.verdict
        method := res.method
        hasCert := res.kernelCert.isSome
        certKind := res.kernelCert.map (fun (kc : KernelCert) => kc.certKind)
        contractRel := res.contractRel
        hasContractCert := res.contractCert.isSome
        alignment := res.alignment
        allAlignmentsRefuted := res.allAlignmentsRefuted
        witnesses := res.witnesses
        junkHazardsRef := res.leftSanity.junkHazards
        junkHazardsPred := res.rightSanity.junkHazards
        elapsedMs := t1 - t0
        residualStatus := res.residual.map (fun (rr : ResidualReduction) => rr.status)
        residualTarget := res.residual.bind (fun (rr : ResidualReduction) => rr.targetKind)
        residualExactness := res.residual.bind (fun (rr : ResidualReduction) => rr.exactness)
        residualStmt := res.residual.bind (fun (rr : ResidualReduction) => rr.residualStmt)
        rawAstNodes := res.residual.map (fun (rr : ResidualReduction) => rr.rawAstNodes)
        residualAstNodes := res.residual.bind (fun (rr : ResidualReduction) => rr.residualAstNodes)
        hasResidualSuffCert := (res.residual.bind (fun (rr : ResidualReduction) => rr.sufficiencyCert)).isSome
        hasResidualExactCert := (res.residual.bind (fun (rr : ResidualReduction) => rr.exactTargetCert)).isSome
        residualOps := (res.residual.map (fun (rr : ResidualReduction) => rr.opsApplied)).getD #[]
        residualRefuted := (res.residual.map (fun (rr : ResidualReduction) => rr.refuted)).getD false
        residualRefuteStatus := res.residual.bind (fun (rr : ResidualReduction) => rr.refuteStatus)
        hasResidualRefuteCert := (res.residual.bind (fun (rr : ResidualReduction) => rr.exactRefuteCert)).isSome
        residualRefuteWitness := res.residual.bind (fun (rr : ResidualReduction) => rr.refuteWitness)
        residualBeqLhs := res.residual.bind (fun (rr : ResidualReduction) => rr.beqLhsStmt)
        residualBeqRhs := res.residual.bind (fun (rr : ResidualReduction) => rr.beqRhsStmt)
        downstreamDirectSolved := dsDirectSolved?
        downstreamDirectTactic := dsDirectTac?
        downstreamResidualSolved := dsResSolved?
        downstreamResidualTactic := dsResTac?
        compactLossyStmt := res.residual.bind (fun (rr : ResidualReduction) => rr.compactLossyStmt)
        compactLossyAstNodes := res.residual.bind (fun (rr : ResidualReduction) => rr.compactLossyAstNodes)
        compactLossyOps := (res.residual.map (fun (rr : ResidualReduction) => rr.compactLossyOps)).getD #[]
        hasCompactLossyCert := (res.residual.bind (fun (rr : ResidualReduction) => rr.compactLossyCert)).isSome
        s1Proved := res.s1Proved
        s2Proved := res.s2Proved
        anySideProved := res.anySideProved
        refDeclName := some refDeclName.toString
        predDeclName := some predDeclName.toString
        levelSpecializedEquiv := res.levelSpecializedEquiv
        hasLevelSpecializedEquivCert := res.levelSpecializedEquivCert.isSome
        levelSpecializedEquivCertKind := res.levelSpecializedEquivCert.map (fun (kc : KernelCert) => kc.certKind)
        overallStatus := res.overallRelationV1.map (fun (ov : OverallRelationV1) => ov.status)
        aImpliesB := res.overallRelationV1.map (fun (ov : OverallRelationV1) => ov.aImpliesB)
        bImpliesA := res.overallRelationV1.map (fun (ov : OverallRelationV1) => ov.bImpliesA)
        hasOverallCert := (res.overallRelationV1.bind (fun (ov : OverallRelationV1) => ov.certificate)).isSome
        overallCertKind := (res.overallRelationV1.bind (fun (ov : OverallRelationV1) => ov.certificate)).map (fun (kc : KernelCert) => kc.certKind)
        overallCertTheorem := (res.overallRelationV1.bind (fun (ov : OverallRelationV1) => ov.certificate)).map (fun (kc : KernelCert) => kc.theoremType)
        refElaborated := refElab?
        predElaborated := predElab?
        universeMismatchInferences := some res.universeMismatchInferences
        pass2Diag := res.pass2Diag
        statementTruth := res.statementTruth
        logicalRelation := res.logicalRelation
        structuralDiff := res.structuralDiff
        s1Refuted := s1Ref
        s1RefuteWitness := s1RefWit?
        s2Refuted := s2Ref
        s2RefuteWitness := s2RefWit?
        equivProvedDirectly := (res.logicalRelation.map (·.equivProvedDirectly)).getD false
        aImpliesBProvedDirectly := (res.logicalRelation.map (·.aImpliesBProvedDirectly)).getD false
        bImpliesAProvedDirectly := (res.logicalRelation.map (·.bImpliesAProvedDirectly)).getD false
      }, res.kernelCert)
    catch ex =>
      let errStr := toString ex
      if (errStr.splitOn "Residual exactness rule-table invariant").length > 1 then
        throw ex
      let t1 ← IO.monoMsNow
      return ({
        sampleId := row.sampleId
        problemId := row.problemId
        status := "OK"
        compileError := some s!"runtime-fallback: {ex}"
        datasetCorrect := row.datasetCorrect
        verdict := some .unknown
        method := "runtime-fallback"
        pass2Diag := some (← diag.get)
        hasCert := false
        certKind := none
        contractRel := .none
        hasContractCert := false
        witnesses := #[]
        junkHazardsRef := #[]
        junkHazardsPred := #[]
        elapsedMs := t1 - t0
        residualStatus := some .unreduced
        refDeclName := some refDeclName.toString
        predDeclName := some predDeclName.toString
        overallStatus := some "NEITHER_PROVED"
        aImpliesB := some "UNPROVED"
        bImpliesA := some "UNPROVED"
        refElaborated := refElab?
        predElaborated := predElab?
      }, none)

def evaluateBatchRow (baseEnv : Environment) (row : BatchInputRow)
    (evalDownstream : Bool := false) : IO BatchEvalRecord := do
  return (← evaluateBatchRowDetailed baseEnv row evalDownstream).1

private def loadCompletedIds (outPath : System.FilePath) : IO (Std.HashSet String) := do
  let mut done : Std.HashSet String := {}
  if !(← outPath.pathExists) then
    return done
  let txt ← IO.FS.readFile outPath
  for line in txt.splitOn "\n" do
    let t := line.trimAscii.toString
    if !t.isEmpty then
      if let .ok j := Json.parse t then
        if let .ok sid := j.getObjValAs? String "sample_id" then
          done := done.insert sid
  return done

def isVerifiedProvedInequivRecord (rec : BatchEvalRecord) : Bool :=
  match rec.overallStatus with
  | some st => st == "INEQUIVALENT" && rec.hasOverallCert
  | none =>
    match rec.verdict with
    | some .leftTrueRightFalse | some .rightTrueLeftFalse => rec.hasCert
    | _ => false

def runCheckCompileJsonl (baseEnv : Environment) (inPath : String) (limit? : Option Nat := none) : IO Unit := do
  let rawTxt ← IO.FS.readFile inPath
  let mut rows : Array BatchInputRow := #[]
  let mut idx := 0
  for line in rawTxt.splitOn "\n" do
    let t := line.trimAscii.toString
    if !t.isEmpty then
      match parseBatchInputLine t idx with
      | .ok r => rows := rows.push r; idx := idx + 1
      | .error _ => idx := idx + 1
  if let some lim := limit? then
    rows := rows.extract 0 (min rows.size lim)

  let mut trueTotal := 0
  let mut trueOkStrict := 0
  let mut trueOkRelaxed := 0
  let mut trueLostByStrict := 0
  let mut trueRefDroppedByStrict := 0
  let mut truePredDroppedByStrict := 0
  let mut trueLostSamples : Array String := #[]
  let mut falseTotal := 0
  let mut falseOkStrict := 0
  let mut falsePredErrStrict := 0
  let mut falseRefErrStrict := 0
  let mut falsePredRescuedByRelaxed := 0

  for row in rows do
    let strictRes ← elaboratePairTypes baseEnv row false
    match row.datasetCorrect, strictRes with
    | some true, .ok _ =>
      trueTotal := trueTotal + 1
      trueOkStrict := trueOkStrict + 1
      trueOkRelaxed := trueOkRelaxed + 1
    | some true, .error cfStrict =>
      trueTotal := trueTotal + 1
      let relRes ← elaboratePairTypes baseEnv row true
      match relRes with
      | .ok _ =>
        trueOkRelaxed := trueOkRelaxed + 1
        trueLostByStrict := trueLostByStrict + 1
        let tag := match cfStrict with | .refEnvError _ _ => "REF" | .predError _ _ _ => "PRED"
        if tag == "REF" then trueRefDroppedByStrict := trueRefDroppedByStrict + 1
        else truePredDroppedByStrict := truePredDroppedByStrict + 1
        if trueLostSamples.size < 15 then
          trueLostSamples := trueLostSamples.push s!"{row.sampleId} ({row.problemId}) [{tag}]"
      | .error _ => pure ()
    | some false, .ok _ =>
      falseTotal := falseTotal + 1
      falseOkStrict := falseOkStrict + 1
    | some false, .error (.predError _ _ _) =>
      falseTotal := falseTotal + 1
      falsePredErrStrict := falsePredErrStrict + 1
      if let .ok _ ← elaboratePairTypes baseEnv row true then
        falsePredRescuedByRelaxed := falsePredRescuedByRelaxed + 1
    | some false, .error (.refEnvError _ _) =>
      falseTotal := falseTotal + 1
      falseRefErrStrict := falseRefErrStrict + 1
    | none, _ => pure ()

  IO.println "================================================================================"
  IO.println s!"  COMPILATION & relaxedAutoImplicit IMPACT AUDIT ({rows.size} rows)"
  IO.println "================================================================================"
  IO.println s!"  dataset_correct=True  ({trueTotal}) : OK(relaxed=false)={trueOkStrict}, OK(relaxed=true)={trueOkRelaxed}, lost_by_strict={trueLostByStrict} (REF={trueRefDroppedByStrict}, PRED={truePredDroppedByStrict})"
  IO.println s!"  dataset_correct=False ({falseTotal}) : OK(relaxed=false)={falseOkStrict}, PRED_COMPILE_ERROR={falsePredErrStrict} (hallucinations blocked vs relaxed=true: {falsePredRescuedByRelaxed}), REF_ENV_SKIPPED={falseRefErrStrict}"
  if !trueLostSamples.isEmpty then
    IO.println s!"  Sample correct=True dropped by relaxedAutoImplicit=false: {trueLostSamples.toList}"
  IO.println "================================================================================"

def runBatchEvalJsonl (baseEnv : Environment) (inPath outPath : String)
    (limit? : Option Nat := none) (shardIdx : Nat := 0) (numShards : Nat := 1)
    (resume : Bool := false) (evalDownstream : Bool := false) : IO Unit := do
  let rawTxt ← IO.FS.readFile inPath
  let mut rows : Array BatchInputRow := #[]
  let mut idx := 0
  for line in rawTxt.splitOn "\n" do
    let t := line.trimAscii.toString
    if !t.isEmpty then
      match parseBatchInputLine t idx with
      | .ok r =>
        if idx % (max 1 numShards) == shardIdx then
          rows := rows.push r
        idx := idx + 1
      | .error err =>
        IO.eprintln s!"[warn] Skipping malformed line {idx}: {err}"
        idx := idx + 1

  if let some lim := limit? then
    rows := rows.extract 0 (min rows.size lim)

  let outFp : System.FilePath := outPath
  if let some parent := outFp.parent then
    IO.FS.createDirAll parent

  let doneSet ← if resume then loadCompletedIds outFp else pure {}
  let mode := if resume && (← outFp.pathExists) then IO.FS.Mode.append else IO.FS.Mode.write
  let handle ← IO.FS.Handle.mk outFp mode

  let totalAssigned := rows.size
  -- Pre-warm Mathlib's `exact?` DiscrTree once before row 0 so every row across all shards
  -- runs with the exact same fixed `exactSearchFixedHeartbeats` budget (12M heartbeats).
  if totalAssigned > 0 then
    let warmCtx : Core.Context := {
      fileName := "<stat-diff-warmup>"
      fileMap := FileMap.ofString ""
      maxHeartbeats := 0
    }
    let _ ← (warmupExactSearch.run' {} {}).toIO warmCtx { env := baseEnv }
  let mut processed := 0
  let mut newlyRun := 0
  let mut compiled := 0
  let mut predErr := 0
  let mut refSkip := 0
  let mut fTotal := 0
  let mut fFpEquiv := 0
  let mut fIneq := 0
  let mut fFals := 0
  let mut fVac := 0
  let mut fImp := 0
  let mut fUnk := 0
  let mut tTotal := 0
  let mut tEquiv := 0
  let mut tUnk := 0
  let mut tDiv := 0
  let mut totalMs := 0

  for row in rows do
    processed := processed + 1
    if doneSet.contains row.sampleId then
      continue
    let rec ← evaluateBatchRow baseEnv row evalDownstream
    handle.putStrLn (toJson rec).compress
    handle.flush
    newlyRun := newlyRun + 1
    totalMs := totalMs + rec.elapsedMs
    if rec.status == "REF_ENV_SKIPPED" then
      refSkip := refSkip + 1
      IO.println s!"[{processed}/{totalAssigned}] {rec.sampleId} ({rec.problemId}) -> REF_ENV_SKIPPED ({rec.elapsedMs} ms)"
    else if rec.status == "PRED_COMPILE_ERROR" then
      predErr := predErr + 1
      IO.println s!"[{processed}/{totalAssigned}] {rec.sampleId} ({rec.problemId}) -> PRED_COMPILE_ERROR (correct={rec.datasetCorrect}) ({rec.elapsedMs} ms)"
    else
      compiled := compiled + 1
      let vStr := match rec.verdict with | some v => s!"{v}" | none => "NONE"
      let certTag := if rec.hasCert then s!" [cert:{rec.certKind.getD "?"}]" else ""
      let crelTag := if rec.contractRel != .none then s!" [contract:{rec.contractRel}]" else ""
      let resTag :=
        match rec.residualStatus with
        | some ResidualStatus.reduced =>
          let exStr := (rec.residualExactness.map ResidualExactness.toCode).getD "?"
          let tkStr := (rec.residualTarget.map ResidualTargetKind.toCode).getD "?"
          let astStr := (rec.residualAstNodes.map toString).getD "?"
          let rawStr := (rec.rawAstNodes.map toString).getD "?"
          s!" [res:{exStr}/{tkStr} ast={astStr}/{rawStr}]"
        | _ => ""
      let dsTag :=
        match rec.downstreamDirectSolved, rec.downstreamResidualSolved with
        | some d, some r => s!" [ds: ctrl={d}, treat={r}]"
        | _, _ => ""
      IO.println s!"[{processed}/{totalAssigned}] {rec.sampleId} ({rec.problemId}) -> {vStr} (correct={rec.datasetCorrect}){certTag}{crelTag}{resTag}{dsTag} ({rec.elapsedMs} ms)"
      match rec.datasetCorrect, rec.verdict with
      | some false, some .equivalent =>
        fTotal := fTotal + 1; fFpEquiv := fFpEquiv + 1
      | some false, some v =>
        fTotal := fTotal + 1
        if isVerifiedProvedInequivRecord rec then
          fIneq := fIneq + 1
        else if v == .leftFalsified || v == .rightFalsified || v == .bothFalsified then
          fFals := fFals + 1
        else if v == .vacuousLeft || v == .vacuousRight || v == .vacuousBoth then
          fVac := fVac + 1
        else if v == .impliesLeftOnly || v == .impliesRightOnly then
          fImp := fImp + 1
        else
          fUnk := fUnk + 1
      | some true, some .equivalent =>
        tTotal := tTotal + 1; tEquiv := tEquiv + 1
      | some true, some v =>
        tTotal := tTotal + 1
        if isVerifiedProvedInequivRecord rec || v == .leftFalsified || v == .rightFalsified || v == .bothFalsified then
          tDiv := tDiv + 1
        else
          tUnk := tUnk + 1
      | _, _ => pure ()

  IO.println "================================================================================"
  IO.println s!"  BATCH EVAL SUMMARY (shard {shardIdx}/{max 1 numShards}, newly run {newlyRun}/{totalAssigned})"
  IO.println "================================================================================"
  IO.println s!"  Status (OK / PRED_COMPILE_ERROR / REF_ENV_SKIPPED) : {compiled} / {predErr} / {refSkip}"
  if fTotal > 0 then
    IO.println s!"  dataset_correct=False (OK={fTotal}) : FP-Equiv={fFpEquiv}, Proved-Ineq={fIneq}, Falsified={fFals}, Vacuous={fVac}, OneWay-Imp={fImp}, UNKNOWN={fUnk}"
  if tTotal > 0 then
    IO.println s!"  dataset_correct=True  (OK={tTotal}) : Equiv={tEquiv}, UNKNOWN={tUnk}, Diverged={tDiv}"
  if newlyRun > 0 then
    IO.println s!"  Avg Latency           : {totalMs / newlyRun} ms / pair ({totalMs} ms total)"
  IO.println "================================================================================"

/-- Run Experiment B (`direct`, `split`, `residual`, or `all`) over a JSONL pair file with fresh per-arm `Core.State`. -/
def runExpBJsonl (baseEnv : Environment) (inPath outPath : String) (arm : String)
    (limit? : Option Nat := none) (shardIdx : Nat := 0) (numShards : Nat := 1)
    (resume : Bool := false) : IO Unit := do
  let raw ← IO.FS.readFile inPath
  let lines := (raw.splitOn "\n").toArray.filter (fun s => !s.trimAscii.toString.isEmpty)
  let total := match limit? with | some n => min n lines.size | none => lines.size
  let doneIds ← if resume then loadCompletedIds outPath else pure ({} : Std.HashSet String)
  if !resume then
    IO.FS.writeFile outPath ""
  let armsToRun : Array String :=
    if arm == "all" then #["direct", "split", "residual"] else #[arm]
  let mut processed := 0
  for i in [0:total] do
    if i % max 1 numShards != shardIdx then continue
    let line := lines[i]!
    let row ← match parseBatchInputLine line i with
      | .ok r => pure r
      | .error err => throw <| IO.userError s!"Line {i + 1}: {err}"
    if resume && doneIds.contains row.sampleId then
      continue
    processed := processed + 1
    let tElab0 ← IO.monoMsNow
    let outObj : Json ←
      match ← elaboratePairTypes baseEnv row false with
      | .error (.refEnvError errMsg _) =>
        let tElab1 ← IO.monoMsNow
        pure <| Json.mkObj [
          ("sample_id", toJson row.sampleId),
          ("problem_id", toJson row.problemId),
          ("status", toJson "REF_ENV_SKIPPED"),
          ("error", toJson errMsg),
          ("elab_ms", toJson (tElab1 - tElab0))
        ]
      | .error (.predError errMsg _ _) =>
        let tElab1 ← IO.monoMsNow
        pure <| Json.mkObj [
          ("sample_id", toJson row.sampleId),
          ("problem_id", toJson row.problemId),
          ("status", toJson "PRED_COMPILE_ERROR"),
          ("error", toJson errMsg),
          ("elab_ms", toJson (tElab1 - tElab0))
        ]
      | .ok (rowEnv, ty1, ty2, _, _, _) =>
        let tElab1 ← IO.monoMsNow
        let elabMs := tElab1 - tElab0
        let mut armResults : Array ExpBArmResult := #[]
        for a in armsToRun do
          let coreCtx : Core.Context := {
            fileName := s!"<{row.sampleId}:{a}>"
            fileMap := FileMap.ofString ""
            maxHeartbeats := 0
          }
          let coreState : Core.State := { env := rowEnv }
          let diag ← IO.mkRef ({} : Pass2Diag)
          let r ←
            try
              let act : TermElabM ExpBArmResult :=
                withPass2Diagnostics diag (evalExpBContractArm ty1 ty2 a row.sampleId)
              pure (← (act.run' {} {}).toIO coreCtx coreState).1
            catch ex =>
              pure { arm := a, status := "ERROR", error? := some (toString ex) }
          armResults := armResults.push r
        if arm == "all" then
          pure <| Json.mkObj [
            ("sample_id", toJson row.sampleId),
            ("problem_id", toJson row.problemId),
            ("status", toJson "OK"),
            ("elab_ms", toJson elabMs),
            ("direct", toJson armResults[0]!),
            ("split", toJson armResults[1]!),
            ("residual", toJson armResults[2]!)
          ]
        else
          let r := armResults[0]!
          pure <| Json.mkObj [
            ("sample_id", toJson row.sampleId),
            ("problem_id", toJson row.problemId),
            ("status", toJson r.status),
            ("elab_ms", toJson elabMs),
            ("arm", toJson r.arm),
            ("num_matchings", toJson r.numMatchings),
            ("alignment_complete", toJson r.alignmentComplete),
            ("raw_iff_ast_nodes", toJson r.rawIffAstNodes),
            ("target_ast_nodes", toJson r.targetAstNodes),
            ("residual_ast_nodes", toJson r.residualAstNodes?),
            ("proved_neg_T", toJson r.provedNegT),
            ("in_domain", toJson r.inDomain),
            ("has_concrete_witness", toJson r.hasConcreteWitness),
            ("all_branches_witnessed", toJson r.allBranchesWitnessed),
            ("refute_status", toJson r.refuteStatus?),
            ("refute_source", toJson r.refuteSource?),
            ("domain_check", toJson r.domainCheck?),
            ("refute_witness", toJson r.refuteWitness?),
            ("cert_kind", toJson r.certKind?),
            ("cert_theorem", toJson r.certTheorem?),
            ("target_stmt", toJson r.targetStmt?),
            ("residual_stmt", toJson r.residualStmt?),
            ("residual_ops", toJson r.residualOps),
            ("branch_details", toJson r.branchDetails),
            ("setup_ms", toJson r.setupMs),
            ("arm_ms", toJson r.armMs),
            ("error", toJson r.error?)
          ]
    let h ← IO.FS.Handle.mk outPath IO.FS.Mode.append
    h.putStrLn outObj.compress
    h.flush
    IO.println s!"[{processed}] {row.sampleId} ({arm}) done"

end LeanStatDiff