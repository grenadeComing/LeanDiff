import LeanStatDiff.Residual.Rules

namespace LeanStatDiff

open Lean Meta Elab Tactic Term

private def verifyWitnessSatisfiesBindersPre (sharedBinders : Array Expr) (preConj : Expr)
    (wbVals : Array WitnessBinderVal) : TermElabM Bool :=
  safeTryBool do
    let neededBinders ← collectNeededBinders sharedBinders #[preConj]
    let mut neededSet : Std.HashSet FVarId := {}
    for fv in neededBinders do
      neededSet := neededSet.insert fv.fvarId!
    if !neededBinders.isEmpty && wbVals.isEmpty then
      return false
    let mut usedWb := Array.replicate wbVals.size false
    let mut substFrom : Array Expr := #[]
    let mut substTo : Array Expr := #[]
    for fv in sharedBinders do
      if neededSet.contains fv.fvarId! then
        let decl ← fv.fvarId!.getDecl
        let expectedTy := decl.type.replaceFVars substFrom substTo
        if decl.binderInfo == .instImplicit then
          let mut matchedInst? : Option Expr := none
          for j in [0:wbVals.size] do
            if !usedWb[j]! && matchedInst?.isNone && wbVals[j]!.binderInfo == .instImplicit then
              let wTy ← inferType wbVals[j]!.val
              if ← safeDefEq wTy expectedTy then
                usedWb := usedWb.set! j true
                matchedInst? := some wbVals[j]!.val
          match matchedInst? with
          | some instVal =>
            substFrom := substFrom.push fv
            substTo := substTo.push instVal
          | none =>
            match ← withoutModifyingState (trySynthInstance expectedTy) with
            | .some instVal =>
              substFrom := substFrom.push fv
              substTo := substTo.push instVal
            | _ => return false
        else
          let mut matchedVal? : Option Expr := none
          -- Pass 1: exact `userName` + non-instImplicit + defEq instantiated type
          for j in [0:wbVals.size] do
            if !usedWb[j]! && matchedVal?.isNone && wbVals[j]!.binderInfo != .instImplicit &&
               wbVals[j]!.userName == decl.userName then
              let wTy ← inferType wbVals[j]!.val
              if ← safeDefEq wTy expectedTy then
                usedWb := usedWb.set! j true
                matchedVal? := some wbVals[j]!.val
          -- Pass 2 fallback: erased macro scopes on `userName` + non-instImplicit + defEq type
          if matchedVal?.isNone then
            for j in [0:wbVals.size] do
              if !usedWb[j]! && matchedVal?.isNone && wbVals[j]!.binderInfo != .instImplicit &&
                 wbVals[j]!.userName.eraseMacroScopes == decl.userName.eraseMacroScopes then
                let wTy ← inferType wbVals[j]!.val
                if ← safeDefEq wTy expectedTy then
                  usedWb := usedWb.set! j true
                  matchedVal? := some wbVals[j]!.val
          match matchedVal? with
          | some v =>
            substFrom := substFrom.push fv
            substTo := substTo.push v
          | none => return false
    let preInst := preConj.replaceFVars substFrom substTo
    if preInst.hasFVar || preInst.hasLooseBVars then
      return false
    withLCtx {} {} do
      if let some (prf, _) ← tryProveGoalExpr preInst .full then
        return ← verifyInKernel preInst prf
      return false

private def verifyWitnessSatisfiesBindersPreDetailed (sharedBinders : Array Expr) (preConj : Expr)
    (wbVals : Array WitnessBinderVal) : TermElabM (Bool × String) := do
  let res? ← safeTry do
    let neededBinders ← collectNeededBinders sharedBinders #[preConj]
    let mut neededSet : Std.HashSet FVarId := {}
    for fv in neededBinders do
      neededSet := neededSet.insert fv.fvarId!
    if !neededBinders.isEmpty && wbVals.isEmpty then
      return some (false, "no_assignment")
    let mut usedWb := Array.replicate wbVals.size false
    let mut substFrom : Array Expr := #[]
    let mut substTo : Array Expr := #[]
    for fv in sharedBinders do
      if neededSet.contains fv.fvarId! then
        let decl ← fv.fvarId!.getDecl
        let expectedTy := decl.type.replaceFVars substFrom substTo
        if decl.binderInfo == .instImplicit then
          let mut matchedInst? : Option Expr := none
          for j in [0:wbVals.size] do
            if !usedWb[j]! && matchedInst?.isNone && wbVals[j]!.binderInfo == .instImplicit then
              let wTy ← inferType wbVals[j]!.val
              if ← safeDefEq wTy expectedTy then
                usedWb := usedWb.set! j true
                matchedInst? := some wbVals[j]!.val
          match matchedInst? with
          | some instVal =>
            substFrom := substFrom.push fv
            substTo := substTo.push instVal
          | none =>
            match ← withoutModifyingState (trySynthInstance expectedTy) with
            | .some instVal =>
              substFrom := substFrom.push fv
              substTo := substTo.push instVal
            | _ => return some (false, "incomplete_assignment")
        else
          let mut matchedVal? : Option Expr := none
          for j in [0:wbVals.size] do
            if !usedWb[j]! && matchedVal?.isNone && wbVals[j]!.binderInfo != .instImplicit &&
               wbVals[j]!.userName == decl.userName then
              let wTy ← inferType wbVals[j]!.val
              if ← safeDefEq wTy expectedTy then
                usedWb := usedWb.set! j true
                matchedVal? := some wbVals[j]!.val
          if matchedVal?.isNone then
            for j in [0:wbVals.size] do
              if !usedWb[j]! && matchedVal?.isNone && wbVals[j]!.binderInfo != .instImplicit &&
                 wbVals[j]!.userName.eraseMacroScopes == decl.userName.eraseMacroScopes then
                let wTy ← inferType wbVals[j]!.val
                if ← safeDefEq wTy expectedTy then
                  usedWb := usedWb.set! j true
                  matchedVal? := some wbVals[j]!.val
          match matchedVal? with
          | some v =>
            substFrom := substFrom.push fv
            substTo := substTo.push v
          | none => return some (false, "incomplete_assignment")
    let preInst := preConj.replaceFVars substFrom substTo
    if preInst.hasFVar || preInst.hasLooseBVars then
      return some (false, "incomplete_assignment")
    withLCtx {} {} do
      if let some (prf, _) ← tryProveGoalExpr preInst .full then
        if ← verifyInKernel preInst prf then
          return some (true, "verified_shared")
      let negPre := mkApp (Lean.mkConst ``Not) preInst
      if let some (negPrf, _) ← tryProveGoalExpr negPre .full then
        if ← verifyInKernel negPre negPrf then
          return some (false, "proved_outside")
      return some (false, "unproved")
  return res?.getD (false, "unproved")

def verifyWitnessSatisfiesCandPreDetailed (cand : AlignedCandidate) (wbVals : Array WitnessBinderVal) :
    TermElabM (Bool × String) := do
  if cand.pre1.isConstOf ``True && cand.pre2.isConstOf ``True then
    return (true, "verified_shared")
  let preConj := mkAndExpr cand.pre1 cand.pre2
  let (ok1, tag1) ← verifyWitnessSatisfiesBindersPreDetailed cand.sharedBinders preConj wbVals
  if ok1 then
    return (true, tag1)
  let fallback? ← safeTry do
    let closedPre ← mkForallFVars cand.sharedBinders preConj
    if (collectLevelParams {} closedPre).params.isEmpty then
      return none
    let closedPre0 := groundLevelParamsToZero closedPre
    if closedPre0 == closedPre then
      return none
    forallBoundedTelescope closedPre0 (some cand.sharedBinders.size) fun binders0 preConj0 => do
      if binders0.size != cand.sharedBinders.size then
        return none
      return some (← verifyWitnessSatisfiesBindersPreDetailed binders0 preConj0 wbVals)
  match fallback? with
  | some (ok2, tag2) => if ok2 then return (true, tag2) else return (false, tag2)
  | none => return (false, tag1)

/-- Verify that concrete witness binder values `wbVals` make `cand.pre1 ∧ cand.pre2` kernel-provable (no re-search). -/
def verifyWitnessSatisfiesCandPre (cand : AlignedCandidate) (wbVals : Array WitnessBinderVal) :
    TermElabM Bool :=
  safeTryBool do
    if cand.pre1.isConstOf ``True && cand.pre2.isConstOf ``True then
      return true
    let preConj := mkAndExpr cand.pre1 cand.pre2
    if ← verifyWitnessSatisfiesBindersPre cand.sharedBinders preConj wbVals then
      return true
    let closedPre ← mkForallFVars cand.sharedBinders preConj
    if (collectLevelParams {} closedPre).params.isEmpty then
      return false
    let closedPre0 := groundLevelParamsToZero closedPre
    if closedPre0 == closedPre then
      return false
    forallBoundedTelescope closedPre0 (some cand.sharedBinders.size) fun binders0 preConj0 => do
      if binders0.size != cand.sharedBinders.size then
        return false
      verifyWitnessSatisfiesBindersPre binders0 preConj0 wbVals

private structure ExactBranchRefute where
  rawBranch   : Expr
  prfNegRaw   : Expr
  usedSpec    : Bool
  separation  : SeparationStatus
  domainTag   : String
  wLbl        : String
  wAssigns    : Array BindingAssignment
  wbVals      : Array WitnessBinderVal
  source      : String
  liftKind    : String := "raw_component"
  deriving Inhabited

/-- Lift `prfNegSub` (of type `¬rPre` or `¬rConc`) through `hSubEqv : rawSub ↔ rSub` to `¬(rawPre ∧ rawConc)`. -/
private def liftReducedCompNegToRawBranch (rawBranch hSubEqv prfNegSub : Expr) (isLeft : Bool) (usedSpec : Bool) :
    TermElabM (Option Expr) :=
  safeTry do
    let rawBrEff := if usedSpec then groundLevelParamsToZero rawBranch else rawBranch
    let hSubEff := if usedSpec then groundLevelParamsToZero hSubEqv else hSubEqv
    withLocalDeclD `_hBr rawBrEff fun hBr => do
      let hProj ← mkAppM (if isLeft then ``And.left else ``And.right) #[hBr]
      let hSub ← mkAppM ``Iff.mp #[hSubEff, hProj]
      mkLambdaFVars #[hBr] (mkApp prfNegSub hSub)

/-- Lift `prfNegRawSub` (of type `¬rawPre` or `¬rawConc`) directly to `¬(rawPre ∧ rawConc)`. -/
private def liftRawCompNegToRawBranch (rawBranch prfNegRawSub : Expr) (isLeft : Bool) (usedSpec : Bool) :
    TermElabM (Option Expr) :=
  safeTry do
    let rawBrEff := if usedSpec then groundLevelParamsToZero rawBranch else rawBranch
    withLocalDeclD `_hBr rawBrEff fun hBr => do
      let hProj ← mkAppM (if isLeft then ``And.left else ``And.right) #[hBr]
      mkLambdaFVars #[hBr] (mkApp prfNegRawSub hProj)

/-- Assemble `⊢ ¬targetExpr` from per-branch `¬rawBranch` proofs via `Or.elim` and verify in Lean kernel. -/
private def assembleNegTargetConCert (branchRefutes : Array ExactBranchRefute) (targetExpr : Expr)
    (certKind : String) : TermElabM (Option KernelCert) :=
  safeTry do
    if branchRefutes.isEmpty then return none
    let anySpec := branchRefutes.any (·.usedSpec)
    let items := branchRefutes.map fun br =>
      let bExpr := if anySpec then groundLevelParamsToZero br.rawBranch else br.rawBranch
      let bPrf := if anySpec && !br.usedSpec then groundLevelParamsToZero br.prfNegRaw else br.prfNegRaw
      (bExpr, bPrf)
    let (builtTarget, prfNegTarget) ← mkOrElimArray items (Lean.mkConst ``False)
    let expectedTarget := if anySpec then groundLevelParamsToZero targetExpr else targetExpr
    if !(← safeDefEq builtTarget expectedTarget) then
      return none
    let negGoal := mkApp (Lean.mkConst ``Not) expectedTarget
    mkKernelCert certKind negGoal prfNegTarget

def separationOfTag : String → SeparationStatus
  | "premise_separation" => .premise
  | "verified_shared" | "guarded_shared" => .sharedConclusion
  | "guarded_disjunction" => .disjunctive
  | "proved_outside" => .offDomain
  | _ => .unverified

def summarizeSeparation (xs : Array SeparationStatus) : SeparationStatus :=
  if xs.isEmpty || xs.contains .unverified then .unverified
  else if xs.contains .offDomain then .offDomain
  else if xs.all (· == .premise) then .premise
  else if xs.all (· == .sharedConclusion) then .sharedConclusion
  else .disjunctive

def legacyStatus (st : SeparationStatus) : String :=
  if st.certified then "REFUTED_IN_DOMAIN"
  else if st == .offDomain then "REFUTED_OFF_DOMAIN" else "REFUTED_DOMAIN_UNVERIFIED"

structure RefutationResult where
  trace : NegativeTrace := {}
  cert : Option KernelCert := none
  check : Option String := none
  details : Array String := #[]
  assignments : Array BindingAssignment := #[]
  label : Option String := none
  deriving Inhabited

/-- Specialize exactly the original telescope, including dependent instances. In
    particular a shorter residual witness is not a witness for every omitted binder. -/
def pointAt? (goal : Expr) (vals : Array WitnessBinderVal) (specialized : Bool) :
    TermElabM (Option Expr) := safeTry do
  let mut g := if specialized then groundLevelParamsToZero goal else goal
  for v in vals do
    if !g.isForall || v.val.hasFVar || v.val.hasLooseBVars || v.val.hasMVar then return none
    unless ← safeDefEq g.bindingDomain! (← inferType v.val) do return none
    g := g.bindingBody!.instantiate1 v.val
  if g.hasFVar || g.hasLooseBVars || g.hasMVar then return none
  return some g

theorem res_sep_forward {P Q : Prop} (w : P ∧ ¬ Q) : ¬(P ↔ Q) :=
  fun h => w.2 (h.mp w.1)

theorem res_sep_reverse {P Q : Prop} (w : Q ∧ ¬ P) : ¬(P ↔ Q) :=
  fun h => w.2 (h.mpr w.1)

/-- Reuse *only* the typed point returned by this search. In particular a global
    proof of ¬R is not evidence that a particular term separates the raw Iff. -/
def directPointProof (k : Expr) (vals : Array WitnessBinderVal) (w : WitnessPoint) :
    TermElabM (Option Expr) := safeTry do
  if vals.map (·.val) != w.args then return none
  if ← verifyInKernel (mkNot k) w.proof then return some w.proof
  unless k.isAppOfArity ``Iff 2 do return none
  for lem in #[``res_sep_forward, ``res_sep_reverse] do
    let h := mkApp3 (mkConst lem) (k.getArg! 0) (k.getArg! 1) w.proof
    if ← verifyInKernel (mkNot k) h then return some h
  return none

private def pointRecheck (cfg : GenerationOptions) (k : Expr) (vals : Array WitnessBinderVal)
    (w? : Option WitnessPoint) : TermElabM Bool := do
  if let some w := w? then
    if (← directPointProof k vals w).isSome then
      cfg.record fun s => {s with checkedPoints := s.checkedPoints.push "typed_proof"}
      return true
  let ok := (← proveClosedPropInKernel (mkNot k)).isSome
  cfg.record fun s => {s with checkedPoints := s.checkedPoints.push (if ok then "reproved" else "no_point_proof")}
  return ok

private def logSearch (cfg : GenerationOptions) (idx : Nat) (part : String) (proof : Expr) : IO Unit := do
  let key := s!"m{idx}.{part}"
  let iffHit := proof.getUsedConstants.any fun n => n.toString.contains "ce_iff_disagree_"
  cfg.record fun s => {s with searchedNeg := s.searchedNeg.push key, iffHits := if iffHit then s.iffHits.push key else s.iffHits}

/-- For a transformed conclusion a global Iff does not transport particular points.
    Re-check the disagreement at the original point before classifying the witness. -/
def checkConclusionPoint (b : ExactBranchData) (vals : Array WitnessBinderVal)
    (spec reduced : Bool) (point? : Option WitnessPoint := none) (cfg : GenerationOptions := {}) :
    TermElabM (Bool × String × Bool) := do
  let some c := b.cand? | return (false,"unproved",false)
  if b.guard?.isSome then
    -- Failure of a one-guard conclusion refutes the branch. Assign it to a
    -- specific component only with evidence at the point or a proved H.
    let joint := mkAndExpr c.pre1 c.pre2
    let definite := !b.hasPreComponent || b.guard? == some joint
    let unresolved := (false,if definite then "guarded_shared" else "guarded_disjunction",false)
    if vals.size != c.sharedBinders.size then return unresolved
    let raw ← mkForallFVars c.sharedBinders (mkIffExpr c.conc1 c.conc2)
    let some k ← pointAt? raw vals spec | return unresolved
    let some pre ← pointAt? (← mkForallFVars c.sharedBinders joint) vals spec | return unresolved
    if (← proveClosedPropInKernel pre).isSome then
      if ← pointRecheck cfg k vals point? then return (true,"verified_shared",true)
      if let some w := point? then
        if vals.map (·.val) == w.args then
          if ← safeTryBool (do verifyInKernel (mkNot k) (← mkAppM ``And.right #[w.proof])) then
            return (true,"verified_shared",true)
    let h ← mkForallFVars c.sharedBinders (mkIffExpr c.pre1 c.pre2)
    if let some px ← pointAt? h vals spec then
      if (← proveClosedPropInKernel (mkNot px)).isSome then return (true,"premise_separation",true)
    return unresolved
  let trivialDom := c.pre1.isConstOf ``True && c.pre2.isConstOf ``True
  let unknown := if trivialDom then (true,"verified_shared",false) else (false,"incomplete_assignment",false)
  if vals.size != c.sharedBinders.size then return unknown
  let some raw := b.rawConcExpr? | return unknown
  let some k ← pointAt? raw vals spec | return unknown
  if reduced && b.rConcExpr? != some raw then
    unless ← pointRecheck cfg k vals point? do return if trivialDom then unknown else (false,"point_unverified",false)
  if trivialDom then return (true,"verified_shared",true)
  let g ← mkForallFVars c.sharedBinders (mkAndExpr c.pre1 c.pre2)
  let some pre ← pointAt? g vals spec | return unknown
  if (← proveClosedPropInKernel pre).isSome then return (true,"verified_shared",true)
  if (← proveClosedPropInKernel (mkNot pre)).isSome then return (false,"proved_outside",true)
  return (false,"unproved",true)

def savedTag (part : EvidenceComponent) : String :=
  match part with
  | .premise => "evidence_premise"
  | .shared => "evidence_shared"
  | .unconditional => "evidence_unconditional"

private def recovered (b : ExactBranchData) (s : BranchSeparation) : ExactBranchRefute :=
  let f := s.fact
  let vals := f.point?.map (fun w => w.args.map fun x => (⟨.anonymous,.default,x⟩ : WitnessBinderVal))
  let tag := match f.component with
    | .premise => "premise_separation"
    | .shared => "verified_shared"
    | .unconditional => "unproved"
  {
    rawBranch := b.rawBranch, prfNegRaw := s.proof, usedSpec := f.specialized,
    separation := separationOfTag tag, domainTag := tag, wLbl := f.label,
    wAssigns := f.assignments, wbVals := vals.getD #[], source := savedTag f.component, liftKind := "contract_direction" }

/-- Try to refute one surviving contract branch `b` recursively (reduced pre → raw pre fallback → reduced conc → raw conc fallback → P0 definitional reconstruction → P1 domain-constrained re-search),
    enforcing strict domain validity (`pre1 ∧ pre2`) on conclusion refutations. -/
private def refuteContractBranchRecursive (cfg : GenerationOptions) (tried : IO.Ref Bool) (b : ExactBranchData) (idx : Nat)
    (enablePass2 : Bool) (enableRawFallback : Bool)
    (enableDefReconstruct : Bool := false) (enableDomainResearch : Bool := false) :
    TermElabM (Option ExactBranchRefute) := do
  if let some sep := b.saved? then
    if sep.fact.component != .unconditional then return some (recovered b sep)
  if let some prf := b.refutePrf? then
    let prReason := b.pruneReason?.getD "pruned_in_domain"
    let dTag := if prReason == "pruned_premise" then "premise_separation" else "verified_shared"
    return some {
      rawBranch := b.rawBranch, prfNegRaw := prf, usedSpec := false,
      separation := separationOfTag dTag, domainTag := dTag, wLbl := s!"m{idx}:{prReason}", wAssigns := b.pruneAssignments, wbVals := #[],
      source := prReason, liftKind := "branch_prune"
    }

  -- 1. Reduced premise component `rPre` (premise separation is always in-domain)
  if b.hasPreComponent then
    if let (some rPre, some hPreEqv) := (b.rPreExpr?, b.hPreEqv?) then
      cfg.record fun t => {t with refuteCalls := t.refuteCalls+1}
      let point ← IO.mkRef none
      if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegRPre) ←
          tryRefuteStatementWithSpecDetailed rPre (enablePass2 := enablePass2) (point? := some point) then
        logSearch cfg idx "pre" prfNegRPre
        if let some prfNegRaw ← liftReducedCompNegToRawBranch b.rawBranch hPreEqv prfNegRPre true usedSpec then
          let pointOK ← safeTryBool do
            let some raw := b.rawPreExpr? | return false
            if raw == rPre then return true
            if wbVals.isEmpty || !b.cand?.any (·.sharedBinders.size == wbVals.size) then return false
            let some p ← pointAt? raw wbVals usedSpec | return false
            return ← pointRecheck cfg p wbVals (← point.get)
          return some {
            rawBranch := b.rawBranch, prfNegRaw, usedSpec, separation := .premise,
            domainTag := "premise_separation",
            wLbl, wAssigns := if pointOK then wAssigns else #[], wbVals, source := "residual_pre", liftKind := "component_iff"
          }

  -- 2. Original premise component fallback `rawPre` (only if reduced premise changed it)
  if enableRawFallback && b.hasPreComponent then
    if let some rawPre := b.rawPreExpr? then
      let differs := match b.rPreExpr? with | some rp => rp != rawPre | none => true
      if differs then
        tried.set true
        cfg.record fun t => {t with refuteCalls := t.refuteCalls+1}
        if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegRawPre) ←
            tryRefuteStatementWithSpecDetailed rawPre (enablePass2 := enablePass2) then
          if let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch prfNegRawPre true usedSpec then
            return some {
              rawBranch := b.rawBranch, prfNegRaw, usedSpec, separation := .premise,
              domainTag := "premise_separation",
              wLbl, wAssigns, wbVals, source := "raw_pre_fallback"
            }

  let mut pendingConclusion? : Option ExactBranchRefute := none

  -- 3. Reduced conclusion component `rConc` (requires `pre1 ∧ pre2` for in-domain)
  if b.hasConcComponent then
    if let (some rConc, some hConcEqv) := (b.rConcExpr?, b.hConcEqv?) then
      cfg.record fun t => {t with refuteCalls := t.refuteCalls+1}
      let point ← IO.mkRef none
      if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegRConc) ←
          tryRefuteStatementWithSpecDetailed rConc (enablePass2 := enablePass2) (point? := some point) then
        logSearch cfg idx "conc" prfNegRConc
        if let some prfNegRaw ← liftReducedCompNegToRawBranch b.rawBranch hConcEqv prfNegRConc false usedSpec then
          let (okDom, domTag, pointOK) ← checkConclusionPoint b wbVals usedSpec true (← point.get) cfg
          let recRes : ExactBranchRefute := {
            rawBranch := b.rawBranch, prfNegRaw, usedSpec, separation := separationOfTag domTag,
            domainTag := domTag,
            wLbl, wAssigns := if pointOK then wAssigns else #[], wbVals, source := "residual_conc", liftKind := "component_iff"
          }
          if okDom then
            return some recRes
          else
            pendingConclusion? := some recRes

  -- 4. Original conclusion component fallback `rawConc` (only if reduced conclusion changed it)
  if enableRawFallback && b.hasConcComponent then
    if let some rawConc := b.rawConcExpr? then
      let differs := match b.rConcExpr? with | some rc => rc != rawConc | none => true
      if differs then
        tried.set true
        cfg.record fun t => {t with refuteCalls := t.refuteCalls+1}
        if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegRawConc) ←
            tryRefuteStatementWithSpecDetailed rawConc (enablePass2 := enablePass2) then
          if let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch prfNegRawConc false usedSpec then
            let (okDom, domTag, pointOK) ← checkConclusionPoint b wbVals usedSpec false
            let recRes : ExactBranchRefute := {
              rawBranch := b.rawBranch, prfNegRaw, usedSpec, separation := separationOfTag domTag,
              domainTag := domTag,
              wLbl, wAssigns := if pointOK then wAssigns else #[], wbVals, source := "raw_conc_fallback"
            }
            if okDom then
              return some recRes
            else if pendingConclusion?.isNone then
              pendingConclusion? := some recRes

  -- 5. P0: Definitional witness reconstruction (no new non-definitional search)
  if enableDefReconstruct && b.hasConcComponent then
    if let (some cand, some rawConc) := (b.cand?, b.rawConcExpr?) then
      let seedWb := match pendingConclusion?,b.seed? with
        | some off,_ => off.wbVals
        | none,some seed => seed.args.map fun x => (⟨.anonymous,.default,x⟩ : WitnessBinderVal)
        | _,_ => #[]
      if let some rr ← tryReconstructConclusionWithDefs cand rawConc seedWb then
        if let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch rr.prfNegComp false rr.usedSpec then
          return some {
            rawBranch := b.rawBranch, prfNegRaw, usedSpec := rr.usedSpec, separation := separationOfTag rr.domainTag,
            domainTag := rr.domainTag, wLbl := rr.wLbl, wAssigns := rr.wAssigns,
            wbVals := rr.wbVals, source := rr.source
          }

  -- 6. P1: Domain-constrained re-search (P1a definitional premise, P1b shared-domain conclusion `G_π`)
  if enableDomainResearch then
    if b.hasPreComponent then
      if let (some cand, some rawPre) := (b.cand?, b.rawPreExpr?) then
        if let some rr ← tryDomainResearchPremise cand rawPre enablePass2 then
          if let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch rr.prfNegComp true rr.usedSpec then
            return some {
              rawBranch := b.rawBranch, prfNegRaw, usedSpec := rr.usedSpec, separation := separationOfTag rr.domainTag,
              domainTag := rr.domainTag, wLbl := rr.wLbl, wAssigns := rr.wAssigns,
              wbVals := rr.wbVals, source := rr.source
            }
    if b.hasConcComponent then
      if let (some cand, some rawConc) := (b.cand?, b.rawConcExpr?) then
        if let some rr ← tryDomainResearchConclusion cand rawConc enablePass2 (requireDefs := pendingConclusion?.isNone && b.seed?.isNone) then
          if let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch rr.prfNegComp false rr.usedSpec then
            return some {
              rawBranch := b.rawBranch, prfNegRaw, usedSpec := rr.usedSpec, separation := separationOfTag rr.domainTag,
              domainTag := rr.domainTag, wLbl := rr.wLbl, wAssigns := rr.wAssigns,
              wbVals := rr.wbVals, source := rr.source
            }

  let some sep := b.saved? | return pendingConclusion?
  let previous := recovered b sep
  let some fresh := pendingConclusion? | return some previous
  -- Always select an intact record. Never graft assignments onto another proof.
  if previous.usedSpec == fresh.usedSpec && previous.separation == fresh.separation &&
      fresh.wAssigns.isEmpty && !previous.wAssigns.isEmpty && sep.fact.point?.isSome then
    return some previous
  return some fresh

/-- One proof assembly path for one or many alignments. Each branch carries an actual
    proof of its negation. Do not infer the winning algorithm from its lift operation. -/
def certifyExactContractRefutationRecursive
    (branches : Array ExactBranchData) (target : Expr)
    (pass2 fb reconstruct research : Bool) (cfg : GenerationOptions := {}) : TermElabM RefutationResult := do
  let tried ← IO.mkRef false
  let mut solved : Array ExactBranchRefute := #[]
  let mut details := #[]
  for idx in [0:branches.size] do
    let some br ← refuteContractBranchRecursive cfg tried branches[idx]! idx pass2 fb reconstruct research
      | return { trace := { triedRawFallback := ← tried.get }, details := details.push s!"m{idx}:open" }
    solved := solved.push br
    details := details.push s!"m{idx}:{br.source}({br.domainTag}):{br.wLbl}"
  let paths := solved.map (·.source)
  let kind := if paths.any (fun s => s == "raw_pre_fallback" || s == "raw_conc_fallback") then
      "residual_refuted_raw_fallback" else "residual_refuted_exact_target"
  let some kc ← assembleNegTargetConCert solved target kind
    | throwError "kernel rejected branch assembly"
  let sep := summarizeSeparation (solved.map (·.separation))
  let assigns := solved.flatMap (·.wAssigns)
  let allConcrete := (solved.zip branches).all fun (br,b) =>
    !br.wAssigns.isEmpty && b.cand?.any fun cand =>
      if b.saved?.any (fun sep => savedTag sep.fact.component == br.source) then
        b.saved?.any (fun sep => sep.fact.point?.any (fun w => w.args.size == cand.sharedBinders.size))
      else if b.refutePrf?.isSome then b.pruneComplete
      else br.wbVals.size == cand.sharedBinders.size &&
        br.wbVals.all (fun x => !(x.val.hasFVar || x.val.hasLooseBVars || x.val.hasMVar))
  for br in solved do
    if let some srcs := extractPass2SourcesFromLabel br.wLbl then recordPass2CertVerified srcs
  let neg : NegativeTrace := {
    refutedTarget := true
    inDomainSepStatus := some sep
    concreteWitness? := if allConcrete then some assigns else none
    universeSpecialized := solved.any (·.usedSpec)
    triedRawFallback := ← tried.get
    winningPath := paths
    liftKind := some (if solved.size == 1 then solved[0]!.liftKind else "or_elim")
  }
  return {
    trace := neg, cert := some kc, details, assignments := assigns,
    label := some (String.intercalate " | " (solved.map (·.wLbl)).toList),
    check := some (if solved.size == 1 then solved[0]!.domainTag else sep.toCode) }

/-- Try symmetric refutation of `EXACT` `rExpr` (`⊢ ¬R`) and certify `⊢ ¬Target` via `exactPrf : R ↔ Target`. -/
def certifyExactRefutation (rExpr targetExpr exactPrf : Expr) (enablePass2 : Bool := false) :
    TermElabM (Bool × Option String × Array BindingAssignment × Array WitnessBinderVal × Option KernelCert) := do
  let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegR) ← tryRefuteStatementWithSpecDetailed rExpr (enablePass2 := enablePass2)
    | return (false, none, #[], #[], none)
  let targetEff := if usedSpec then groundLevelParamsToZero targetExpr else targetExpr
  let exactPrfEff := if usedSpec then groundLevelParamsToZero exactPrf else exactPrf
  let negTargetGoal := mkApp (Lean.mkConst ``Not) targetEff
  let refCert? ← safeTry do
    let negTargetPrf ← withLocalDeclD `_hT targetEff fun hT => do
      let hR ← mkAppM ``Iff.mpr #[exactPrfEff, hT]
      mkLambdaFVars #[hT] (mkApp prfNegR hR)
    mkKernelCert "residual_refuted_exact_target" negTargetGoal negTargetPrf
  match refCert? with
  | some rc =>
    if let some srcs := extractPass2SourcesFromLabel wLbl then
      recordPass2CertVerified srcs
    return (true, some wLbl, wAssigns, wbVals, some rc)
  | none =>
    if (extractPass2SourcesFromLabel wLbl).isSome then
      recordPass2CertLiftFailure
    return (false, none, #[], #[], none)

/-- Check whether a certified refutation of a `Target_con` residual counts as in-domain (premise refutations exempt). -/
def isContractRefutationInDomain (cleanDatas : Array ExactBranchData) (wbVals : Array WitnessBinderVal) :
    TermElabM Bool := do
  let survivors := cleanDatas.filter (·.refutePrf?.isNone)
  if survivors.isEmpty then
    return false
  if survivors.size == 1 then
    let b := survivors[0]!
    if b.hasPreComponent && !b.hasConcComponent then
      -- Premise-only refutation (`rPre`): explicitly exempt from `pre1 ∧ pre2` check.
      return true
    if b.hasPreComponent && b.hasConcComponent then
      let preRefuted ←
        match b.rPreExpr? with
        | some rp => pure (← tryRefuteStatementWithSpecDetailed rp).isSome
        | none => pure false
      if preRefuted then
        return true
    match b.cand? with
    | some c => return ← verifyWitnessSatisfiesCandPre c wbVals
    | none => return false
  else
    -- Disjunction of surviving alignment branches: requires every branch to have an in-domain refutation.
    for b in survivors do
      let preOk ←
        if b.hasPreComponent then
          match b.rPreExpr? with
          | some rp => pure (← tryRefuteStatementWithSpecDetailed rp).isSome
          | none => pure false
        else pure false
      if !preOk then
        if !b.hasConcComponent then
          return false
        let concOk ←
          match b.cand?, b.rConcExpr? with
          | some c, some rcExpr =>
            match ← tryRefuteStatementWithSpecDetailed rcExpr with
            | some (_, _, _, _, bWb, _) => verifyWitnessSatisfiesCandPre c bWb
            | none => pure false
          | _, _ => pure false
        if !concOk then
          return false
    return true

end LeanStatDiff
