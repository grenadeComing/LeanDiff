import Lean
import LeanStatDiff.Types
import LeanStatDiff.Cert

namespace LeanStatDiff

open Lean Meta Elab Term

/-- Make a conjunction of an array of propositions (`True` if empty). -/
def mkAndArray (ps : Array Expr) : Expr :=
  if h : ps.size = 0 then
    mkConst ``True
  else
    let init := ps[ps.size - 1]
    (List.range (ps.size - 1)).reverse.foldl
      (fun acc idx =>
        if hIdx : idx < ps.size then
          mkApp2 (mkConst ``And) ps[idx] acc
        else acc)
      init

/-- Recursively split top-level `And` conjuncts of a proposition. -/
partial def flattenAnd (p : Expr) : Array Expr :=
  if p.isAppOfArity ``And 2 then
    flattenAnd (p.getArg! 0) ++ flattenAnd (p.getArg! 1)
  else if p.isConstOf ``True then
    #[]
  else
    #[p]

/-- Recursively split a proof term `prf` of conjunction `ty` into its atomic proofs (matching `flattenAnd`). -/
partial def splitAndProofs (ty prf : Expr) : MetaM (Array Expr) := do
  if ty.isAppOfArity ``And 2 then
    let lhsPrf ← mkAppM ``And.left #[prf]
    let rhsPrf ← mkAppM ``And.right #[prf]
    let p0 ← splitAndProofs (ty.getArg! 0) lhsPrf
    let p1 ← splitAndProofs (ty.getArg! 1) rhsPrf
    return p0 ++ p1
  else if ty.isConstOf ``True then
    return #[]
  else
    return #[prf]

/-- Reassemble a proof of `targetTy` from flat atomic proofs (starting at `idxRef`, matching `flattenAnd`). -/
partial def reassembleAndProof (targetTy : Expr) (atoms : Array Expr) (idxRef : IO.Ref Nat) : MetaM Expr := do
  if targetTy.isAppOfArity ``And 2 then
    let p0 ← reassembleAndProof (targetTy.getArg! 0) atoms idxRef
    let p1 ← reassembleAndProof (targetTy.getArg! 1) atoms idxRef
    mkAppM ``And.intro #[p0, p1]
  else if targetTy.isConstOf ``True then
    return mkConst ``True.intro
  else
    let i ← idxRef.get
    idxRef.set (i + 1)
    if h : i < atoms.size then
      return atoms[i]
    else
      throwError "reassembleAndProof: insufficient atom proofs"

/-- Decomposed form of a statement inside a telescope. -/
structure DecomposedView where
  bindersInOrder : Array Expr  -- Non-Prop binders (object vars + data-carrying typeclasses) in telescope order
  objVars : Array Expr         -- Non-Prop object variables (x₁ : T₁) ... (xₖ : Tₖ)
  instVars : Array Expr        -- Data-carrying typeclass instances [Group G], [CommRing R], ...
  hypVars : Array Expr         -- Propositional hypotheses (including Prop-valued classes like [IsDomain R])
  flatHyps : Array Expr        -- Flattened atomic conjuncts of propositional hypotheses
  preExpr : Expr               -- Conjunction H₁ ∧ ... ∧ Hₘ (or `True` if none)
  concExpr : Expr              -- Conclusion C(x)
  hasDepProofFVar : Bool       -- True if concExpr or non-Prop binder types depend on proof terms hᵢ
  deriving Inhabited

/-- Inspect a telescope `fvars` + `body` and partition into object binders, typeclass instances, and hypotheses. -/
def buildDecomposedView (fvars : Array Expr) (body : Expr) : MetaM DecomposedView := do
  let mut bindersInOrder : Array Expr := #[]
  let mut objVars : Array Expr := #[]
  let mut instVars : Array Expr := #[]
  let mut hypVars : Array Expr := #[]
  let mut flatHyps : Array Expr := #[]
  for fv in fvars do
    let decl ← fv.fvarId!.getDecl
    let ty := decl.type
    if decl.binderInfo == .instImplicit then
      bindersInOrder := bindersInOrder.push fv
      instVars := instVars.push fv
    else if ← isProp ty then
      hypVars := hypVars.push fv
      flatHyps := flatHyps ++ flattenAnd ty
    else
      bindersInOrder := bindersInOrder.push fv
      objVars := objVars.push fv
  let mut hasDep := false
  for hv in hypVars do
    if body.containsFVar hv.fvarId! then
      hasDep := true
    for bv in bindersInOrder do
      let bty ← inferType bv
      if bty.containsFVar hv.fvarId! then
        hasDep := true
  let preExpr := mkAndArray flatHyps
  return {
    bindersInOrder, objVars, instVars, hypVars, flatHyps, preExpr,
    concExpr := body,
    hasDepProofFVar := hasDep
  }

/--
Direct proof-producing contract decomposition (`Zero-TCB` helper):
Converts `s : Prop` into `(contractForm, prfIff : s ↔ contractForm)` where
`contractForm = ∀ bindersInOrder, preExpr → concExpr`, verified directly via `verifyInKernel` (`Lean.addDecl`).
-/
def checkedContractDecomp? (s : Expr) : MetaM (Option (Expr × Expr)) :=
  tryCatchRuntimeEx
    (forallTelescope s fun fvars body => do
      let v ← buildDecomposedView fvars body
      if v.hasDepProofFVar then
        return none
      let contractForm ← mkForallFVars v.bindersInOrder (← mkArrow v.preExpr v.concExpr)
      if ← withoutModifyingState (isDefEq s contractForm) then
        let prf := mkApp (mkConst ``Iff.refl) s
        if ← verifyInKernel (mkApp2 (mkConst ``Iff) s contractForm) prf then
          return some (contractForm, prf)
      -- mp : s → contractForm
      let mp ← withLocalDeclD `_hOrig s fun hOrig => do
        withLocalDeclD `_hPre v.preExpr fun hPre => do
          let atoms ← splitAndProofs v.preExpr hPre
          let idxRef ← IO.mkRef 0
          let mut hypPrfMap : Std.HashMap FVarId Expr := {}
          for hv in v.hypVars do
            let hTy ← inferType hv
            let rePrf ← reassembleAndProof hTy atoms idxRef
            hypPrfMap := hypPrfMap.insert hv.fvarId! rePrf
          let mut callArgs : Array Expr := #[]
          for fv in fvars do
            if let some p := hypPrfMap.get? fv.fvarId! then
              callArgs := callArgs.push p
            else
              callArgs := callArgs.push fv
          let term := mkAppN hOrig callArgs
          mkLambdaFVars (#[hOrig] ++ v.bindersInOrder ++ #[hPre]) term
      -- mpr : contractForm → s
      let mpr ← withLocalDeclD `_hCanon contractForm fun hCanon => do
        let mut atomPrfs : Array Expr := #[]
        for hv in v.hypVars do
          let hTy ← inferType hv
          let ps ← splitAndProofs hTy hv
          atomPrfs := atomPrfs ++ ps
        let idxRef ← IO.mkRef 0
        let prePrf ← reassembleAndProof v.preExpr atomPrfs idxRef
        let term := mkAppN hCanon (v.bindersInOrder.push prePrf)
        mkLambdaFVars (#[hCanon] ++ fvars) term
      let prf ← mkAppM ``Iff.intro #[mp, mpr]
      let iffGoal := mkApp2 (mkConst ``Iff) s contractForm
      if ← verifyInKernel iffGoal prf then
        return some (contractForm, prf)
      return none)
    (fun _ => return none)
/-- Keep the original proof-producing API and its reflexive fallback for inference. -/
def proveContractDecomp (s : Expr) : MetaM (Expr × Expr) := do
  match ← checkedContractDecomp? s with
  | some pair => return pair
  | none => return (s, mkApp (mkConst ``Iff.refl) s)

/-- Generate permutations of `[0, ..., n-1]` for small `n` (`n ≤ 3` all permutations, else identity + swaps). -/
def candidatePermutations (n : Nat) : Array (Array Nat) :=
  match n with
  | 0 => #[#[]]
  | 1 => #[#[0]]
  | 2 => #[#[0, 1], #[1, 0]]
  | 3 => #[#[0, 1, 2], #[1, 0, 2], #[0, 2, 1], #[2, 1, 0], #[1, 2, 0], #[2, 0, 1]]
  | _ =>
    let idPerm := Array.range n
    let swaps := (List.range (n - 1)).toArray.map fun i =>
      idPerm.set! i (i + 1) |>.set! (i + 1) i
    #[idPerm] ++ swaps

/-- Relation between data-carrying typeclass constraints of `S₁` and `S₂`. -/
inductive TypeclassRel where
  | equivalent      -- Both contexts synthesize each other's instances
  | leftBroader     -- S₂'s instances synthesize S₁'s instances, but NOT vice versa
  | rightBroader    -- S₁'s instances synthesize S₂'s instances, but NOT vice versa
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Relationship between universe parameters of `s1` and `s2` for an aligned candidate. -/
inductive LevelAlignKind where
  | exactOrBijective  -- Same universe parameters up to bijective renaming (full-universe `EQUIVALENT` allowed)
  | rightSpecialized  -- `s2` specialized to match `s1`'s universe levels (only `s2 → s1` or `¬s2[σ]` allowed)
  | leftSpecialized   -- `s1` specialized to match `s2`'s universe levels (only `s1 → s2` or `¬s1[σ]` allowed)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Aligned pair of decomposed views living in a SINGLE shared `LocalContext` (`sharedBinders`). -/
structure AlignedCandidate where
  permDesc : String
  isIdentityOrder : Bool
  isNameMatched : Bool := false
  varPairs : Array (String × String × String) := #[]
  tcRel : TypeclassRel
  sharedBinders : Array Expr  -- Ordered (objVars + instVars) of the host context
  pre1 : Expr
  conc1 : Expr
  pre2 : Expr
  conc2 : Expr
  numHyps1 : Nat
  numHyps2 : Nat
  map2to1Idx : Array Nat      -- Permutation mapping v2.objVars[j] -> v1.objVars[map2to1Idx[j]]
  c1Form : Expr               -- Closed canonical form ∀ sharedBinders, pre1 → conc1
  c2Form : Expr               -- Closed canonical form ∀ sharedBinders, pre2 → conc2
  s1IffC1? : Option Expr := none  -- Verified `S₁ ↔ c1Form`
  s2IffC2? : Option Expr := none  -- Verified `S₂ ↔ c2Form`
  s1ToC1?  : Option Expr := none  -- Verified `S₁ → c1Form` (when tcRel = .leftBroader)
  s2ToC2?  : Option Expr := none  -- Verified `S₂ → c2Form` (when tcRel = .rightBroader)
  broadBinders      : Array Expr := #[]   -- Broad view's `bindersInOrder` (for typeclass separation)
  broadPre          : Option Expr := none -- Broad view's `preExpr`
  narrowDomInBroad? : Option Expr := none -- Existential encoding `∃ missingInsts, vNarrow.preExpr` in `broadBinders`
  s1Eff             : Expr := default     -- Effective `S₁` (exact or level-specialized) for this candidate
  s2Eff             : Expr := default     -- Effective `S₂` (exact or level-specialized) for this candidate
  levelAlignKind    : LevelAlignKind := .exactOrBijective
  deriving Inhabited

/-- Invert a permutation `p` of `[0, ..., k-1]`. -/
def invertPermutation (p : Array Nat) : Array Nat := Id.run do
  let k := p.size
  let mut inv := Array.replicate k 0
  for i in [0:k] do
    if p[i]! < k then
      inv := inv.set! p[i]! i
  return inv

/--
Translate `(vSrc.bindersInOrder, vSrc.preExpr, vSrc.concExpr)` into `vDst`'s `LocalContext`,
returning `(mappedArgsForSrc, preTrans, concTrans)`.
-/
def translateIntoContextWithArgs (vSrc vDst : DecomposedView) (srcToDstObjIdx : Array Nat) :
    MetaM (Option (Array Expr × Expr × Expr)) := do
  if vSrc.objVars.size != vDst.objVars.size then return none
  if vSrc.hasDepProofFVar || vDst.hasDepProofFVar then return none
  let k := vSrc.objVars.size
  let mut substFrom : Array Expr := #[]
  let mut substTo : Array Expr := #[]
  let mut objCounter : Nat := 0

  for fvSrc in vSrc.bindersInOrder do
    let decl ← fvSrc.fvarId!.getDecl
    let expectedTy := decl.type.replaceFVars substFrom substTo
    if decl.binderInfo == .instImplicit then
      match ← withoutModifyingState (trySynthInstance expectedTy) with
      | .some instExpr =>
        substFrom := substFrom.push fvSrc
        substTo := substTo.push instExpr
      | _ => return none
    else
      if objCounter >= k then return none
      let dstIdx := srcToDstObjIdx[objCounter]!
      if dstIdx >= k then return none
      let dstVar := vDst.objVars[dstIdx]!
      let dstTy ← inferType dstVar
      let tyOk ← withoutModifyingState (isDefEq dstTy expectedTy)
      if !tyOk then return none
      substFrom := substFrom.push fvSrc
      substTo := substTo.push dstVar
      objCounter := objCounter + 1

  let preTrans := vSrc.preExpr.replaceFVars substFrom substTo
  let concTrans := vSrc.concExpr.replaceFVars substFrom substTo
  for fvSrc in vSrc.bindersInOrder ++ vSrc.hypVars do
    if preTrans.containsFVar fvSrc.fvarId! || concTrans.containsFVar fvSrc.fvarId! then
      return none
  return some (substTo, preTrans, concTrans)

/-- Legacy projection wrapper over `translateIntoContextWithArgs`. -/
def translateIntoContext (vSrc vDst : DecomposedView) (srcToDstObjIdx : Array Nat) :
    MetaM (Option (Expr × Expr)) := do
  return (← translateIntoContextWithArgs vSrc vDst srcToDstObjIdx).map fun (_, p, c) => (p, c)

private partial def buildNarrowDomRec (vNarrow vBroad : DecomposedView) (narrowToBroadObjIdx : Array Nat)
    (idx objCounter : Nat) (substFrom substTo missingInstFVars : Array Expr) : MetaM (Option Expr) := do
  if idx >= vNarrow.bindersInOrder.size then
    let preMapped := vNarrow.preExpr.replaceFVars substFrom substTo
    for fv in vNarrow.bindersInOrder ++ vNarrow.hypVars do
      if preMapped.containsFVar fv.fvarId! then
        return none
    let mut res := preMapped
    for fvInst in missingInstFVars.reverse do
      let pred ← mkLambdaFVars #[fvInst] res
      res ← mkAppM ``Exists #[pred]
    return some res
  let fvNarrow := vNarrow.bindersInOrder[idx]!
  let decl ← fvNarrow.fvarId!.getDecl
  let expectedTy := decl.type.replaceFVars substFrom substTo
  if decl.binderInfo == .instImplicit then
    match ← withoutModifyingState (trySynthInstance expectedTy) with
    | .some instExpr =>
      buildNarrowDomRec vNarrow vBroad narrowToBroadObjIdx (idx + 1) objCounter
        (substFrom.push fvNarrow) (substTo.push instExpr) missingInstFVars
    | _ =>
      withLocalDecl decl.userName .default expectedTy fun newInst =>
        buildNarrowDomRec vNarrow vBroad narrowToBroadObjIdx (idx + 1) objCounter
          (substFrom.push fvNarrow) (substTo.push newInst) (missingInstFVars.push newInst)
  else
    let k := vNarrow.objVars.size
    if objCounter >= k then return none
    let dstIdx := narrowToBroadObjIdx[objCounter]!
    if dstIdx >= k then return none
    let dstVar := vBroad.objVars[dstIdx]!
    let dstTy ← inferType dstVar
    if !(← withoutModifyingState (isDefEq dstTy expectedTy)) then
      return none
    buildNarrowDomRec vNarrow vBroad narrowToBroadObjIdx (idx + 1) (objCounter + 1)
      (substFrom.push fvNarrow) (substTo.push dstVar) missingInstFVars

/--
Encode `vNarrow`'s precondition together with existential witnesses for any missing typeclasses
inside `vBroad`'s `LocalContext` (e.g. `∃ (inst : Fintype G), True`), so typeclass domain separation
never forgets that other hypotheses or canonical instances may already supply the missing class.
-/
def buildNarrowDomainExistsInBroad (vNarrow vBroad : DecomposedView) (narrowToBroadObjIdx : Array Nat) :
    MetaM (Option Expr) := do
  if vNarrow.objVars.size != vBroad.objVars.size || vNarrow.hasDepProofFVar || vBroad.hasDepProofFVar then
    return none
  tryCatchRuntimeEx
    (buildNarrowDomRec vNarrow vBroad narrowToBroadObjIdx 0 0 #[] #[] #[])
    (fun _ => return none)

/-- Construct kernel-verified `s2 ↔ c2Form` when `v2` was translated into `v1` and back. -/
private def buildPermutedIffProof (s2 s2Canon : Expr) (h2Decomp : Expr)
    (v1 v2 : DecomposedView) (args2in1 args1in2 : Array Expr)
    (pre2In1 _conc2In1 c2Form : Expr) : MetaM (Option Expr) := do
  tryCatchRuntimeEx
    (do
      let mp ← withLocalDeclD `_hS2 s2Canon fun hS2 => do
        withLocalDeclD `_hPre pre2In1 fun hPre => do
          let term := mkAppN hS2 (args2in1.push hPre)
          mkLambdaFVars (#[hS2] ++ v1.bindersInOrder ++ #[hPre]) term
      let mpr ← withLocalDeclD `_hC2 c2Form fun hC2 => do
        withLocalDeclD `_hPre2 v2.preExpr fun hPre2 => do
          let term := mkAppN hC2 (args1in2.push hPre2)
          mkLambdaFVars (#[hC2] ++ v2.bindersInOrder ++ #[hPre2]) term
      let permIff ← mkAppM ``Iff.intro #[mp, mpr]
      let fullIff ← mkIffTrans h2Decomp permIff
      let goal := mkApp2 (mkConst ``Iff) s2 c2Form
      if ← verifyInKernel goal fullIff then
        return some fullIff
      return none)
    (fun _ => return none)

/-- Construct `sBroad → cBroadInNarrow` when `vBroad` translates into `vNarrow`. -/
private def buildBroadToCanonImp (sBroad hBroadDecomp : Expr) (vNarrow : DecomposedView)
    (argsBroadInNarrow : Array Expr) (preBroadInNarrow cBroadForm : Expr) : MetaM (Option Expr) := do
  tryCatchRuntimeEx
    (do
      let prf ← withLocalDeclD `_hBroad sBroad fun hBroad => do
        withLocalDeclD `_hPre preBroadInNarrow fun hPre => do
          let sBroadCanonPrf ← mkAppM ``Iff.mp #[hBroadDecomp, hBroad]
          let term := mkAppN sBroadCanonPrf (argsBroadInNarrow.push hPre)
          mkLambdaFVars (#[hBroad] ++ vNarrow.bindersInOrder ++ #[hPre]) term
      let goal ← mkArrow sBroad cBroadForm
      if ← verifyInKernel goal prf then
        return some prf
      return none)
    (fun _ => return none)

/-- Build an `AlignedCandidate` for object-binder permutation `map2to1Idx` with verified alignment Iffs when possible. -/
def tryAlignViews (s1 s2 _s1Canon s2Canon h1Decomp h2Decomp : Expr)
    (v1 v2 : DecomposedView) (map2to1Idx : Array Nat) :
    MetaM (Option AlignedCandidate) := do
  let k := v1.objVars.size
  if k != v2.objVars.size then return none
  let map1to2Idx := invertPermutation map2to1Idx
  let dir2in1 ← translateIntoContextWithArgs v2 v1 map2to1Idx
  let dir1in2 ← translateIntoContextWithArgs v1 v2 map1to2Idx

  let isId := map2to1Idx == Array.range k
  let names1 ← v1.objVars.mapM fun x => do pure (← x.fvarId!.getDecl).userName.toString
  let names2 ← v2.objVars.mapM fun x => do pure (← x.fvarId!.getDecl).userName.toString
  let mappedNames1 := map2to1Idx.map fun idx => names1[idx]!
  let nameMatched := mappedNames1 == names2
  let baseDesc :=
    if k == 0 then "closed propositions (0 binders)"
    else if isId then
      s!"aligned ({String.intercalate ", " names1.toList}) ↔ ({String.intercalate ", " names2.toList})"
    else
      s!"permuted ({String.intercalate ", " mappedNames1.toList}) ↔ ({String.intercalate ", " names2.toList})"

  let mkVarPairs : MetaM (Array (String × String × String)) := do
    let mut pairs : Array (String × String × String) := #[]
    for j in [0:k] do
      let v1Idx := map2to1Idx[j]!
      let tyStr := toString (← ppExpr (← inferType v1.objVars[v1Idx]!))
      pairs := pairs.push (names1[v1Idx]!, names2[j]!, tyStr)
    return pairs

  match dir2in1, dir1in2 with
  | some (args2in1, pre2In1, conc2In1), some (args1in2, _, _) =>
    let varPairs ← mkVarPairs
    let c1Form ← mkForallFVars v1.bindersInOrder (← mkArrow v1.preExpr v1.concExpr)
    let c2Form ← mkForallFVars v1.bindersInOrder (← mkArrow pre2In1 conc2In1)
    let s1Ok ← if ← verifyInKernel (mkApp2 (mkConst ``Iff) s1 c1Form) h1Decomp then pure (some h1Decomp) else pure none
    let s2Ok ← buildPermutedIffProof s2 s2Canon h2Decomp v1 v2 args2in1 args1in2 pre2In1 conc2In1 c2Form
    return some {
      permDesc := baseDesc
      isIdentityOrder := isId
      isNameMatched := nameMatched
      varPairs := varPairs
      tcRel := .equivalent
      sharedBinders := v1.bindersInOrder
      pre1 := v1.preExpr
      conc1 := v1.concExpr
      pre2 := pre2In1
      conc2 := conc2In1
      numHyps1 := v1.flatHyps.size
      numHyps2 := v2.flatHyps.size
      map2to1Idx := map2to1Idx
      c1Form := c1Form
      c2Form := c2Form
      s1IffC1? := s1Ok
      s2IffC2? := s2Ok
      s1Eff := s1
      s2Eff := s2
    }
  | none, some (args1in2, pre1In2, conc1In2) =>
    let varPairs ← mkVarPairs
    let c1Form ← mkForallFVars v2.bindersInOrder (← mkArrow pre1In2 conc1In2)
    let c2Form ← mkForallFVars v2.bindersInOrder (← mkArrow v2.preExpr v2.concExpr)
    let s2Ok ← if ← verifyInKernel (mkApp2 (mkConst ``Iff) s2 c2Form) h2Decomp then pure (some h2Decomp) else pure none
    let s1ToC1 ← buildBroadToCanonImp s1 h1Decomp v2 args1in2 pre1In2 c1Form
    let narrowDom? ← buildNarrowDomainExistsInBroad v2 v1 map2to1Idx
    return some {
      permDesc := baseDesc ++ " [typeclass: S₁ broader]"
      isIdentityOrder := isId
      isNameMatched := nameMatched
      varPairs := varPairs
      tcRel := .leftBroader
      sharedBinders := v2.bindersInOrder
      pre1 := pre1In2
      conc1 := conc1In2
      pre2 := v2.preExpr
      conc2 := v2.concExpr
      numHyps1 := v1.flatHyps.size
      numHyps2 := v2.flatHyps.size
      map2to1Idx := map2to1Idx
      c1Form := c1Form
      c2Form := c2Form
      s1IffC1? := none
      s2IffC2? := s2Ok
      s1ToC1? := s1ToC1
      s2ToC2? := none
      broadBinders := v1.bindersInOrder
      broadPre := some v1.preExpr
      narrowDomInBroad? := narrowDom?
      s1Eff := s1
      s2Eff := s2
    }
  | some (args2in1, pre2In1, conc2In1), none =>
    let varPairs ← mkVarPairs
    let c1Form ← mkForallFVars v1.bindersInOrder (← mkArrow v1.preExpr v1.concExpr)
    let c2Form ← mkForallFVars v1.bindersInOrder (← mkArrow pre2In1 conc2In1)
    let s1Ok ← if ← verifyInKernel (mkApp2 (mkConst ``Iff) s1 c1Form) h1Decomp then pure (some h1Decomp) else pure none
    let s2ToC2 ← buildBroadToCanonImp s2 h2Decomp v1 args2in1 pre2In1 c2Form
    let narrowDom? ← buildNarrowDomainExistsInBroad v1 v2 map1to2Idx
    return some {
      permDesc := baseDesc ++ " [typeclass: S₂ broader]"
      isIdentityOrder := isId
      isNameMatched := nameMatched
      varPairs := varPairs
      tcRel := .rightBroader
      sharedBinders := v1.bindersInOrder
      pre1 := v1.preExpr
      conc1 := v1.concExpr
      pre2 := pre2In1
      conc2 := conc2In1
      numHyps1 := v1.flatHyps.size
      numHyps2 := v2.flatHyps.size
      map2to1Idx := map2to1Idx
      c1Form := c1Form
      c2Form := c2Form
      s1IffC1? := s1Ok
      s2IffC2? := none
      s1ToC1? := none
      s2ToC2? := s2ToC2
      broadBinders := v2.bindersInOrder
      broadPre := some v2.preExpr
      narrowDomInBroad? := narrowDom?
      s1Eff := s1
      s2Eff := s2
    }
  | none, none =>
    return none

private partial def enumTypePrunedAlignmentsRec (s1 s2 s1Canon s2Canon h1Decomp h2Decomp : Expr)
    (v1 v2 : DecomposedView) (j : Nat) (used : Array Bool) (curMap : Array Nat) (mappedV1Prefix : Array Expr)
    (maxCands : Nat) (candsRef : IO.Ref (Array AlignedCandidate)) (truncatedRef : IO.Ref Bool) : MetaM Unit := do
  if ← truncatedRef.get then return
  let k := v1.objVars.size
  if j >= k then
    if (← candsRef.get).size >= maxCands then
      truncatedRef.set true
      return
    if let some c ← tryAlignViews s1 s2 s1Canon s2Canon h1Decomp h2Decomp v1 v2 curMap then
      candsRef.modify (·.push c)
    return
  let jDecl ← v2.objVars[j]!.fvarId!.getDecl
  let expectedTy := jDecl.type.replaceFVars (v2.objVars.extract 0 j) mappedV1Prefix
  let canPrecheckExpected := !(v2.bindersInOrder.any fun fv => expectedTy.containsFVar fv.fvarId!)
  -- Try identity position `j` first so identity order is always evaluated first.
  let mut ordered : Array Nat := #[]
  if !used[j]! then
    ordered := ordered.push j
  for i in [0:k] do
    if i != j && !used[i]! then
      ordered := ordered.push i
  for i in ordered do
    if ← truncatedRef.get then return
    let candV1Var := v1.objVars[i]!
    let v1Ty ← inferType candV1Var
    let tyCompatible ←
      if canPrecheckExpected && !(v1.instVars.any fun fv => v1Ty.containsFVar fv.fvarId!) then
        withoutModifyingState (isDefEq v1Ty expectedTy)
      else
        pure true
    if tyCompatible then
      enumTypePrunedAlignmentsRec s1 s2 s1Canon s2Canon h1Decomp h2Decomp v1 v2 (j + 1)
        (used.set! i true) (curMap.push i) (mappedV1Prefix.push candV1Var) maxCands candsRef truncatedRef

private partial def collectObjBinderLevelSubstsRec
    (s1 s2 : Expr) (v1 v2 : DecomposedView) (srcPs : List Name) (srcLMVars : Array Level)
    (srcIsRight : Bool) (allowSpec : Bool) (j : Nat) (used : Array Bool)
    (mappedSrcVars mappedDstVars : Array Expr) (curMapSrcToDst : Array Nat)
    (maxSubsts maxLeaves : Nat)
    (leafVisitsRef : IO.Ref Nat)
    (substTruncRef : IO.Ref Bool)
    (outRef : IO.Ref (Array (Expr × Expr × LevelAlignKind))) : MetaM Unit := do
  if (← outRef.get).size >= maxSubsts || (← leafVisitsRef.get) >= maxLeaves then
    substTruncRef.set true
    return
  let vSrc := if srcIsRight then v2 else v1
  let vDst := if srcIsRight then v1 else v2
  let k := vSrc.objVars.size
  if j >= k then
    leafVisitsRef.modify (· + 1)
    let trySoftEq (eSrc eDst : Expr) : MetaM Unit := do
      let eSrcM := eSrc.replaceFVars mappedSrcVars mappedDstVars
      if !(vSrc.bindersInOrder.any fun fv => eSrcM.containsFVar fv.fvarId!) &&
         !(vDst.instVars.any fun fv => eDst.containsFVar fv.fvarId!) then
        let ok ← tryCatchRuntimeEx (withoutModifyingState (isDefEq eSrcM eDst)) (fun _ => pure false)
        if ok then
          discard (tryCatchRuntimeEx (isDefEq eSrcM eDst) (fun _ => pure false))
    if ← srcLMVars.anyM (fun m => return !(← isLevelMVarAssigned m.mvarId!)) then
      trySoftEq vSrc.preExpr vDst.preExpr
    if ← srcLMVars.anyM (fun m => return !(← isLevelMVarAssigned m.mvarId!)) then
      trySoftEq vSrc.concExpr vDst.concExpr
    for m in srcLMVars do
      if !(← isLevelMVarAssigned m.mvarId!) then
        assignLevelMVar m.mvarId! .zero
    let okBinders ← withoutModifyingState do
      let fwd ← translateIntoContextWithArgs vSrc vDst curMapSrcToDst
      if fwd.isSome then
        pure true
      else
        let inv := invertPermutation curMapSrcToDst
        pure (← translateIntoContextWithArgs vDst vSrc inv).isSome
    if !okBinders then
      return
    let lvlVals ← srcLMVars.mapM fun m => do
      let l ← instantiateLevelMVars m
      pure (if l.hasMVar then Level.zero else l)
    let srcOrig := if srcIsRight then s2 else s1
    let dstOrig := if srcIsRight then s1 else s2
    let srcSubst := srcOrig.instantiateLevelParams srcPs lvlVals.toList
    let psSrc := (collectLevelParams {} srcOrig).params
    let psDst := (collectLevelParams {} dstOrig).params
    let isBij := psSrc.size == psDst.size && isBijectiveLevelRenaming srcOrig srcSubst
    let kind? : Option LevelAlignKind :=
      if isBij then some .exactOrBijective
      else if allowSpec then some (if srcIsRight then .rightSpecialized else .leftSpecialized)
      else none
    let some kind := kind? | return
    let pair : Expr × Expr × LevelAlignKind :=
      if srcIsRight then (s1, srcSubst, kind) else (srcSubst, s2, kind)
    outRef.modify fun arr =>
      if arr.any (· == pair) then arr else arr.push pair
    return
  let jDecl ← vSrc.objVars[j]!.fvarId!.getDecl
  let expectedTy := jDecl.type.replaceFVars mappedSrcVars mappedDstVars
  let canPrecheckExpected := !(vSrc.bindersInOrder.any fun fv => expectedTy.containsFVar fv.fvarId!)
  let mut ordered : Array Nat := #[]
  if !used[j]! then
    ordered := ordered.push j
  for i in [0:k] do
    if i != j && !used[i]! then
      ordered := ordered.push i
  for i in ordered do
    if (← outRef.get).size >= maxSubsts || (← leafVisitsRef.get) >= maxLeaves then
      substTruncRef.set true
      return
    let candDstVar := vDst.objVars[i]!
    let dstTy ← inferType candDstVar
    withoutModifyingState do
      let tyCompatible ←
        if canPrecheckExpected && !(vDst.instVars.any fun fv => dstTy.containsFVar fv.fvarId!) then
          isDefEq dstTy expectedTy
        else
          pure true
      if tyCompatible then
        collectObjBinderLevelSubstsRec s1 s2 v1 v2 srcPs srcLMVars srcIsRight allowSpec (j + 1)
          (used.set! i true) (mappedSrcVars.push vSrc.objVars[j]!) (mappedDstVars.push candDstVar)
          (curMapSrcToDst.push i) maxSubsts maxLeaves leafVisitsRef substTruncRef outRef

/--
Discover candidate `(s1Eff, s2Eff, LevelAlignKind)` pairs induced by object-binder alignment
rather than blind source-order universe parameter naming, along with whether candidate discovery hit its cap.
-/
def discoverBinderLevelSubstsWithStatus (s1 s2 : Expr) (allowLevelSpecialization : Bool := true) :
    MetaM (Array (Expr × Expr × LevelAlignKind) × Bool) := do
  let ps1 := (collectLevelParams {} s1).params
  let ps2 := (collectLevelParams {} s2).params
  if ps1.isEmpty && ps2.isEmpty then
    return (#[(s1, s2, .exactOrBijective)], false)
  let outRef ← IO.mkRef (#[] : Array (Expr × Expr × LevelAlignKind))
  let substTruncRef ← IO.mkRef false
  let runDir (srcIsRight : Bool) : MetaM Unit := do
    let srcOrig := if srcIsRight then s2 else s1
    let dstOrig := if srcIsRight then s1 else s2
    let srcPs := (collectLevelParams {} srcOrig).params.toList
    if srcPs.isEmpty then
      return
    withoutModifyingState do
      let lmvars ← srcPs.toArray.mapM fun _ => mkFreshLevelMVar
      let srcMeta := srcOrig.instantiateLevelParams srcPs lmvars.toList
      let (s1M, s2M) := if srcIsRight then (s1, srcMeta) else (srcMeta, s2)
      forallTelescope s1M fun fvars1 body1 => do
        let v1 ← buildDecomposedView fvars1 body1
        forallTelescope s2M fun fvars2 body2 => do
          let v2 ← buildDecomposedView fvars2 body2
          if v1.objVars.size == v2.objVars.size && !v1.hasDepProofFVar && !v2.hasDepProofFVar then
            let leafVisitsRef ← IO.mkRef 0
            if v1.objVars.isEmpty then
              let ok ← tryCatchRuntimeEx (withoutModifyingState (isDefEq s1M s2M)) (fun _ => pure false)
              if ok then
                discard (tryCatchRuntimeEx (isDefEq s1M s2M) (fun _ => pure false))
              for m in lmvars do
                if !(← isLevelMVarAssigned m.mvarId!) then
                  assignLevelMVar m.mvarId! .zero
              let lvlVals ← lmvars.mapM fun m => do
                let l ← instantiateLevelMVars m
                pure (if l.hasMVar then Level.zero else l)
              let srcSubst := srcOrig.instantiateLevelParams srcPs lvlVals.toList
              let dstPs := (collectLevelParams {} dstOrig).params
              let isBij := srcPs.length == dstPs.size && isBijectiveLevelRenaming srcOrig srcSubst
              let kind? : Option LevelAlignKind :=
                if isBij then some .exactOrBijective
                else if allowLevelSpecialization then some (if srcIsRight then .rightSpecialized else .leftSpecialized)
                else none
              if let some kind := kind? then
                let pair := if srcIsRight then (s1, srcSubst, kind) else (srcSubst, s2, kind)
                outRef.modify fun arr => if arr.any (· == pair) then arr else arr.push pair
            else
              collectObjBinderLevelSubstsRec s1 s2 v1 v2 srcPs lmvars srcIsRight allowLevelSpecialization 0
                (Array.replicate v1.objVars.size false) #[] #[] #[] 8 24 leafVisitsRef substTruncRef outRef
  if !ps2.isEmpty then
    runDir true
  let hasBij0 := (← outRef.get).any fun (_, _, k) => k == .exactOrBijective
  if !hasBij0 && ps1.size == ps2.size then
    let pairs := (ps2.toList.zip ps1.toList).filter fun (p2, p1) => p2 != p1
    let s2Pos :=
      if pairs.isEmpty then s2
      else s2.instantiateLevelParams (pairs.map (·.1)) (pairs.map fun (_, p1) => Level.param p1)
    if isBijectiveLevelRenaming s2 s2Pos then
      outRef.modify fun arr =>
        if arr.any (· == (s1, s2Pos, .exactOrBijective)) then arr
        else arr.push (s1, s2Pos, .exactOrBijective)
  let hasBij := (← outRef.get).any fun (_, _, k) => k == .exactOrBijective
  if allowLevelSpecialization && !ps1.isEmpty && (!hasBij || ps1.size > ps2.size) then
    runDir false
  if allowLevelSpecialization && (← outRef.get).isEmpty then
    let addZeroFallback (pair : Expr × Expr × LevelAlignKind) : MetaM Unit := do
      let (sa, sb, _) := pair
      let ok ← withoutModifyingState do
        forallTelescope sa fun f1 b1 => do
          let v1 ← buildDecomposedView f1 b1
          forallTelescope sb fun f2 b2 => do
            let v2 ← buildDecomposedView f2 b2
            pure (v1.objVars.size == v2.objVars.size && !v1.hasDepProofFVar && !v2.hasDepProofFVar)
      if ok then
        outRef.modify fun arr => if arr.any (· == pair) then arr else arr.push pair
    if !ps1.isEmpty && ps2.isEmpty then
      let s1Zero := groundLevelParamsToZero s1
      if s1Zero != s1 then
        addZeroFallback (s1Zero, s2, .leftSpecialized)
    if !ps2.isEmpty && ps1.isEmpty then
      let s2Zero := groundLevelParamsToZero s2
      if s2Zero != s2 then
        addZeroFallback (s1, s2Zero, .rightSpecialized)
  let raw := ← outRef.get
  let bijs := raw.filter fun (_, _, k) => k == .exactOrBijective
  let specs := raw.filter fun (_, _, k) => k != .exactOrBijective
  return (bijs ++ specs, ← substTruncRef.get)

/-- Compatibility wrapper returning only candidate `(s1Eff, s2Eff, LevelAlignKind)` triples. -/
def discoverBinderLevelSubsts (s1 s2 : Expr) (allowLevelSpecialization : Bool := true) :
    MetaM (Array (Expr × Expr × LevelAlignKind)) := do
  return (← discoverBinderLevelSubstsWithStatus s1 s2 allowLevelSpecialization).1

structure AlignmentEnumeration (α : Type) where
  outcomes : Array α
  foundCandidate : Bool
  exhausted : Bool

/--
Enumerate type-pruned aligned candidates inside fresh, isolated telescopes for each binder-induced
universe substitution `(s1Eff, s2Eff, LevelAlignKind)`. `onSubst` returns `(items, shouldStop)`.
-/
def enumerateLevelAlignedCandidates (s1 s2 : Expr) (allowLevelSpecialization : Bool)
    (onSubst : Array AlignedCandidate → Bool → TermElabM (Array α × Bool)) :
    TermElabM (AlignmentEnumeration α) := do
  let (substs, substTruncated) ← discoverBinderLevelSubstsWithStatus s1 s2 allowLevelSpecialization
  let mut allOut : Array α := #[]
  let mut anyNonEmpty := false
  let mut anyTruncated := substTruncated
  let mut idx := 0
  for (s1E, s2E, lvlKind) in substs do
    idx := idx + 1
    let (s1Canon, h1Decomp) ← proveContractDecomp s1E
    let (s2Canon, h2Decomp) ← proveContractDecomp s2E
    let (subOut, nonEmptyThis, truncThis, shouldStop) ←
      forallTelescope s1E fun fvars1 body1 => do
        let v1 ← buildDecomposedView fvars1 body1
        forallTelescope s2E fun fvars2 body2 => do
          let v2 ← buildDecomposedView fvars2 body2
          let k := v1.objVars.size
          let mut cands : Array AlignedCandidate := #[]
          let mut wasTrunc := false
          if k != v2.objVars.size || v1.hasDepProofFVar || v2.hasDepProofFVar then
            pure ()
          else if k == 0 then
            if let some c ← tryAlignViews s1E s2E s1Canon s2Canon h1Decomp h2Decomp v1 v2 #[] then
              cands := cands.push { c with levelAlignKind := lvlKind }
          else
            let candsRef ← IO.mkRef (#[] : Array AlignedCandidate)
            let truncatedRef ← IO.mkRef false
            enumTypePrunedAlignmentsRec s1E s2E s1Canon s2Canon h1Decomp h2Decomp v1 v2 0
              (Array.replicate k false) #[] #[] 24 candsRef truncatedRef
            cands := (← candsRef.get).map fun c => { c with levelAlignKind := lvlKind }
            wasTrunc := ← truncatedRef.get
          let isComp := !wasTrunc && !cands.isEmpty
          let (res, stop) ← onSubst cands isComp
          return (res, !cands.isEmpty, wasTrunc, stop)
    allOut := allOut ++ subOut
    if nonEmptyThis then
      anyNonEmpty := true
    if truncThis then
      anyTruncated := true
    if shouldStop then
      if idx < substs.size then
        anyTruncated := true
      return ⟨allOut, anyNonEmpty, !anyTruncated⟩
  return ⟨allOut, anyNonEmpty, !anyTruncated⟩

/-- Compatibility projection: an empty result has never counted as complete alignment coverage. -/
def forEachLevelAlignedCandidates (s1 s2 : Expr) (allowLevelSpecialization : Bool)
    (onSubst : Array AlignedCandidate → Bool → TermElabM (Array α × Bool)) :
    TermElabM (Array α × Bool) := do
  let e ← enumerateLevelAlignedCandidates s1 s2 allowLevelSpecialization onSubst
  return (e.outcomes, e.foundCandidate && e.exhausted)

/--
Produce dependent-type-pruned valid binder alignments inside `S₁` and `S₂` telescopes (up to 24 alignments),
passing `allAlignmentsComplete : Bool` to distinguish complete alignment search from capped search.
-/
def withAlignedCandidates (s1 s2 : Expr)
    (act : DecomposedView → DecomposedView → Array AlignedCandidate → Bool → TermElabM α) :
    TermElabM α := do
  let (s1Canon, h1Decomp) ← proveContractDecomp s1
  let (s2Canon, h2Decomp) ← proveContractDecomp s2
  forallTelescope s1 fun fvars1 body1 => do
    let v1 ← buildDecomposedView fvars1 body1
    forallTelescope s2 fun fvars2 body2 => do
      let v2 ← buildDecomposedView fvars2 body2
      let k := v1.objVars.size
      if k != v2.objVars.size || v1.hasDepProofFVar || v2.hasDepProofFVar then
        act v1 v2 #[] false
      else if k == 0 then
        let mut cands : Array AlignedCandidate := #[]
        if let some c ← tryAlignViews s1 s2 s1Canon s2Canon h1Decomp h2Decomp v1 v2 #[] then
          cands := cands.push c
        act v1 v2 cands (!cands.isEmpty)
      else
        let candsRef ← IO.mkRef (#[] : Array AlignedCandidate)
        let truncatedRef ← IO.mkRef false
        enumTypePrunedAlignmentsRec s1 s2 s1Canon s2Canon h1Decomp h2Decomp v1 v2 0
          (Array.replicate k false) #[] #[] 24 candsRef truncatedRef
        let cands ← candsRef.get
        let allComplete := !(← truncatedRef.get) && !cands.isEmpty
        act v1 v2 cands allComplete

/-- Format while telescope locals are still in scope. Keep original proof binders
(including a named conjunction) so dependencies point to identifiable premises. -/
def observeStatementStructure (s : Expr) : MetaM ObservedStatement := do
  forallTelescope s fun fvars body => do
    let view ← buildDecomposedView fvars body
    let nameOf := fun (fv : Expr) => do return toString (← ppExpr fv)
    let dependencies := fun (e : Expr) => (view.hypVars.filter fun h => e.containsFVar h.fvarId!).mapM nameOf
    let binder := fun (fv : Expr) => do
      let t ← inferType fv
      pure ({ name := ← nameOf fv, type := toString (← ppExpr t), proofDependencies := ← dependencies t } : ObservedBinder)
    return {
      variables := ← view.objVars.mapM binder
      instances := ← view.instVars.mapM binder
      premises := ← view.hypVars.mapM binder
      conclusion := toString (← ppExpr body)
      conclusionProofDependencies := ← dependencies body
    }

def classifyAlignmentObservation (l r : ObservedStatement) (exhausted : Option Bool) :
    AlignmentObservationReason :=
  match exhausted with
  | none => .alignmentNotAttempted
  | some false => .searchBudgetExhausted
  | some true =>
    let dependent := fun (s : ObservedStatement) =>
      !s.conclusionProofDependencies.isEmpty ||
      (s.variables ++ s.instances ++ s.premises).any fun v => !v.proofDependencies.isEmpty
    if l.variables.size != r.variables.size then .objectCountMismatch
    else if dependent l || dependent r then .premiseProofDependency
    else .noTypeCompatibleMapping

private def binderInfoToKindStr : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strict_implicit"
  | .instImplicit => "inst_implicit"

private def cleanBinderName (n : Name) : String :=
  let base := if n.hasMacroScopes then n.eraseMacroScopes else n
  base.toString

/-- Pretty-print an expression with full parentheses, full names, and explicit binder types under empty `openDecls`. -/
def ppFullElaboratedExpr (e : Expr) (cleanEnv? : Option Environment := none) : MetaM String :=
  withoutModifyingState do
    let lctx ← getLCtx
    let canUseClean :=
      match cleanEnv? with
      | some cEnv =>
        e.getUsedConstants.all (cEnv.contains ·) &&
        lctx.foldl (fun ok d => ok && d.type.getUsedConstants.all (cEnv.contains ·)) true
      | none => false
    if let some cEnv := cleanEnv? then
      if canUseClean then
        setEnv cEnv
    withTheReader Core.Context (fun ctx => { ctx with currNamespace := .anonymous, openDecls := [] }) do
      let setOpts (o : Options) : Options :=
        let o := o.setBool `pp.parens true
        let o := o.setBool `pp.fullNames true
        let o := o.setBool `pp.fieldNotation false
        let o := o.setBool `pp.funBinderTypes true
        let o := o.setBool `pp.piBinderTypes true
        o.setBool `pp.coercions true
      withOptions setOpts do
        return toString (← ppExpr e)

private partial def scanInnerUnusedVars (e : Expr) (cleanEnv? : Option Environment)
    (outRef : IO.Ref (Array UnusedVarInfo)) : MetaM Unit := do
  let existsUniqueName := Name.mkStr1 "ExistsUnique"
  if e.isAppOfArity ``Exists 2 || e.isAppOfArity existsUniqueName 2 then
    let fn := e.getArg! 1
    match fn with
    | .lam nm ty body bi =>
      scanInnerUnusedVars ty cleanEnv? outRef
      let tyIsProp ← tryCatchRuntimeEx (Meta.isProp ty) (fun _ => pure false)
      if !tyIsProp && bi != .instImplicit && nm != .anonymous && !nm.hasMacroScopes && !body.hasLooseBVar 0 then
        let tyStr ← ppFullElaboratedExpr ty cleanEnv?
        let scope := if e.isAppOfArity ``Exists 2 then "exists" else "exists_unique"
        outRef.modify (·.push {
          name := cleanBinderName nm
          type := tyStr
          scope := scope
          kind := binderInfoToKindStr bi
        })
      withLocalDecl nm bi ty fun fv =>
        scanInnerUnusedVars (body.instantiate1 fv) cleanEnv? outRef
    | _ =>
      scanInnerUnusedVars (e.getArg! 0) cleanEnv? outRef
      scanInnerUnusedVars fn cleanEnv? outRef
    return
  match e with
  | .forallE nm ty body bi =>
    scanInnerUnusedVars ty cleanEnv? outRef
    let tyIsProp ← tryCatchRuntimeEx (Meta.isProp ty) (fun _ => pure false)
    if !tyIsProp && bi != .instImplicit && nm != .anonymous && !nm.hasMacroScopes && !body.hasLooseBVar 0 then
      let tyStr ← ppFullElaboratedExpr ty cleanEnv?
      outRef.modify (·.push {
        name := cleanBinderName nm
        type := tyStr
        scope := "forall"
        kind := binderInfoToKindStr bi
      })
    withLocalDecl nm bi ty fun fv =>
      scanInnerUnusedVars (body.instantiate1 fv) cleanEnv? outRef
  | .lam nm ty body bi =>
    scanInnerUnusedVars ty cleanEnv? outRef
    let tyIsProp ← tryCatchRuntimeEx (Meta.isProp ty) (fun _ => pure false)
    if !tyIsProp && bi != .instImplicit && nm != .anonymous && !nm.hasMacroScopes && !body.hasLooseBVar 0 then
      let tyStr ← ppFullElaboratedExpr ty cleanEnv?
      outRef.modify (·.push {
        name := cleanBinderName nm
        type := tyStr
        scope := "fun"
        kind := binderInfoToKindStr bi
      })
    withLocalDecl nm bi ty fun fv =>
      scanInnerUnusedVars (body.instantiate1 fv) cleanEnv? outRef
  | .letE nm ty val body _ =>
    scanInnerUnusedVars ty cleanEnv? outRef
    scanInnerUnusedVars val cleanEnv? outRef
    withLetDecl nm ty val fun fv =>
      scanInnerUnusedVars (body.instantiate1 fv) cleanEnv? outRef
  | .app _ _ =>
    e.withApp fun fn args => do
      scanInnerUnusedVars fn cleanEnv? outRef
      let finfo? : Option FunInfo ← tryCatchRuntimeEx (some <$> getFunInfoNArgs fn args.size) (fun _ => pure none)
      for idx in [0:args.size] do
        let isExp :=
          match finfo? with
          | some fi => if idx < fi.paramInfo.size then fi.paramInfo[idx]!.isExplicit else true
          | none => true
        if isExp then
          scanInnerUnusedVars args[idx]! cleanEnv? outRef
  | .mdata _ b | .proj _ _ b =>
    scanInnerUnusedVars b cleanEnv? outRef
  | _ => pure ()

private def generalizeLevelMVarsInExpr (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let collectedM := collectLevelMVars {} e
  if collectedM.result.isEmpty then
    return e
  let existing := (collectLevelParams {} e).params
  let mut used : Array Name := existing
  let mut nextIdx : Nat := 1
  for lmvar in collectedM.result do
    if !(← isLevelMVarAssigned lmvar) then
      let mut cand := Name.mkSimple s!"u_{nextIdx}"
      nextIdx := nextIdx + 1
      while used.contains cand do
        cand := Name.mkSimple s!"u_{nextIdx}"
        nextIdx := nextIdx + 1
      used := used.push cand
      assignLevelMVar lmvar (.param cand)
  instantiateMVars e

/--
Re-parse and re-elaborate `fullStmt` in the same environment (`autoImplicit := false`) with universe parameter
names bound to `sOrig`'s universe parameters, and check kernel-level `isDefEq` against `sOrig`.
Returns `none` only if `sOrig` is not a valid closed target or the check could not be executed.
-/
def verifyFullStmtRoundtrip (sOrig : Expr) (fullStmt : String) : TermElabM (Option Bool) := do
  try
    let env ← getEnv
    let sOrig ← instantiateMVars sOrig
    if sOrig.hasExprMVar || sOrig.hasSorry then
      return none
    let lvlParams := (collectLevelParams {} sOrig).params.toList
    let stx ←
      match Parser.runParserCategory env `term fullStmt with
      | .ok s => pure s
      | .error _ => return some false
    let prevMsgs ← Core.getMessageLog
    Core.resetMessageLog
    let ok ←
      try
        withoutModifyingState do
          withTheReader Core.Context (fun ctx => { ctx with currNamespace := .anonymous, openDecls := [] }) do
            withOptions (fun o => (o.setBool `autoImplicit false).setBool `relaxedAutoImplicit false) do
              Term.withLevelNames lvlParams do
                Term.withoutErrToSorry do
                  let e0 ← elabType stx
                  synthesizeSyntheticMVarsNoPostponing
                  let e1 ← instantiateMVars e0
                  let hasErr := (← Core.getMessageLog).toList.any (·.severity == .error)
                  if hasErr || e1.hasSorry || e1.hasExprMVar then
                    return false
                  let e2 ← generalizeLevelMVarsInExpr e1
                  let ty ← inferType e2
                  if !(← isProp e2 <||> withoutModifyingState (isDefEq ty (mkSort .zero))) then
                    return false
                  withoutModifyingState (isDefEq e2 sOrig)
      catch _ =>
        pure false
    Core.setMessageLog prevMsgs
    return some ok
  catch _ =>
    return none

/-- Collect `(name, scope)` for every binder visibly rendered in parsed `fullStmt` syntax. -/
private partial def collectVisibleBindersFromSyntax (stx : Syntax) : Array (String × String) :=
  go stx #[]
where
  pushIdent (idStx : Syntax) (scope : String) (acc : Array (String × String)) : Array (String × String) :=
    if idStx.isIdent then
      acc.push (idStx.getId.toString, scope)
    else if idStx.getKind == ``Lean.binderIdent && idStx.getNumArgs >= 1 && idStx[0].isIdent then
      acc.push (idStx[0].getId.toString, scope)
    else
      acc

  collectBracketedBinderIds (b : Syntax) (scope : String) (acc : Array (String × String)) : Array (String × String) := Id.run do
    let k := b.getKind
    let mut out := acc
    if k == `ident || k == ``Lean.binderIdent then
      return pushIdent b scope out
    if k == ``Lean.Parser.Term.explicitBinder || k == ``Lean.Parser.Term.implicitBinder ||
       k == ``Lean.Parser.Term.strictImplicitBinder || k == ``Lean.bracketedExplicitBinders then
      if b.getNumArgs >= 2 then
        for idNode in b[1].getArgs do
          out := pushIdent idNode scope out
        for idx in [2:b.getNumArgs] do
          out := go b[idx] out
      return out
    if k == ``Lean.unbracketedExplicitBinders then
      if b.getNumArgs >= 1 then
        for idNode in b[0].getArgs do
          out := pushIdent idNode scope out
        for idx in [1:b.getNumArgs] do
          out := go b[idx] out
      return out
    if k == ``Lean.Parser.Term.instBinder then
      if b.getNumArgs >= 2 && b[1].getNumArgs >= 1 then
        out := pushIdent b[1][0] scope out
      for idx in [2:b.getNumArgs] do
        out := go b[idx] out
      return out
    if k == ``Lean.Parser.Term.typeAscription then
      if b.getNumArgs >= 2 then
        out := pushIdent b[1] scope out
        for idx in [2:b.getNumArgs] do
          out := go b[idx] out
      return out
    if k == ``Lean.Parser.Term.paren && b.getNumArgs >= 2 then
      return collectBracketedBinderIds b[1] scope out
    for a in b.getArgs do
      out := collectBracketedBinderIds a scope out
    return out

  go (s : Syntax) (acc : Array (String × String)) : Array (String × String) := Id.run do
    let k := s.getKind
    let kStr := k.toString
    let mut out := acc
    if k == ``Lean.Parser.Term.forall then
      if s.getNumArgs >= 2 then
        for b in s[1].getArgs do
          out := collectBracketedBinderIds b "forall" out
        for idx in [2:s.getNumArgs] do
          out := go s[idx] out
      return out
    if kStr.contains '∀' then
      if s.getNumArgs >= 2 then
        out := pushIdent s[1] "forall" out
        for idx in [2:s.getNumArgs] do
          out := go s[idx] out
      return out
    if kStr.contains '∃' then
      let exScope := if (kStr.splitOn "∃!").length > 1 then "exists_unique" else "exists"
      if s.getNumArgs >= 2 then
        out := collectBracketedBinderIds s[1] exScope out
        for idx in [2:s.getNumArgs] do
          out := go s[idx] out
      return out
    if k == ``Lean.Parser.Term.basicFun then
      if s.getNumArgs >= 1 then
        for b in s[0].getArgs do
          out := collectBracketedBinderIds b "fun" out
        for idx in [1:s.getNumArgs] do
          out := go s[idx] out
      return out
    for a in s.getArgs do
      out := go a out
    return out

private def fallbackHasVisibleBinder (fullStmt name scope : String) : Bool :=
  let has (sub : String) : Bool := (fullStmt.splitOn sub).length > 1
  match scope with
  | "top_level" | "forall" =>
    has s!"({name} " || has s!"({name}:" || has s!"\{{name} " || has s!"\{{name}:" ||
    has s!" {name} :" || has s!"∀ {name} "
  | "exists" =>
    has s!"∃ ({name} " || has s!"∃ {name} "
  | "exists_unique" =>
    has s!"∃! ({name} " || has s!"∃! {name} "
  | "fun" =>
    has s!"fun ({name} " || has s!"fun {name} "
  | _ => false

/--
Collect purely observational single-statement Lean elaboration facts without modifying `MetaM`/`CoreM` state.
When `autoBoundNames? = none` or provenance cannot be matched 1-to-1 to outer `.implicit` non-`Prop` binders,
`autoBoundVars` and `isAutoBound` conservatively stay `none` (`null` in JSON) instead of guessing.
Reported `unusedVars` and `autoBoundVars` are filtered to binders visibly present in `fullStmt`.
-/
def inspectElaboratedStmt (sRaw : Expr) (cleanEnv? : Option Environment := none)
    (autoBoundNames? : Option (Array Name) := none) : TermElabM (Option StmtElaborationInfo) := do
  tryCatchRuntimeEx (withoutModifyingState do
    let sRaw ← instantiateMVars sRaw
    let fullStmt ← ppFullElaboratedExpr sRaw cleanEnv?
    let roundtrip? ← verifyFullStmtRoundtrip sRaw fullStmt
    let env ← getEnv
    let visBinders? : Option (Array (String × String)) :=
      match Parser.runParserCategory env `term fullStmt with
      | .ok stx => some (collectVisibleBindersFromSyntax stx)
      | .error _ => none
    let isVisibleBinder (name scope : String) : Bool :=
      let normScope := if scope == "top_level" then "forall" else scope
      match visBinders? with
      | some vis => vis.contains (name, normScope)
      | none => fallbackHasVisibleBinder fullStmt name scope
    forallTelescope sRaw fun fvars conc => do
      let concStr ← ppFullElaboratedExpr conc cleanEnv?
      let decls ← fvars.mapM (·.fvarId!.getDecl)
      let isProps ← decls.mapM fun d => tryCatchRuntimeEx (Meta.isProp d.type) (fun _ => pure false)
      let (reliableAuto, autoIdxSet) : Bool × Array Bool := Id.run do
        match autoBoundNames? with
        | none => (false, Array.replicate fvars.size false)
        | some abNames =>
          let mut marks := Array.replicate fvars.size false
          let mut ok := true
          for nm in abNames do
            let mut hits : Array Nat := #[]
            for i in [0:fvars.size] do
              let d := decls[i]!
              if !isProps[i]! && d.binderInfo == .implicit && d.userName == nm then
                hits := hits.push i
            if hits.size == 1 && !marks[hits[0]!]! then
              marks := marks.set! hits[0]! true
            else
              ok := false
              break
          if ok then (true, marks) else (false, Array.replicate fvars.size false)
      let mut bindersOut : Array ElaboratedBinderInfo := #[]
      let mut autoNamesOut : Array String := #[]
      let unusedRef ← IO.mkRef (#[] : Array UnusedVarInfo)
      let mut hypsOut : Array String := #[]
      for i in [0:fvars.size] do
        let fv := fvars[i]!
        let d := decls[i]!
        let isP := isProps[i]!
        let mut usedLater := conc.containsFVar fv.fvarId!
        if !usedLater then
          for j in [i + 1 : fvars.size] do
            if decls[j]!.type.containsFVar fv.fvarId! then
              usedLater := true
              break
        let tyStr ← ppFullElaboratedExpr d.type cleanEnv?
        if isP then
          hypsOut := hypsOut.push tyStr
          scanInnerUnusedVars d.type cleanEnv? unusedRef
        let keepBinder := !isP || (!d.userName.hasMacroScopes && d.userName != .anonymous) || usedLater
        if keepBinder then
          let bName := cleanBinderName d.userName
          let rawIsAb := if reliableAuto then some autoIdxSet[i]! else none
          let isAbOpt :=
            match rawIsAb with
            | some true =>
              if isVisibleBinder bName "top_level" then some true else some false
            | other => other
          if isAbOpt == some true then
            autoNamesOut := autoNamesOut.push bName
          bindersOut := bindersOut.push {
            name := bName
            type := tyStr
            kind := binderInfoToKindStr d.binderInfo
            isProp := isP
            isAutoBound := isAbOpt
          }
        if !isP && d.binderInfo != .instImplicit && !d.userName.hasMacroScopes && d.userName != .anonymous && !usedLater then
          unusedRef.modify (·.push {
            name := cleanBinderName d.userName
            type := tyStr
            scope := "top_level"
            kind := binderInfoToKindStr d.binderInfo
          })
      scanInnerUnusedVars conc cleanEnv? unusedRef
      let unusedFiltered := (← unusedRef.get).filter fun u => isVisibleBinder u.name u.scope
      return some {
        binders := bindersOut
        autoBoundVars := if reliableAuto then some autoNamesOut else none
        unusedVars := unusedFiltered
        hypotheses := hypsOut
        conclusion := concStr
        fullStmt := fullStmt
        fullStmtRoundtrip := roundtrip?
      })
    (fun _ => pure none)

end LeanStatDiff