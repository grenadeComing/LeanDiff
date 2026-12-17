import LeanStatDiff.Residual.Generate
namespace LeanStatDiff.Plugins
open Lean Meta Elab Term

/-- Arguments are elaborated in telescope order, including all implicit and
    instance arguments. A witness asserts a direction at one original point. -/
structure Proposal where
  premise : Bool
  reverse : Bool
  args : Array Expr
  levelZero : Bool := false
  pointProof? : Option Expr := none
  deriving Inhabited

structure CheckedPoint where
  branch : Expr
  neg : Expr
  assignments : Array BindingAssignment
  deriving Inhabited

def checkPoint (c : AlignedCandidate) (p : Proposal) : TermElabM (Option CheckedPoint) := safeTry do
  let xs := c.sharedBinders
  if xs.size != p.args.size then return none
  let joint := mkAndExpr c.pre1 c.pre2
  let (l,r) := if p.premise then (c.pre1,c.pre2) else (c.conc1,c.conc2)
  let (u,v) := if p.reverse then (r,l) else (l,r)
  let holds := if p.premise then u else mkAndExpr joint u
  let goal ← mkForallFVars xs (mkAndExpr holds (mkNot v))
  let vals := p.args.map fun x => (⟨.anonymous,.default,x⟩ : WitnessBinderVal)
  let some inst ← pointAt? goal vals p.levelZero | return none
  let some prf ← (if let some h := p.pointProof? then pure (some h) else proveClosedPropInKernel inst)
    | return none
  let part := if p.premise then EvidenceComponent.premise else .shared
  let some (assignments,_) ← checkedSeparationPoint c part p.reverse p.levelZero ⟨p.args,prf⟩ | return none
  let h ← mkForallFVars xs (mkIffExpr c.pre1 c.pre2)
  let k ← mkForallFVars xs (← mkArrow joint (mkIffExpr c.conc1 c.conc2))
  let target := mkAndExpr h k
  let branch := if p.levelZero then groundLevelParamsToZero target else target
  let neg ← withLocalDeclD `b branch fun b => do
    let pos ← mkAppM ``And.left #[prf]
    let no ← mkAppM ``And.right #[prf]
    let proof ← mkAppM (if p.premise then ``And.left else ``And.right) #[b]
    let atX := mkAppN proof p.args
    let eqv ← if p.premise then pure atX else do pure (mkApp atX (← mkAppM ``And.left #[pos]))
    let yes ← if p.premise then pure pos else mkAppM ``And.right #[pos]
    let got ← mkAppM (if p.reverse then ``Iff.mpr else ``Iff.mp) #[eqv,yes]
    mkLambdaFVars #[b] (mkApp no got)
  unless ← verifyInKernel (mkNot branch) neg do return none
  return some {branch,neg,assignments}

/-- All alignments must be present, in the selected target's order. -/
def acceptWitness (target : Expr) (cands : Array AlignedCandidate) (proposals : Array Proposal) :
    TermElabM (Option (KernelCert × Array (Array BindingAssignment))) := safeTry do
  if proposals.isEmpty || cands.size != proposals.size then return none
  let spec := proposals.any (·.levelZero)
  let mut items := #[]
  let mut assignments := #[]
  for (c,p) in cands.zip proposals do
    let some hit ← checkPoint c p | return none
    let ground (t : Expr) := if spec && !p.levelZero then groundLevelParamsToZero t else t
    items := items.push (ground hit.branch,ground hit.neg)
    assignments := assignments.push hit.assignments
  let (actual,proof) ← mkOrElimArray items (mkConst ``False)
  let wanted := if spec then groundLevelParamsToZero target else target
  unless ← safeDefEq actual wanted do return none
  let some kc ← mkKernelCert (if spec then "plugin_neg_B_level0" else "plugin_neg_B") (mkNot wanted) proof
    | return none
  return some (kc,assignments)

/-- A reply proves the actual closed residual or its negation. Never accept a
    positive specialization as a proof at all universes. -/
def acceptReply (rr : ResidualReduction) (proof : Expr) (negative : Bool)
    (levelZero : Bool := false) : TermElabM (Option (Array KernelCert)) := safeTry do
  unless rr.targetKind == some .domain && checkResidualExactnessInvariant rr do return none
  if levelZero && !negative then return none
  let some exactCert := rr.exactTargetCert | return none
  let some goal := exactCert.theoremExpr | return none
  let some eqv := exactCert.proofExpr | return none
  unless goal.isAppOfArity ``Iff 2 && (← verifyInKernel goal eqv) do return none
  let ground (t : Expr) := if levelZero then groundLevelParamsToZero t else t
  let r := ground (goal.getArg! 0)
  let b := ground (goal.getArg! 1)
  let some received ← mkKernelCert "plugin_reply" (if negative then mkNot r else r) proof | return none
  if negative then
    let neg ← withLocalDeclD `hb b fun hb => do
      mkLambdaFVars #[hb] (mkApp proof (← mkAppM ``Iff.mpr #[ground eqv,hb]))
    let some out ← mkKernelCert (if levelZero then "plugin_neg_B_level0" else "plugin_neg_B") (mkNot b) neg
      | return none
    return some #[received,out]
  let some pos ← mkKernelCert "plugin_proved_B" b (← mkAppM ``Iff.mp #[eqv,proof]) | return none
  let some suff := rr.sufficiencyCert | return none
  let some lift := suff.proofExpr | return none
  let some claim := suff.theoremExpr | return none
  unless claim.isForall && !claim.bindingBody!.hasLooseBVars && (← verifyInKernel claim lift) do return none
  let some raw ← mkKernelCert "plugin_proved_E" claim.bindingBody! (mkApp lift proof) | return none
  return some #[received,pos,raw]

end LeanStatDiff.Plugins
