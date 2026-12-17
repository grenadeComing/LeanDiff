import LeanStatDiff.Contract

namespace LeanStatDiff
open Lean Meta Elab Term

/-- The expected goal is rebuilt from the receiving candidate. The index, label and
    source component are useful for diagnostics only. Specialization is one-way. -/
def directionType (c : AlignedCandidate) (component : EvidenceComponent) (reverse : Bool) :
    MetaM Expr := do
  let (l,r) := if component == .premise then (c.pre1,c.pre2) else (c.conc1,c.conc2)
  let imp ← if reverse then mkArrow r l else mkArrow l r
  let body ← if component == .shared then mkArrow (mkAndArray #[c.pre1,c.pre2]) imp else pure imp
  mkForallFVars c.sharedBinders body

/-- Rebuild the pointwise proposition under the receiving telescope. Check arguments
    even when a binder is unused in the proposition. Pretty-print only after verification. -/
def checkedSeparationPoint (c : AlignedCandidate) (part : EvidenceComponent)
    (rev spec : Bool) (w : WitnessPoint) :
    MetaM (Option (Array BindingAssignment × Array String)) := tryCatchRuntimeEx (do
  if w.args.size != c.sharedBinders.size then return none
  if (w.args.push w.proof).any fun x => x.hasFVar || x.hasMVar || x.hasLooseBVars then return none
  let (a,b) := if part == .premise then (c.pre1,c.pre2) else (c.conc1,c.conc2)
  let (lhs,rhs) := if rev then (b,a) else (a,b)
  let holds := if part == .shared then mkAndArray #[mkAndArray #[c.pre1,c.pre2],lhs] else lhs
  let full ← mkForallFVars c.sharedBinders (mkAndArray #[holds,mkNot rhs])
  let mut goal := if spec then groundLevelParamsToZero full else full
  let mut values := #[]
  for (x,arg) in c.sharedBinders.zip w.args do
    if !goal.isForall then return none
    let ty := goal.bindingDomain!
    unless ← safeDefEq ty (← inferType arg) do return none
    unless ← verifyInKernel (← mkEq arg arg) (← mkEqRefl arg) do return none
    let decl ← x.fvarId!.getDecl
    if decl.binderInfo != .instImplicit then
      values := values.push (⟨decl.userName.toString,toString (← ppExpr ty),toString (← ppExpr arg)⟩ : BindingAssignment)
    goal := goal.bindingBody!.instantiate1 arg
  let some axs ← verifyInKernelWithAxioms goal w.proof | return none
  return some (values,axs)) (fun _ => pure none)

def validateCandidateEvidence (c : AlignedCandidate) (all : Array CandidateEvidence) :
    MetaM CandidateEvidence := do
  let mut kept : Array DirectionProof := #[]
  for e in all do
    for f in e.facts do
      if kept.any (fun k => k.component == f.component && k.reverse == f.reverse && k.negative == f.negative) then
        continue
      if f.proof.hasFVar || f.proof.hasLooseBVars || f.proof.hasMVar || f.goal.hasFVar ||
         f.goal.hasMVar || f.goal.hasLooseBVars then continue
      let imp ← directionType c f.component f.reverse
      let expected := if f.negative then mkNot imp else imp
      let spec := !(← safeDefEq expected f.goal)
      if spec && !f.negative then continue
      let ty := if spec then groundLevelParamsToZero expected else expected
      unless ← safeDefEq ty f.goal do continue
      let some axs ← verifyInKernelWithAxioms ty f.proof | continue
      let mut fact := { f with goal := ty, specialized := spec, axioms := axs, point? := none, pointAxioms := #[], label := "", assignments := #[] }
      if let some w := f.point? then
        if f.negative then
          if let some (values,paxs) ← checkedSeparationPoint c f.component f.reverse spec w then
            let label := String.intercalate ", " (values.map fun v => s!"{v.varName} := {v.value}").toList
            fact := {fact with point? := some w, pointAxioms := paxs, label, assignments := values}
      kept := kept.push fact
  return {facts := kept}

def CandidateEvidence.get? (e : CandidateEvidence) (part : EvidenceComponent)
    (rev neg : Bool) : Option DirectionProof :=
  e.facts.find? fun f => f.component == part && f.reverse == rev && f.negative == neg

def CandidateEvidence.summary (e : CandidateEvidence) : Json :=
  toJson <| e.facts.map fun f => Json.mkObj [
    ("component",toJson f.component),("reverse",toJson f.reverse),("negative",toJson f.negative),
    ("point_verified",toJson f.point?.isSome),("point_axioms",toJson f.pointAxioms),
    ("specialized",toJson f.specialized),("axioms",toJson f.axioms)]

end LeanStatDiff
