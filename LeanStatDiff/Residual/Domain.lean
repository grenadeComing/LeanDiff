import LeanStatDiff.Residual.Rules

namespace LeanStatDiff.Domain
open Lean Meta Elab Term

theorem oneGuard {P Q K : Prop} (h : P ↔ Q) : ((P ∧ Q) → K) ↔ (P → K) :=
  ⟨fun f p => f ⟨p,h.mp p⟩, fun f g => f g.1⟩

theorem eitherGuard {P Q K : Prop} (h : P ↔ Q) : ((P ∧ Q) → K) ↔ (Q → K) :=
  ⟨fun f q => f ⟨h.mpr q,q⟩, fun f g => f g.2⟩

theorem pointLogical {P Q U V : Prop} (h : P ↔ Q) (k : P ∧ Q → (U ↔ V)) :
    (P → U) ↔ (Q → V) :=
  ⟨fun f q => (k ⟨h.mpr q,q⟩).mp (f (h.mpr q)),
   fun f p => (k ⟨p,h.mp p⟩).mpr (f (h.mp p))⟩

theorem orMap {P Q U V : Prop} (f : P → U) (g : Q → V) : P ∨ Q → U ∨ V :=
  fun x => x.elim (Or.inl ∘ f) (Or.inr ∘ g)

theorem contra {P Q : Prop} (f : P → Q) (n : ¬Q) : ¬P := fun p => n (f p)

structure Branch where
  a : Expr
  b : Expr
  one : Expr
  internal : Expr
  logical : Expr
  h : Expr
  k : Expr
  guard : Expr
  side : String
  ab : Expr
  bi : Expr
  bo : Expr
  bl : Expr
  le : Expr
  deriving Inhabited

private def logicalLift (c : AlignedCandidate) (h1 h2 logical : Expr) : MetaM Expr := do
  let xs := c.sharedBinders
  let left ← mkIffTrans h1 c.s1IffC1?.get!
  let right ← mkIffTrans h2 c.s2IffC2?.get!
  withLocalDeclD `hl logical fun hl => do
    let f ← withLocalDeclD `u c.c1Form fun u => do
      mkLambdaFVars (#[u] ++ xs) (← mkAppM ``Iff.mp #[mkAppN hl xs,mkAppN u xs])
    let g ← withLocalDeclD `v c.c2Form fun v => do
      mkLambdaFVars (#[v] ++ xs) (← mkAppM ``Iff.mpr #[mkAppN hl xs,mkAppN v xs])
    let both ← mkAppM ``Iff.intro #[f,g]
    mkLambdaFVars #[hl] (← mkIffTrans left (← mkIffTrans both (← mkIffSymm right)))

/-- The premise comparison remains in the branch. The single guard is never
    substituted into the shared-domain implication without this proof. -/
def branch (c : AlignedCandidate) (h1 h2 : Expr) (symmetric : Bool) : MetaM Branch := do
  let xs := c.sharedBinders
  let h ← mkForallFVars xs (mkIffExpr c.pre1 c.pre2)
  let q := mkIffExpr c.conc1 c.conc2
  let joint := mkAndExpr c.pre1 c.pre2
  let right := resAstSize c.pre2 < resAstSize c.pre1
  let selected := if right then c.pre2 else c.pre1
  let a := mkAndExpr h (← mkForallFVars xs q)
  let shared ← mkForallFVars xs (← mkArrow joint q)
  let b := mkAndExpr h shared
  let single ← mkForallFVars xs (← mkArrow selected q)
  let one := mkAndExpr h single
  let logical ← mkForallFVars xs (mkIffExpr (← mkArrow c.pre1 c.conc1) (← mkArrow c.pre2 c.conc2))
  let ab ← withLocalDeclD `ha a fun ha => do
    let k ← withLocalDeclD `g joint fun g => do
      mkLambdaFVars (xs.push g) (mkAppN (← mkAppM ``And.right #[ha]) xs)
    mkLambdaFVars #[ha] (← mkAndIntro (← mkAppM ``And.left #[ha]) k)
  let transfer (rev : Bool) := withLocalDeclD `fromBr (if rev then one else b) fun u => do
    let hh ← mkAppM ``And.left #[u]
    let kk ← mkAppM ``And.right #[u]
    let lem ← mkAppOptM (if right then ``eitherGuard else ``oneGuard)
      #[some c.pre1,some c.pre2,some q,some (mkAppN hh xs)]
    let got ← mkAppM (if rev then ``Iff.mpr else ``Iff.mp) #[lem,mkAppN kk xs]
    mkLambdaFVars #[u] (← mkAndIntro hh (← mkLambdaFVars xs got))
  let bo ← mkAppM ``Iff.intro #[← transfer false,← transfer true]
  let bl ← withLocalDeclD `hb b fun hb => do
    let ph := mkAppN (← mkAppM ``And.left #[hb]) xs
    let pk := mkAppN (← mkAppM ``And.right #[hb]) xs
    mkLambdaFVars (#[hb] ++ xs) (← mkAppM ``pointLogical #[ph,pk])
  let le ← logicalLift c h1 h2 logical
  return {
    a,b,one,logical,h,ab,bo,bl,le, internal := if symmetric then b else one,
    k := if symmetric then shared else single, guard := if symmetric then joint else selected,
    bi := if symmetric then mkApp (mkConst ``Iff.refl) b else bo,
    side := if symmetric then "both" else if right then "right" else "left"}

def union (xs : Array Expr) : Expr := Id.run do
  let mut out := xs.back!
  for i in [1:xs.size] do out := mkOrExpr xs[xs.size-1-i]! out
  return out

private def merge (xs : Array Expr) (lem : Name) : MetaM Expr := do
  let mut out := xs.back!
  for i in [1:xs.size] do out ← mkAppM lem #[xs[xs.size-1-i]!,out]
  return out

def inject? (xs : Array Expr) (proofs : Array (Option Expr)) : MetaM (Option Expr) := do
  let mut goal := xs.back!
  let mut proof := proofs.back!
  for i in [1:xs.size] do
    let j := xs.size-1-i
    if let some h := proofs[j]! then
      proof := some (← mkAppOptM ``Or.inl #[some xs[j]!,some goal,some h])
    else if let some h := proof then
      proof := some (← mkAppOptM ``Or.inr #[some xs[j]!,some goal,some h])
    goal := mkOrExpr xs[j]! goal
  return proof

structure Frame where
  a : Expr
  b : Expr
  one : Expr
  internal : Expr
  logical : Expr
  ab : Expr
  bi : Expr
  bl : Expr
  le : Expr
  links : Array KernelCert
  sides : Array String
  deriving Inhabited

def certify (kind : String) (p proof : Expr) : MetaM KernelCert := do
  let some cert ← mkKernelCert kind p proof | throwError "domain certificate failed {kind}"
  return cert

def assemble (xs : Array Branch) (raw : Expr) : MetaM Frame := do
  let a := union (xs.map (·.a))
  let b := union (xs.map (·.b))
  let one := union (xs.map (·.one))
  let internal := union (xs.map (·.internal))
  let logical := union (xs.map (·.logical))
  let ab ← merge (xs.map (·.ab)) ``orMap
  let bl ← merge (xs.map (·.bl)) ``orMap
  let (_,le) ← mkOrElimArray (xs.map fun x => (x.logical,x.le)) raw
  let bo ← merge (xs.map (·.bo)) ``res_or_congr
  let bi ← merge (xs.map (·.bi)) ``res_or_congr
  let links := #[← certify "A_to_B" (← mkArrow a b) ab,
    ← certify "B_iff_one_guard" (mkIffExpr b one) bo,
    ← certify "B_to_L" (← mkArrow b logical) bl,
    ← certify "L_to_E" (← mkArrow logical raw) le]
  return {a,b,one,internal,logical,ab,bi,bl,le,links,sides := xs.map (·.side)}

def report (f : Frame) (mode : DomainMode) (rows : Array ExactBranchData)
    (r e : Nat) (links : Array KernelCert) : DomainReport := Id.run do
  let aNodes := resAstSize f.a
  let bNodes := resAstSize f.b
  let oneGuardNodes := resAstSize f.one
  let components := rows.map fun x =>
    if x.refutePrf?.isSome then #[] else
    #[x.rPreExpr?,x.rConcExpr?].filterMap fun p => p.bind fun y =>
      if y.isConstOf ``True then none else some (resAstSize y)
  let profile := match mode with | .raw => "T_B" | .basic => "R_basic_B" | .full => "R_full_B"
  let layout := if r < oneGuardNodes then "compressed"
    else if mode != .raw && components.any (·.size == 2) then "split_only" else "unreduced"
  let ratio (v : Nat) := r.toFloat / (max 1 v).toFloat
  let state (n : String) :=
    if links.any (·.certKind == ("proved_" ++ n)) then "PROVED"
    else if links.any (·.certKind == ("refuted_" ++ n)) then "REFUTED" else "OPEN"
  return {
    profile,layout,aNodes,bNodes,oneGuardNodes,components, guards := f.sides,
    eNodes := e, logicalNodes := resAstSize f.logical, residualNodes := r,
    rOverB := ratio bNodes, rOverA := ratio aNodes, rOverE := ratio e,
    a := state "A", b := state "B", logical := state "L", closedIff := state "E"}

end LeanStatDiff.Domain
