import LeanStatDiff.Residual.Rules

namespace LeanStatDiff.Exact
open Lean Meta Elab Term

structure Step where
  goal : Expr
  proof : Expr
  ops : Array RuleId
  deriving Inhabited

private def refl (p : Expr) : Step :=
  ⟨p,mkApp (mkConst ``Iff.refl) p,#[]⟩

private def join (a b : Step) : MetaM Step := do
  if b.ops.isEmpty then return a
  if a.ops.isEmpty then return b
  return ⟨b.goal,← mkIffTrans a.proof b.proof,a.ops ++ b.ops⟩

private def independent (xs : Array Expr) (x : Expr) : MetaM Bool := do
  for z in xs do
    if z != x && (← inferType z).containsFVar x.fvarId! then return false
  return true

private def side? (q y : Expr) : Option (Expr × Bool) := do
  guard (q.isAppOfArity ``Eq 3)
  let a := q.getArg! 1
  let b := q.getArg! 2
  if a == y && !b.containsFVar y.fvarId! then return (b,false)
  if b == y && !a.containsFVar y.fvarId! then return (a,true)
  none

private def eqTest? (p : Expr) : TermElabM (Option Step) := safeTry do
  forallTelescope p fun xs body => do
    unless body.isAppOfArity ``Iff 2 do return none
    for y in xs do
      let some (u,l) := side? (body.getArg! 0) y | continue
      let some (v,r) := side? (body.getArg! 1) y | continue
      unless ← independent xs y do continue
      let rest := xs.filter (· != y)
      let eq ← mkEq u v
      let out ← mkForallFVars rest eq
      let norm (w : Expr) (flip : Bool) : MetaM Expr := do
        if flip then return ← mkAppM ``flipEq #[w,y]
        return (refl (← mkEq y w)).proof
      let reorder ← mkAppM ``iff_congr #[← norm u l,← norm v r]
      let test ← mkAppM ``eqTest #[u,v]
      let fwd ← withLocalDeclD `h p fun h => do
        let all ← mkLambdaFVars #[y] (← mkAppM ``Iff.mp #[reorder,mkAppN h xs])
        mkLambdaFVars (#[h] ++ rest) (← mkAppM ``Iff.mp #[test,all])
      let rev ← withLocalDeclD `h out fun h => do
        let all ← mkAppM ``Iff.mpr #[test,mkAppN h rest]
        mkLambdaFVars (#[h] ++ xs) (← mkAppM ``Iff.mpr #[reorder,mkApp all y])
      let proof ← mkAppM ``Iff.intro #[fwd,rev]
      if ← closesOverPrefix y #[out,proof] then
        return some ⟨out,proof,#[.rEqualityTest]⟩
    return none

/-- A complete definition specifies all arguments universally. No unification
    search, no substitution into the surviving predicate, and no partial domains. -/
private def definedValue? (y atom : Expr) : MetaM (Option Expr) :=
  forallTelescope atom fun args b => do
    let isEq := b.isAppOfArity ``Eq 3
    unless isEq || b.isAppOfArity ``Iff 2 do return none
    let some (l,r) := if isEq then some (b.getArg! 1,b.getArg! 2) else some (b.getArg! 0,b.getArg! 1)
      | return none
    for (a,t) in #[(l,r),(r,l)] do
      if t.containsFVar y.fvarId! then continue
      if a.getAppFn != y || a.getAppArgs != args then continue
      unless ← independent args y do continue
      if !args.isEmpty && (← whnf (← inferType a)).isForall then continue
      let val ← mkLambdaFVars args t
      if !val.containsFVar y.fvarId! && (← safeDefEq (← inferType y) (← inferType val)) then
        return some val
    return none

private def defProof? (y atom : Expr) : TermElabM (Option (Expr × Expr)) := safeTry do
  let some v ← definedValue? y atom | return none
  let q := atom.replaceFVars #[y] #[v]
  let prf? ← forallTelescope q fun args b => do
    let eq := b.isAppOfArity ``Eq 3
    let x := b.getArg! (if eq then 1 else 0)
    let h ← if eq then mkEqRefl x else pure (refl x).proof
    if !(← safeDefEq (← inferType h) b) then return none
    return some (← mkLambdaFVars args h)
  let some h := prf? | return none
  return some (v,h)

/-- Only an independent scalar with a closed existence proof is eligible. -/
private def scalarProof? (y F : Expr) : TermElabM (Option Expr) := safeTry do
  let ty ← inferType y
  unless [``Nat,``Real,``Rat,``Complex].any ty.isConstOf do return none
  if F.hasFVar || F.hasMVar then return none
  let goal ← mkAppM ``Exists #[F]
  let tactic ← if ty.isConstOf ``Nat then
      `(tactic| solve
        | exact ⟨0, by decide⟩
        | exact ⟨1, by decide⟩
        | exact ⟨2, by decide⟩
        | exact ⟨3, by decide⟩
        | exact ⟨3, by constructor <;> first | decide | exact ⟨1, by decide⟩⟩)
    else if ty.isConstOf ``Complex then
      `(tactic| solve
        | (refine ⟨0,?_⟩; norm_num)
        | (refine ⟨0, Metric.mem_ball_self ?_⟩; positivity)
        | (refine ⟨0, Metric.mem_ball_self (div_pos (sub_pos.mpr ?_) ?_)⟩
           · apply (Real.lt_sqrt (by norm_num)).mpr; norm_num
           · norm_num))
    else if ty.isConstOf ``Real then
      `(tactic| solve
        | (refine ⟨0,?_⟩; norm_num)
        | (refine ⟨1,?_⟩; norm_num)
        | (refine ⟨2,?_⟩; norm_num)
        | (refine ⟨3,?_⟩; norm_num)
        | exact ⟨Real.sqrt 2,irrational_sqrt_two⟩
        | (refine ⟨0,?_⟩; constructor <;> linarith [Real.pi_pos])
        | (refine ⟨Real.pi/4,?_⟩; constructor <;> linarith [Real.pi_pos]))
    else
      `(tactic| solve
        | (refine ⟨0,?_⟩; norm_num)
        | (refine ⟨1,?_⟩; norm_num)
        | (refine ⟨2,?_⟩; norm_num)
        | (refine ⟨3,?_⟩; norm_num))
  let some h ← tryProveWithTacticExpr goal tactic (24000 * 1000) | return none
  unless ← verifyInKernel goal h do return none
  return some h

/-- Split and rebuild conjunctions in the original binary bracketing. -/
private partial def leaves (q h : Expr) : MetaM (Array Expr) := do
  if !q.isAppOfArity ``And 2 then return #[h]
  let a ← leaves (q.getArg! 0) (← mkAppM ``And.left #[h])
  let b ← leaves (q.getArg! 1) (← mkAppM ``And.right #[h])
  return a ++ b

private partial def rebuild (q : Expr) (terms : Array Expr) (i : Nat) : MetaM (Expr × Nat) := do
  if !q.isAppOfArity ``And 2 then return (terms[i]!,i+1)
  let (a,j) ← rebuild (q.getArg! 0) terms i
  let (b,k) ← rebuild (q.getArg! 1) terms j
  return (← mkAndIntro a b,k)

private def projections (n : Nat) (h : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  let mut cur := h
  for i in [:n] do
    if i+1 == n then out := out.push cur
    else
      out := out.push (← mkAppM ``And.left #[cur])
      cur ← mkAppM ``And.right #[cur]
  return out

private def projection? (p : Expr) (scalar : Bool) : TermElabM (Option Step) := safeTry do
  forallTelescope p fun xs body => do
    let mut vars := #[]
    let mut guards := #[]
    let mut atoms := #[]
    for z in xs do
      let d ← z.fvarId!.getDecl
      if d.binderInfo == .default && (← isProp d.type) && !body.containsFVar d.fvarId && (← independent xs z) then
        guards := guards.push z
        atoms := atoms ++ flattenAnd d.type
      else vars := vars.push z
    if atoms.isEmpty then return none
    for y in vars do
      let dep (a : Expr) := a.containsFVar y.fvarId!
      if dep body || !(← independent vars y) then continue
      let removed := atoms.filter dep
      if removed.isEmpty then continue
      let kept := atoms.filter (!dep ·)
      let G := mkAndArray kept
      let F ← mkLambdaFVars #[y] (mkAndArray removed)
      let some existsPrf ← (do
          if scalar then return ← scalarProof? y F
          if removed.size != 1 then return none
          let some (v,h) ← defProof? y removed[0]! | return none
          return some (← mkAppOptM ``Exists.intro #[none,some F,some v,some h])) | continue
      let rest := vars.filter (· != y)
      let suffix ← if kept.isEmpty then pure body else mkArrow G body
      let out ← mkForallFVars rest suffix
      let fwd ← withLocalDeclD `original p fun h => do
        let hy ← withLocalDeclD `hg (mkAndArray #[G,mkApp F y]) fun hgf => do
          let gs ← projections kept.size (← mkAppM ``And.left #[hgf])
          let fs ← projections removed.size (← mkAppM ``And.right #[hgf])
          let mut ordered := #[]
          let mut gi := 0
          let mut fi := 0
          for a in atoms do
            if dep a then
              ordered := ordered.push fs[fi]!
              fi := fi+1
            else
              ordered := ordered.push gs[gi]!
              gi := gi+1
          let mut k := 0
          let mut terms := #[]
          for z in xs do
            if guards.contains z then
              let (arg,j) ← rebuild (← inferType z) ordered k
              terms := terms.push arg
              k := j
            else terms := terms.push z
          mkLambdaFVars #[y,hgf] (mkAppN h terms)
        let ex ← withLocalDeclD `g G fun g => mkLambdaFVars #[g] existsPrf
        let proj ← mkAppOptM ``project #[some G,some body,none,some F,some ex]
        let got ← mkAppM ``Iff.mp #[proj,hy]
        let value := if kept.isEmpty then mkApp got (mkConst ``True.intro) else got
        mkLambdaFVars (#[h] ++ rest) value
      let rev ← withLocalDeclD `reduced out fun h => do
        let mut ps := #[]
        for g in guards do ps := ps ++ (← leaves (← inferType g) g)
        let mut ks := #[]
        for (a,hp) in atoms.zip ps do
          if !dep a then ks := ks.push hp
        let got := mkAppN h rest
        let value ← if kept.isEmpty then pure got else do pure (mkApp got (← mkAndArrayProof ks))
        mkLambdaFVars (#[h] ++ xs) value
      let proof ← mkAppM ``Iff.intro #[fwd,rev]
      unless ← closesOverPrefix y #[out,proof] do continue
      return some ⟨out,proof,#[if scalar then .rScalar else .rDefinition]⟩
    return none


private def cancel? (u v : Expr) : TermElabM (Option Step) := safeTry do
  unless u.isAppOfArity ``Iff 2 && v.isAppOfArity ``Iff 2 do return none
  for direct in #[true,false] do
    for i in [:2] do
      for j in [:2] do
        let c := u.getArg! i
        let d := v.getArg! j
        let a := u.getArg! (1-i)
        let b := v.getArg! (1-j)
        let some h ← (do
          if direct then
            if ← safeDefEq c d then return some (refl c).proof
            return none
          tryProveWithTacticExpr (mkIffExpr c d) (← `(tactic| first | rfl | exact Iff.rfl | tauto | simp only [eq_comm])) (220*1000)) | continue
        let h1 := if i == 0 then (refl u).proof else mkApp2 (mkConst ``sharedSwap) a c
        let h2 := if j == 0 then (refl v).proof else mkApp2 (mkConst ``sharedSwap) b d
        let align ← mkAppM ``iff_congr #[h1,h2]
        let cancel ← mkAppOptM ``sharedIff #[some c,some d,some a,some b,some h]
        return some ⟨mkIffExpr a b,← mkIffTrans align cancel,#[.rSharedIff]⟩
  return none

private def tiny? (q : Expr) (fuel : IO.Ref Nat) : TermElabM (Option Expr) := do
  let n ← fuel.get
  if n == 0 then return none
  fuel.set (n-1)
  tryProveWithTacticExpr q (← `(tactic| solve | assumption | exact id | exact True.intro | simp_all only | tauto | safe_omega)) (120*1000)

private def rewriteHead (rs : Array String) (q : Expr) (under : Bool) (fuel : IO.Ref Nat) :
    TermElabM (Option Step) := safeTry do
  if q.isAppOfArity ``Iff 2 then
    let a := q.getArg! 0
    let b := q.getArg! 1
    if rs.contains "G2" then
      if a.isConstOf ``True then return some ⟨b,← mkAppM ``res_true_iff_eqv #[b],#[.rUnitIff]⟩
      if b.isConstOf ``True then return some ⟨a,← mkAppM ``res_iff_true_eqv #[a],#[.rUnitIff]⟩
      if a.isConstOf ``False then return some ⟨mkNot b,← mkAppM ``negLeft #[b],#[.rUnitIff]⟩
      if b.isConstOf ``False then return some ⟨mkNot a,← mkAppM ``negRight #[a],#[.rUnitIff]⟩
    if rs.contains "SHARED" then
      if let some s ← cancel? a b then return some s
    if under && rs.contains "G5" then
      if let some h ← tiny? a fuel then
        return some ⟨b,← mkAppOptM ``knownLeft #[some a,some b,some h],#[.rUnderGuard]⟩
      if let some h ← tiny? b fuel then
        return some ⟨a,← mkAppOptM ``knownRight #[some a,some b,some h],#[.rUnderGuard]⟩
  if rs.contains "G5" && q.isForall && !q.bindingBody!.hasLooseBVars &&
      q.bindingDomain!.isAppOfArity ``And 2 then
    let g := q.bindingDomain!.getArg! 0
    let r := q.bindingDomain!.getArg! 1
    let u := q.bindingBody!
    if let some h ← tiny? (← mkArrow g r) fuel then
      let k ← mkAppOptM ``knownGuard #[some g,some r,some u,some h]
      return some ⟨← mkArrow g u,k,#[.rUnderGuard]⟩
  return none

private partial def tree (rs : Array String) (q : Expr) (under : Bool) (fuel : IO.Ref Nat) :
    TermElabM Step := do
  let lift : TermElabM Step := do
    if q.isForall then
      let dom := q.bindingDomain!
      if !q.bindingBody!.hasLooseBVars && (← isProp dom) then
        let g ← tree rs dom under fuel
        let u := q.bindingBody!
        return ← withLocalDeclD `guard g.goal fun h => do
          let v ← tree rs u true fuel
          if g.ops.isEmpty && v.ops.isEmpty then return refl q
          let pf ← mkLambdaFVars #[h] v.proof
          let k ← mkAppOptM ``impCongr #[some dom,some g.goal,some u,some v.goal,some g.proof,some pf]
          return ⟨← mkArrow g.goal v.goal,k,g.ops ++ v.ops⟩
      return ← withLocalDecl q.bindingName! q.binderInfo dom fun x => do
        let body := q.bindingBody!.instantiate1 x
        let t ← tree rs body under fuel
        if t.ops.isEmpty then return refl q
        let pf ← mkAppM ``res_forall_congr #[← mkLambdaFVars #[x] body,
          ← mkLambdaFVars #[x] t.goal,← mkLambdaFVars #[x] t.proof]
        return ⟨← mkForallFVars #[x] t.goal,pf,t.ops⟩
    if q.isAppOfArity ``Exists 2 then
      let pred := q.getArg! 1
      return ← withLocalDeclD (if pred.isLambda then pred.bindingName! else `x) (q.getArg! 0) fun x => do
        let body := (mkApp pred x).headBeta
        let t ← tree rs body under fuel
        if t.ops.isEmpty then return refl q
        let newPred ← mkLambdaFVars #[x] t.goal
        let pf ← mkAppM ``res_exists_congr #[pred,newPred,← mkLambdaFVars #[x] t.proof]
        return ⟨← mkAppM ``Exists #[newPred],pf,t.ops⟩
    if q.isAppOfArity ``Not 1 then
      let t ← tree rs (q.getArg! 0) under fuel
      if t.ops.isEmpty then return refl q
      return ⟨mkNot t.goal,← mkAppM ``res_not_congr #[t.proof],t.ops⟩
    for (head,lem) in #[(``Iff,``iff_congr),(``And,``res_and_congr),(``Or,``res_or_congr)] do
      if q.isAppOfArity head 2 then
        let a ← tree rs (q.getArg! 0) under fuel
        let b ← tree rs (q.getArg! 1) under fuel
        if a.ops.isEmpty && b.ops.isEmpty then return refl q
        let pf ← mkAppM lem #[a.proof,b.proof]
        return ⟨mkApp2 (mkConst head) a.goal b.goal,pf,a.ops ++ b.ops⟩
    return refl q
  let s ← lift
  if let some t ← rewriteHead rs s.goal under fuel then return ← join s t
  return s

/-- Accept strictly smaller closed components only. The local equalities and
    final composition are independently checked, so failure retains the prior proof. -/
def refineExact (cfg : GenerationOptions) (p : Expr) : TermElabM Step := do
  let rs := cfg.rules
  if rs.isEmpty || p.isConstOf ``True then return refl p
  let t0 ← IO.monoMsNow
  let mut acc := refl p
  let fuel ← IO.mkRef 4
  for kind in #["tree","G3","G4","EQ"] do
    if kind == "tree" then
      if !rs.any (fun x => #["G2","SHARED","G5"].contains x) then continue
    else if !rs.contains kind then continue
    let some next ← safeTry (do
      match kind with
      | "tree" => return some (← tree rs acc.goal false fuel)
      | "EQ" => eqTest? acc.goal
      | _ => projection? acc.goal (kind=="G4")) | continue
    if next.ops.isEmpty || resAstSize next.goal >= resAstSize acc.goal then continue
    let whole ← join acc next
    if ← verifyInKernel (mkIffExpr p whole.goal) whole.proof then
      cfg.record fun s => {s with exactFired := s.exactFired ++ next.ops.map RuleId.toCode}
      acc := whole
    else
      cfg.record fun s => {s with exactRejected := s.exactRejected ++ next.ops.map RuleId.toCode}
  let ms := (← IO.monoMsNow) - t0
  cfg.record fun s => {s with exactMs := s.exactMs+ms}
  return acc

end LeanStatDiff.Exact
