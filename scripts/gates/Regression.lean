import LeanStatDiff.Residual

open Lean Meta LeanStatDiff
namespace ResidualTests

set_option Elab.async false

theorem emptyBinder : (∀ _ : Empty, False) ∧ ¬False := ⟨(fun e => nomatch e), id⟩
theorem unsatisfiable : (∀ n : Nat, n < 0 → False) ∧ ¬False :=
  ⟨fun n => Nat.not_lt_zero n, id⟩
theorem circular : (∀ n : Nat, n = n.succ → False) ∧ ¬False :=
  ⟨fun n => Nat.ne_of_lt (Nat.lt_succ_self n), id⟩
theorem quantifier :
    ((∀ x : Bool, x = true) ↔ (∀ x : Bool, x = false)) ∧
    ¬(∀ x : Bool, (x = true ↔ x = false)) := by simp

theorem level0 : ¬ (∀ X : Type, Nonempty X) :=
  fun h => (h Empty).elim (fun e => nomatch e)
theorem noFalse : ¬False := id

def branch (p : Expr) (neg : Option Expr := none) : ExactBranchData :=
  {rawBranch := p, rawToTarget := mkLambda `_x .default p (mkBVar 0), rBranch := p,
   brEqv := mkApp (mkConst ``Iff.refl) p, ops := #[], refutePrf? := neg}

run_meta do
  for n in #[``emptyBinder, ``unsatisfiable, ``circular, ``quantifier, ``level0, ``noFalse] do
    let info ← getConstInfo n
    let some prf := info.value? true | throwError "no body {n}"
    let some axs ← verifyInKernelWithAxioms info.type prf | throwError "rejected {n}"
    logInfo m!"kernel-ok {n} {axs}"
  let f := mkConst ``False
  let d := branch f (some (mkConst ``noFalse))
  let u := branch f
  let t := branch (mkConst ``True)
  if (← terminalOr? #[d,u]).isSome then throwError "one branch is insufficient"
  for (bs,want) in #[(#[d,d],f),(#[u,t,u],mkConst ``True)] do
    let some (target,r,iffPrf) ← terminalOr? bs | throwError "missed terminal branch"
    unless r == want && (← verifyInKernel (mkIffExpr target r) iffPrf) do
      throwError "invalid terminal branch assembly"
  let e := mkForall `X .default (mkSort (Level.succ (Level.param `u)))
    (mkApp (mkConst ``Nonempty [Level.succ (Level.param `u)]) (mkBVar 0))
  let spec := mkConst ``level0
  unless ← verifyInKernel (mkNot (groundLevelParamsToZero e)) spec do throwError "level zero rejected"
  if ← verifyInKernel (mkNot e) spec then throwError "level zero escaped"
  unless separationOfTag "unproved" == .unverified && separationOfTag "proved_outside" == .offDomain &&
      summarizeSeparation #[.premise,.sharedConclusion] == .disjunctive do throwError "wrong domain status"
  logInfo "SYNTHETIC_6_OK"

end ResidualTests
