import LeanStatDiff.Residual
open Lean Meta Elab Term LeanStatDiff
namespace DomainTests
set_option Elab.async false
set_option maxHeartbeats 100000000

def ref := ∀ x : ℕ, x = 1 → x = 1
def onDomain := ∀ x : ℕ, x = 1 → x < 2
def wrong := ∀ x : ℕ, x = 1 → x > 2
def prem := ∀ x : ℕ, x = 0 → x = 1
def longer := ∀ x : ℕ, x = 1 ∧ 0 < x → x = 1
theorem off : ¬ (∀ x : ℕ, x < 2 → x = 1) := fun f => Nat.zero_ne_one (f 0 (by decide))
theorem negA : ¬ ((∀ x : ℕ, x = 1 ↔ x = 1) ∧ (∀ x : ℕ, x = 1 ↔ x < 2)) :=
  fun h => off fun x => (h.2 x).mpr
theorem positiveB : (∀ x : ℕ, x = 1 ↔ x = 1) ∧ (∀ x : ℕ, x = 1 ∧ x = 1 → (x = 1 ↔ x < 2)) :=
  ⟨fun _ => Iff.rfl, fun _ h => by rw [h.1]; decide⟩
theorem inconsistent : ¬ ((∀ x : ℕ, x = 1 ↔ x = 1) ∧ (∀ x : ℕ, x = 1 ∧ x = 1 → (x = 1 ↔ x > 2))) :=
  fun h => (by decide : ¬ (1:ℕ) > 2) ((h.2 1 ⟨rfl,rfl⟩).mp rfl)

def unpack (n : Name) : MetaM Expr := do
  let some v := (← getConstInfo n).value? true | throwError "missing example"
  return v

run_elab do
  for (l,r) in #[(``ref,``onDomain),(``ref,``wrong),(``ref,``prem),(``ref,``ref),(``longer,``ref)] do
    let a ← unpack l
    let b ← unpack r
    let ha := mkApp (mkConst ``Iff.refl) a
    let hb := mkApp (mkConst ``Iff.refl) b
    withAlignedCandidates a b fun _ _ cs complete => do
      unless complete && cs.size == 1 do throwError "alignment"
      let ev : CandidateEvidence := {facts := #[{
        component := .unconditional,reverse := true,negative := true,
        goal := (← getConstInfo ``off).type,proof := mkConst ``off }]}
      let mut goal? := none
      for mode in #[DomainMode.raw,.basic,.full] do
        let some (rr,re,_) ← buildExactDomainResidual a b ha hb cs true
          {domain := some mode,evidence := #[ev],auditA := true,generateOnly := true,rules := ← readExactRules}
          | throwError "missing result"
        unless checkResidualExactnessInvariant rr do throwError "invariant"
        let d := rr.domainReport.get!
        let e := rr.exactTargetCert.get!.theoremExpr.get!
        let t := e.getArg! 1
        if let some old := goal? then
          unless ← safeDefEq old t do throwError "different targets"
        goal? := some t
        if l == ``longer && mode == .full && d.guards != #["right"] then throwError "expected right"
        if mode != .raw then continue
        unless ← safeDefEq re t do throwError "raw changed"
        let wit : Plugins.Proposal := {premise := r == ``prem,reverse := false,args := #[mkNatLit 1]}
        if r == ``onDomain then
          unless d.a == "REFUTED" && (← verifyInKernel t (mkConst ``positiveB)) do throwError "A/B conflated"
          if (← Plugins.acceptWitness t cs #[{wit with reverse := true,args := #[mkNatLit 0]}]).isSome then
            throwError "off-domain witness"
          let some pos ← Plugins.acceptReply rr (mkConst ``positiveB) false | throwError "valid positive"
          unless pos.size == 3 do throwError "missing E"
          if (← Plugins.acceptReply rr (mkConst ``negA) true).isSome then throwError "negA incorrectly implies negB"
          if (← Plugins.acceptReply rr (mkConst ``positiveB) false true).isSome then throwError "specialization"
        if r == ``wrong || r == ``prem then
          let some _ ← Plugins.acceptWitness t cs #[wit] | throwError "missing witness {r}"
          if (← Plugins.acceptWitness t cs #[{wit with args := #[mkConst ``Bool.true]}]).isSome then
            throwError "wrong argument type"
          if (← Plugins.acceptWitness (mkOrExpr t t) (cs ++ cs) #[wit]).isSome then throwError "missing branch"
          let some _ ← Plugins.acceptWitness (mkOrExpr t t) (cs ++ cs) #[wit,wit] | throwError "two branches"
        if r == ``wrong then
          let some neg ← Plugins.acceptReply rr (mkConst ``inconsistent) true | throwError "valid negative"
          unless neg.size == 2 do throwError "refutation cannot prove negE"
      logInfo m!"domain-ok {l} {r}"
  logInfo "DOMAIN_OK"
end DomainTests
