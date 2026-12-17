import LeanStatDiff.Residual
open Lean Meta Elab Term LeanStatDiff
set_option maxHeartbeats 1000000000
set_option Elab.async false
def K1145 := ∀ {f : ℝ → ℝ}, Monotone f ↔ Monotone f ∨ Antitone f
def R1145 := ∀ {f : ℝ → ℝ}, Monotone f ∨ Antitone f → Monotone f
run_elab do
  let some k := (← getConstInfo ``K1145).value? | throwError "no K"
  let some r := (← getConstInfo ``R1145).value? | throwError "no R"
  let point ← IO.mkRef none
  let some (_,spec,lbl,asns,vs,h) ← tryRefuteStatementWithSpecDetailed r true (some point) | throwError "open"
  logInfo m!"search {lbl} asns {asns.size} vals {vs.size} specialized {spec} negR {← verifyInKernel (mkNot r) h}"
  let some q ← pointAt? k vs spec | throwError "type or arity failure"
  logInfo m!"point {q}"
  logInfo m!"general reproof {(← proveClosedPropInKernel (mkNot q)).isSome}"
  let some t ← pointAt? r vs spec | throwError "R point failed"
  logInfo m!"implication reproof {(← proveClosedPropInKernel (mkNot t)).isSome}"
  let some w ← point.get | throwError "search lost point"
  let some np ← directPointProof q vs w | throwError "point did not lift"
  let some axs ← verifyInKernelWithAxioms (mkNot q) np | throwError "kernel rejected point"
  unless asns.size == 1 && vs.size == 1 do throwError "missing concrete assignment"
  let bad := {w with proof := mkConst ``True.intro}
  if (← directPointProof q vs bad).isSome then throwError "accepted fake point"
  logInfo m!"POINT_1145_OK {axs}"
