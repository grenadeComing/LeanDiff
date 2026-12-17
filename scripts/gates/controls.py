"""Emit independent proof fixtures on the actual round-tripped residuals.
These examples do not run inside the automatic solver or its timed ablation.
"""
import json,sys
from pathlib import Path
from validate import rows
d=rows(Path(sys.argv[1]))
proofs={
"1262":r"""by
  intro p hp
  have lo := hp.1.two_le
  have md := hp.2
  change p % 4 = 1 at md
  have lt : 2 < p := by omega
  refine iff_congr (exists_congr ?_) ?_
  · intro x
    change x^4 % p = 2 % p ↔ _
    rw [Nat.mod_eq_of_lt lt]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,by exact_mod_cast h⟩
  · rintro ⟨a,b,h⟩
    refine ⟨a.natAbs,b.natAbs,?_⟩
    have e : (p : ℤ) = (↑a.natAbs : ℤ)^2 + 64 * (↑b.natAbs : ℤ)^2 := by
      simpa only [Int.natCast_natAbs,sq_abs] using h
    exact_mod_cast e""",
"0563":r"""by
  intro X Y _ _ p A h
  exact ⟨fun _ => h.1 _ h.2, fun _ => h.1.comp h.2.isOpenMap_subtype_val⟩""",
"0805":r"""by
  intro h
  exact not_isOpen_singleton (0 : ℝ) (@h ℝ ℝ _ _ id {0} (fun s hs => by simpa using hs))""",
"1145":r"""by
  intro h
  have ho : IsOpenMap (fun x : ℝ => -x) := (Homeomorph.neg ℝ).isOpenMap
  have hs : Antitone (fun x : ℝ => -x) := fun _ _ h => neg_le_neg h
  have hm := (@h (fun x : ℝ => -x) ⟨continuous_neg,ho⟩).mpr (Or.inr hs)
  have hh := hm (show (0:ℝ) ≤ 1 by norm_num)
  norm_num at hh""",
"0923":r"""by
  intro h
  have ho : IsOpenMap (fun x : ℝ => -x) := (Homeomorph.neg ℝ).isOpenMap
  have hs : StrictAnti (fun x : ℝ => -x) := fun _ _ h => neg_lt_neg h
  have hm := (@h (fun x : ℝ => -x) ⟨continuous_neg,ho⟩).mpr (Or.inr hs)
  have hh := hm (show (0:ℝ) ≤ 1 by norm_num)
  norm_num at hh"""
}
print("""import Mathlib
import LeanStatDiff.Residual
open Lean Meta LeanStatDiff
namespace Controls
set_option Elab.async false
set_option maxHeartbeats 20000000""")
for k,pr in proofs.items():
    a=d["test_"+k]["diagnostics"]["solver_export"]
    assert a["verified"] and not a["protected_inputs"]
    t=a["arms"][2]
    if k=="0805":t=t.replace("u_1","0").replace("u_2","0")
    if k=="0563":print("universe u_1 u_2")
    if k in ["0805","1145","0923"]:t="¬ ("+t+")"
    print(f"theorem check{k} :\n  "+t.replace("\n","\n  ")+" := "+pr)
print("""run_meta do
  for n in #[``check1262,``check0563,``check0805,``check1145,``check0923] do
    let d ← getConstInfo n
    let some h := d.value? true | throwError "missing proof"
    let some a ← verifyInKernelWithAxioms d.type h | throwError "invalid proof"
    logInfo m!"control-ok {n} {a}"
end Controls""")
