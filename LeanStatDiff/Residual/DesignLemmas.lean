import LeanStatDiff.MathlibEnv

namespace LeanStatDiff.Exact
universe u
variable {G C D U V : Prop}

theorem project {X : Sort u} (F : X → Prop) (h : G → ∃ y, F y) :
    (∀ y, G ∧ F y → U) ↔ (G → U) :=
  ⟨fun k g => (h g).elim fun y hy => k y ⟨g,hy⟩, fun k _ h => k h.1⟩

theorem flipEq {X : Sort u} (a b : X) : (a = b) ↔ (b = a) := ⟨Eq.symm,Eq.symm⟩

theorem eqTest {X : Sort u} (a b : X) :
    (∀ y, y = a ↔ y = b) ↔ a = b :=
  ⟨fun h => (h a).mp rfl, fun h => h ▸ fun _ => Iff.rfl⟩

theorem sharedIff (h : C ↔ D) : ((C ↔ U) ↔ (D ↔ V)) ↔ (U ↔ V) := by
  classical
  cases propext h
  by_cases hc : C
  · simp [hc]
  · simp only [hc, false_iff, not_iff_not]

theorem sharedSwap (P Q : Prop) : (P ↔ Q) ↔ (Q ↔ P) := ⟨Iff.symm,Iff.symm⟩

theorem knownLeft (p : U) : (U ↔ V) ↔ V :=
  ⟨fun h => h.mp p, fun v => ⟨fun _ => v, fun _ => p⟩⟩

theorem knownRight (p : V) : (U ↔ V) ↔ U :=
  ⟨fun h => h.mpr p, fun u => ⟨fun _ => p, fun _ => u⟩⟩

theorem knownGuard (p : G → C) : ((G ∧ C) → U) ↔ (G → U) :=
  ⟨fun h g => h ⟨g,p g⟩, fun h gc => h gc.1⟩

theorem impCongr (p : G ↔ C) (q : ∀ _ : C, U ↔ V) : (G → U) ↔ (C → V) :=
  ⟨fun h c => (q c).mp (h (p.mpr c)), fun h g => (q (p.mp g)).mpr (h (p.mp g))⟩

theorem negLeft (P : Prop) : (False ↔ P) ↔ ¬P :=
  ⟨fun h => h.mpr, fun n => ⟨False.elim,n⟩⟩

theorem negRight (P : Prop) : (P ↔ False) ↔ ¬P :=
  ⟨fun h => h.mp, fun n => ⟨n,False.elim⟩⟩

end LeanStatDiff.Exact
