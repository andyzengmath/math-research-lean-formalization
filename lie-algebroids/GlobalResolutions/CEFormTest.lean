module

public import GlobalResolutions.CEDerivations

@[expose] public section

/-!
# The positive differential tests stop one degree before the top

The equation for a symbol in cochain degree d takes values in degree
d + 1. It holds automatically if the target vanishes in that degree.
-/

open GlobalResolutions.Kernel.Balanced

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A] [Algebra ℝ A] {E : ℕ → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]
    {T : Type*} [Ring T] [Algebra ℝ T] {β : RingGrade T} {p : ℕ}
    (Φ : ScalarMap (grading A E) β) (Q : Differential (grading A E)) (D : Differential β)
    (hz : ∀ (d : ℤ), (p : ℤ) < d → ∀ z ∈ β.grade.part d, z = 0)

include hz in
theorem symbol_tests_iff_below :
    (∀ i l, Φ.hom (Q.toLinearMap (symbol A E i l)) = D.toLinearMap (Φ.hom (symbol A E i l))) ↔
      ∀ i, i + 1 < p → ∀ l, Φ.hom (Q.toLinearMap (symbol A E i l)) =
        D.toLinearMap (Φ.hom (symbol A E i l)) := by
  refine ⟨fun h i _ => h i, fun h i l => ?_⟩
  by_cases hi : i + 1 < p
  · exact h i hi l
  have hp : (p : ℤ) < degree i + 1 := by unfold degree; omega
  have hm := symbol_mem A E i l
  exact (hz _ hp _ (Φ.preserves (Q.degree hm))).trans
    (hz _ hp _ (D.degree (Φ.preserves hm))).symm

include hz in
theorem commutes_iff_below :
    Φ.Commutes Q D ↔
      (0 < p → ∀ a, Φ.hom (Q.toLinearMap (algebraMap A (Split A E) a)) =
        D.toLinearMap (Φ.hom (algebraMap A (Split A E) a))) ∧
      ∀ i, i + 1 < p → ∀ l, Φ.hom (Q.toLinearMap (symbol A E i l)) =
        D.toLinearMap (Φ.hom (symbol A E i l)) := by
  refine (intertwines_iff Φ _ _ Q.leibniz D.leibniz).trans
    (and_congr ?_ (symbol_tests_iff_below Φ Q D hz))
  refine ⟨fun h _ => h, fun h a => ?_⟩
  by_cases hp : 0 < p
  · exact h hp a
  have hd : (p : ℤ) < 0 + 1 := by omega
  have hm := coeff_mem A E a
  exact (hz _ hd _ (Φ.preserves (Q.degree hm))).trans
    (hz _ hd _ (D.degree (Φ.preserves hm))).symm

end GlobalResolutions.Kernel.CE
