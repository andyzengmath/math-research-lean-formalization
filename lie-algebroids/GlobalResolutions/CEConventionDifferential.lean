module

public import GlobalResolutions.CEConvention

@[expose] public section

/-!
# Transport of the differential under the involution of symbol conventions
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A] [Algebra ℝ A] {E : ℕ → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

def conjugate (D : Differential (grading A E)) : Differential (grading A E) where
  toLinearMap := (rephase A E).hom.toLinearMap.comp
    (D.toLinearMap.comp (rephase A E).hom.toLinearMap)
  degree hx :=
    (rephase A E).preserves (D.degree ((rephase A E).preserves hx))
  square x := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, rephase_involutive A E _,
      D.square, map_zero]
  leibniz := by
    intro i x hx y
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      D.leibniz ((rephase A E).preserves hx), map_add, map_zsmul, rephase_involutive A E _]

theorem rephase_commutes (D : Differential (grading A E)) :
    (rephase A E).Commutes D (conjugate D) := by
  intro x
  simp only [conjugate, LinearMap.comp_apply, AlgHom.toLinearMap_apply, rephase_involutive A E _]

theorem conjugate_apply (D : Differential (grading A E)) (x : Split A E) :
    (conjugate (conjugate D)).toLinearMap x = D.toLinearMap x := by
  simp only [conjugate, LinearMap.comp_apply, AlgHom.toLinearMap_apply, rephase_involutive A E _]

end GlobalResolutions.Kernel.CE
