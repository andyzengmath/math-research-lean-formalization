module

public import GlobalResolutions.CEUniversalGraded
public import GlobalResolutions.BalancedDifferential

@[expose] public section

/-!
# Intertwining signed derivations can be tested on the coefficients and symbols

The calculation only needs the signed product rules. In particular the
source derivation may be nonzero on degree-zero coefficients.
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A] [Algebra ℝ A] {E : ℕ → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]
variable {T : Type*} [Ring T] [Algebra ℝ T] {β : RingGrade T}
    {f : ScalarMap (RingGrade.base A) β}

def Leibniz (γ : RingGrade T) (D : T →ₗ[ℝ] T) : Prop :=
  ∀ {d : ℤ} {x}, x ∈ γ.grade.part d → ∀ y,
    D (x * y) = D x * y + koszul d • (x * D y)

theorem intertwines_iff (F : ScalarMap (grading A E) β)
    (D : Split A E →ₗ[ℝ] Split A E) (e : T →ₗ[ℝ] T)
    (hD : Leibniz (grading A E) D) (he : Leibniz β e) :
    (∀ z, F.hom (D z) = e (F.hom z)) ↔
      (∀ a, F.hom (D (algebraMap A (Split A E) a)) =
        e (F.hom (algebraMap A (Split A E) a))) ∧
      (∀ i x, F.hom (D (symbol A E i x)) = e (F.hom (symbol A E i x))) := by
  constructor
  · exact fun h => ⟨fun a => h (algebraMap A _ a), fun i x => h (symbol A E i x)⟩
  rintro ⟨hA, hE⟩ z
  induction z using (grading A E).grade.induction with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | hom d x h =>
    change Homogeneous A E d x at h
    induction h with
    | zero => rw [map_zero, map_zero, map_zero]
    | coeff a => exact hA a
    | gen i x => exact hE i x
    | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | mul h₁ _ hx hy =>
      have hmem := (mem_grading A E).mpr h₁
      rw [hD hmem, map_add, map_mul, map_zsmul, map_mul, map_mul,
        he (F.preserves hmem), hx, hy]

theorem Values.commutes_iff (v : Values E f) (hc : β.GradedComm)
    (D : Differential (grading A E)) (e : Differential β) :
    (v.extend hc).Commutes D e ↔
      (∀ a, (v.extend hc).hom (D.toLinearMap (algebraMap A (Split A E) a)) =
        e.toLinearMap (f.hom a)) ∧
      (∀ i x, (v.extend hc).hom (D.toLinearMap (symbol A E i x)) =
        e.toLinearMap (v.value i x)) := by
  simpa only [ScalarMap.Commutes, extend_coeff, extend_symbol] using
    intertwines_iff (v.extend hc) D.toLinearMap e.toLinearMap D.leibniz e.leibniz

end GlobalResolutions.Kernel.CE
