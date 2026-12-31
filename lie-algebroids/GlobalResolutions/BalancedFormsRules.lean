module

public import GlobalResolutions.BalancedForms
public import GlobalResolutions.BalancedLeftMap

@[expose] public section

/-!
# Scalar extension in the forms-first tensor product

No condition on the differential of a degree-zero element of B is needed.
Only g must commute with the two differentials.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {A B C M : Type*} [CommRing A] [Algebra ℝ A]
  [Ring B] [Algebra ℝ B] [Ring C] [Algebra ℝ C] [Algebra A C] [IsScalarTower ℝ A C]
  [AddCommGroup M] [Module ℝ M] [Module A M] [IsScalarTower ℝ A M]
  {α : RingGrade A} {β : RingGrade B} {γ : RingGrade C}
  (V : Right α M) (f : ScalarMap α β) (g : ScalarMap β γ)
  (h0 : α.DegreeZero) (hV : ∀ x a, V.act x a = a • x)
  (hc : ∀ a c, (g.comp f).hom a * c = a • c) (hγ : γ.GradedComm)

theorem formsFirst_unit (x : M) :
    formsFirst V f g h0 hV hc (gen (extend V f) g (gen V f x 1) 1) = 1 ⊗ₜ[A] x := by
  induction x using V.grade.induction with
  | hom i x hx =>
    rw [formsFirst_gen V f g h0 hV hc hx β.one_mem γ.one_mem]
    simp
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply, hu, hv, TensorProduct.tmul_add]

variable {d : Differential β} (D : Connection (extend V f) d)
  (e : Differential γ) (h : g.Commutes d e)

include hγ in
theorem formsFirst_leibniz {j : ℤ} {c : C} (hc' : c ∈ γ.grade.part j) (x : M) :
    leftD g (formsFirst V f g h0 hV hc) D e h (c ⊗ₜ[A] x) =
      e.toLinearMap c ⊗ₜ[A] x +
        koszul j • c • leftD g (formsFirst V f g h0 hV hc) D e h (1 ⊗ₜ[A] x) := by
  have eq := leftD_leibniz g _ D e h (formsFirst_interchanges V f g h0 hV hc hγ)
    hc' (1 ⊗ₜ[A] x)
  simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using eq

variable {N : Type*} [AddCommGroup N] [Module ℝ N] [Module A N] [IsScalarTower ℝ A N]
  (W : Right α N) (hW : ∀ x a, W.act x a = a • x)

include hγ in
theorem formsFirst_linear {m : ℤ} {F : Extension V f →ₗ[ℝ] Extension W f}
    (hF : Morphism (extend V f) (extend W f) m F)
    {j : ℤ} {c : C} (hc' : c ∈ γ.grade.part j) (x : M) :
    leftMap g (formsFirst V f g h0 hV hc) (formsFirst W f g h0 hW hc) hF (c ⊗ₜ[A] x) =
      koszul (m * j) • c •
        leftMap g (formsFirst V f g h0 hV hc) (formsFirst W f g h0 hW hc) hF (1 ⊗ₜ[A] x) := by
  have eq := leftMap_linear g _ _ (formsFirst_interchanges V f g h0 hV hc hγ)
    (formsFirst_interchanges W f g h0 hW hc hγ) hF hc' (1 ⊗ₜ[A] x)
  simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using eq

end GlobalResolutions.Kernel.Balanced
