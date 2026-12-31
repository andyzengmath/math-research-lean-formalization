module

public import GlobalResolutions.BalancedRight
public import GlobalResolutions.BalancedConjugate

@[expose] public section

/-!
# The ordinary tensor over a commutative base

When the two actions are given by scalar multiplication, balancing
over a real algebra gives its usual module tensor product.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {A C M : Type*} [CommRing A] [Algebra ℝ A] [Ring C] [Algebra ℝ C]
    [AddCommGroup M] [Module ℝ M] [Module A M] [IsScalarTower ℝ A M]
    [Module A C] [IsScalarTower ℝ A C] {α : RingGrade A} {γ : RingGrade C}
    (V : Right α M) (f : ScalarMap α γ)
    (hV : ∀ x a, V.act x a = a • x) (hf : ∀ a c, f.hom a * c = a • c)

/-- The target algebra can be noncommutative. Only the two scalar actions enter. -/
def ordinary : Extension V f ≃ₗ[ℝ] M ⊗[A] C := by
  let toTensor := lift V f ((TensorProduct.mk A M C).restrictScalars₁₂ ℝ ℝ) (by
    intro x a c
    change V.act x a ⊗ₜ[A] c = x ⊗ₜ[A] (f.hom a * c)
    rw [hV, hf, TensorProduct.smul_tmul])
  let L := TensorProduct.liftAddHom (R := A)
    (LinearMap.toAddMonoidHom'.comp (gen V f).toAddMonoidHom) (by
      intro a x c
      change gen V f (a • x) c = gen V f x (a • c)
      rw [← hV, balance, hf])
  let fromTensor : M ⊗[A] C →ₗ[ℝ] Extension V f :=
    { L with
      map_smul' := by
        intro r w
        change L (r • w) = r • L w
        induction w using TensorProduct.inductionOn with
        | tmul x c =>
          rw [TensorProduct.smul_tmul']
          exact (gen V f).map_smul₂ r x c
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }
  refine LinearEquiv.ofLinearMap toTensor fromTensor ?_ ?_
  · apply LinearMap.ext
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul => rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  · apply LinearMap.ext
    intro w
    induction w using gen_induction V f with
    | one => rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add]

theorem ordinary_gen (x : M) (c : C) :
    ordinary V f hV hf (gen V f x c) = x ⊗ₜ[A] c := rfl

theorem ordinary_symm_tmul (x : M) (c : C) :
    (ordinary V f hV hf).symm (x ⊗ₜ[A] c) = gen V f x c := rfl

theorem ordinary_act (x : M) (b c : C) :
    ordinary V f hV hf ((extend V f).act ((ordinary V f hV hf).symm (x ⊗ₜ[A] b)) c) =
      x ⊗ₜ[A] (b * c) := by
  rw [ordinary_symm_tmul, extend_act_gen, ordinary_gen]

theorem ordinary_degree {i j : ℤ} {x : M} {c : C}
    (hx : x ∈ V.grade.part i) (hc : c ∈ γ.grade.part j) :
    x ⊗ₜ[A] c ∈ ((totalGrade V f).transfer (ordinary V f hV hf)).part (i + j) := by
  rw [Grading.mem_transfer, ordinary_symm_tmul]
  exact gen_mem V f hx hc

end GlobalResolutions.Kernel.Balanced
