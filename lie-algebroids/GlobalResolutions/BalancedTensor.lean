module

public import GlobalResolutions.BalancedModule
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

/-!
# Balanced extension over an associative real algebra

The relation uses the left action of the source algebra on the target. It is
imposed on all elements, including inhomogeneous ones.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {A B M : Type*}
  [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B] [AddCommGroup M] [Module ℝ M]
  {α : RingGrade A} {β : RingGrade B}
  (V : Right α M) (f : ScalarMap α β)

/-- The relations of the balanced tensor product: the real span of the elements
`x · a ⊗ b - x ⊗ f a * b` of the tensor product over the real numbers. -/
def relations : Submodule ℝ (M ⊗[ℝ] B) :=
  Submodule.span ℝ {z | ∃ (x : M) (a : A) (b : B),
    z = V.act x a ⊗ₜ[ℝ] b - x ⊗ₜ[ℝ] (f.hom a * b)}

/-- The real vector space `V ⊗_A B`: the quotient of the tensor product over the real numbers by the
relations `x · a ⊗ b = x ⊗ f a * b`. -/
abbrev Extension := (M ⊗[ℝ] B) ⧸ relations V f

/-- The element `x ⊗ b` of `V ⊗_A B`. -/
def gen : M →ₗ[ℝ] B →ₗ[ℝ] Extension V f :=
  (TensorProduct.mk ℝ M B).compr₂ (relations V f).mkQ

theorem balance (x : M) (a : A) (b : B) :
    gen V f (V.act x a) b = gen V f x (f.hom a * b) := by
  apply (Submodule.Quotient.eq _).mpr
  exact Submodule.subset_span ⟨x, a, b, rfl⟩

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
  (l : M →ₗ[ℝ] B →ₗ[ℝ] W)
  (H : ∀ x a b, l (V.act x a) b = l x (f.hom a * b))

/-- A real bilinear map descends as soon as it respects balancing. -/
def lift : Extension V f →ₗ[ℝ] W :=
  (relations V f).liftQ (TensorProduct.lift l) (by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨x, a, b, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul, H, sub_self])

theorem lift_gen (x : M) (b : B) :
    lift V f l H (gen V f x b) = l x b := rfl

@[elab_as_elim]
theorem gen_induction {P : Extension V f → Prop} (z : Extension V f)
    (one : ∀ x b, P (gen V f x b))
    (add : ∀ u v, P u → P v → P (u + v)) : P z := by
  obtain ⟨w, rfl⟩ := (relations V f).mkQ_surjective z
  induction w using TensorProduct.inductionOn with
  | tmul x b => exact one x b
  | add u v hu hv =>
      rw [map_add]
      exact add _ _ hu hv

theorem gen_ext {g h : Extension V f →ₗ[ℝ] W}
    (he : ∀ x b, g (gen V f x b) = h (gen V f x b)) : g = h := by
  apply LinearMap.ext
  intro z
  induction z using gen_induction V f with
  | one x b => exact he x b
  | add u v hu hv => rw [map_add, map_add, hu, hv]

theorem lift_unique (g : Extension V f →ₗ[ℝ] W)
    (he : ∀ x b, g (gen V f x b) = l x b) : g = lift V f l H := by
  apply gen_ext V f
  intro x b
  rw [lift_gen, he]

end GlobalResolutions.Kernel.Balanced
