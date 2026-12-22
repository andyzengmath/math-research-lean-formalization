module

public import Submersion.Relations
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# From first homology to the ideal tensor test

Use any projective resolution of the quotient. Comparing its degree-zero
presentation with the standard quotient map avoids a choice of generators
for the syzygy module.
-/

@[expose] public section

noncomputable section

open Function TensorProduct LinearMap

namespace Submersion

variable {R : Type} [CommRing R] {M P₀ P₁ P₂ : Type}
  [AddCommGroup M] [Module R M] [AddCommGroup P₀] [Module R P₀]
  [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂]

/-- Exactness at degree one after tensoring forces tensor injectivity for the
image of the first differential. -/
private theorem injective_range (d : P₂ →ₗ[R] P₁) (f : P₁ →ₗ[R] P₀) (zero : f.comp d = 0)
    (h : Exact (d.rTensor M) (f.rTensor M)) :
    Injective (f.range.subtype.rTensor M) := by
  have hsur := rTensor_surjective M (range_eq_top.mp f.range_rangeRestrict)
  have hcomp : f.range.subtype.comp f.rangeRestrict = f := rfl
  have hzero : f.rangeRestrict.comp d = 0 := by
    ext x
    exact LinearMap.congr_fun zero x
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := hsur x
  rw [← rTensor_comp_apply, hcomp] at hx
  obtain ⟨z, rfl⟩ := (h y).mp hx
  rw [← rTensor_comp_apply, hzero, rTensor_zero, LinearMap.zero_apply]

/-- With a projective degree-zero term, compare the two kernels by lifting the
quotient maps in both directions. Their composite differs from the identity by
a map through the ambient free module. -/
theorem tensor_injective_of_exact_resolution [Module.Projective R P₀] (I : Ideal R)
    (d : P₂ →ₗ[R] P₁) (f : P₁ →ₗ[R] P₀) (π : P₀ →ₗ[R] R ⧸ I)
    (zero : f.comp d = 0) (exact₀ : Exact f π) (onto : Surjective π)
    (exact₁ : Exact (d.rTensor M) (f.rTensor M)) :
    Injective (I.subtype.rTensor M) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π I.mkQ onto
  obtain ⟨t, ht⟩ := Module.projective_lifting_property I.mkQ π I.mkQ_surjective
  have smem (x : I) : s x.val ∈ f.range := by
    rw [← exact₀.linearMap_ker_eq, mem_ker]
    exact (LinearMap.congr_fun hs x.val).trans ((Submodule.Quotient.mk_eq_zero I).mpr x.property)
  have tmem (y : f.range) : t y.val ∈ I := by
    apply (Submodule.Quotient.mk_eq_zero I).mp
    have hy : π y.val = 0 := by
      rw [← mem_ker, exact₀.linearMap_ker_eq]
      exact y.property
    exact (LinearMap.congr_fun ht y.val).trans hy
  have diff (x : R) : x - t (s x) ∈ I := by
    apply (Submodule.Quotient.mk_eq_zero I).mp
    change I.mkQ (x - t (s x)) = 0
    rw [map_sub, show I.mkQ (t (s x)) = π (s x) from LinearMap.congr_fun ht _,
      show π (s x) = I.mkQ x from LinearMap.congr_fun hs _, sub_self]
  let u := (s.comp I.subtype).codRestrict f.range smem
  let v := (t.comp f.range.subtype).codRestrict I tmem
  let w := (LinearMap.id - t.comp s).codRestrict I diff
  have square : f.range.subtype.comp u = s.comp I.subtype := rfl
  have compare : v.comp u + w.comp I.subtype = LinearMap.id := by
    ext x
    change t (s x.val) + (x.val - t (s x.val)) = x.val
    exact add_sub_cancel _ _
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have hu : u.rTensor M z = 0 := by
    apply injective_range d f zero exact₁
    rw [← rTensor_comp_apply, square, rTensor_comp_apply, hz, map_zero, map_zero]
  have eq := LinearMap.congr_fun (congrArg (LinearMap.rTensor M) compare) z
  rw [rTensor_add, LinearMap.add_apply, rTensor_comp_apply, rTensor_comp_apply,
    rTensor_id, LinearMap.id_apply, hu, hz, map_zero, map_zero, add_zero] at eq
  exact eq.symm

end Submersion
