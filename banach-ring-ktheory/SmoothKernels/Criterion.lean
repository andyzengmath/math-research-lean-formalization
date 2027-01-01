module

public import HUnital.Excision
public import HUnital.FlatIdeals
public import HUnital.Insertion

/-!
# Criteria for H-unitality

Algebras need not have a unit.

* `isHUnital_of_leftFactor_ideal`: an algebra `D` over a field is H-unital if for every finite
  subset there are an element `x` and a right ideal `W` such that the multiplication by `x` from the
  left is injective on `W` and the finite subset lies in `x W`. This is a special case of the
  criterion `HUnital.isHUnital_of_splitting`.
* `IsHUnital.of_retract`: a retract of an H-unital algebra is H-unital.
* `IsTwoSidedIdeal`: two-sided ideals `J` of an algebra `D`. The quotient `D ⧸ J` of modules is then
  an algebra with the product `[a] [b] = [a b]`.
* `isHUnital_quotient`: let `S` be a two-sided ideal of a complex algebra `D`. If `S` and `D` are
  H-unital over a field `k ⊆ ℂ`, then so is `D ⧸ S`.
-/

@[expose] public section

open scoped TensorProduct

namespace SmoothKernels

open HUnital

section LeftFactor

variable {k : Type*} [Field k] {D : Type*} [NonUnitalRing D] [Module k D] [IsScalarTower k D D]
  [SMulCommClass k D D]

/-- An algebra over a field `k` is H-unital if for every finite subset `s` there are an element `x`
and a right ideal `W`, which is a linear subspace over `k`, such that `x y = 0` implies `y = 0` for
`y ∈ W`, and every element of `s` is of the form `x y` with `y ∈ W`. -/
theorem isHUnital_of_leftFactor_ideal (h : ∀ s : Finset D, ∃ (x : D) (W : Submodule k D),
    (∀ y ∈ W, ∀ d, y * d ∈ W) ∧ (∀ y ∈ W, x * y = 0 → y = 0) ∧ ∀ d ∈ s, ∃ y ∈ W, x * y = d) :
    IsHUnital k D := by
  refine isHUnital_of_splitting fun s ↦ ?_
  obtain ⟨x, W, hW, hx, hs⟩ := h s
  -- the multiplication by `x` as an isomorphism of `W` with the right ideal `x W`
  let f : W →ₗ[k] D := LinearMap.mulLeft k x ∘ₗ W.subtype
  have hf : Function.Injective f :=
    (injective_iff_map_eq_zero f).2 fun y hy ↦ Subtype.ext (hx y y.2 hy)
  let e := LinearEquiv.ofInjective f hf
  have he (y : W) (d : D) : x * y * d ∈ LinearMap.range f :=
    ⟨⟨y * d, hW y y.2 d⟩, (mul_assoc x (y : D) d).symm⟩
  refine ⟨LinearMap.range f, ?_, TensorProduct.mk k D D x ∘ₗ W.subtype ∘ₗ e.symm.toLinearMap,
    fun d hd ↦ ?_, fun y d ↦ ?_, fun y ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩ d
    exact he y d
  · obtain ⟨y, hy, rfl⟩ := hs d hd
    exact ⟨⟨y, hy⟩, rfl⟩
  · obtain ⟨y, rfl⟩ := e.surjective y
    have h₁ : (⟨(e y : D) * d, he y d⟩ : LinearMap.range f) = e ⟨y * d, hW y y.2 d⟩ :=
      Subtype.ext (mul_assoc x (y : D) d)
    rw [h₁]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      TensorProduct.mk_apply, LinearMap.lTensor_tmul, LinearMap.mulRight_apply,
      Submodule.subtype_apply]
  · obtain ⟨y, rfl⟩ := e.surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      TensorProduct.mk_apply, LinearMap.mul'_apply]
    rfl

end LeftFactor

section Retract

variable {k : Type*} [CommRing k] {A : Type*} [NonUnitalRing A] [Module k A] [IsScalarTower k A A]
  [SMulCommClass k A A] {D : Type*} [NonUnitalRing D] [Module k D] [IsScalarTower k D D]
  [SMulCommClass k D D]

/-- A retract of an H-unital algebra is H-unital. In particular, H-unitality is invariant under
isomorphisms. -/
theorem _root_.HUnital.IsHUnital.of_retract (hD : IsHUnital k D) (i : A →ₙₐ[k] D) (r : D →ₙₐ[k] A)
    (hri : ∀ a, r (i a) = a) : IsHUnital k A := by
  have h (m : ℕ) (z : ⨂[k]^m A) : barMap r m (barMap i m z) = z := by
    have h₁ : barMap r m ∘ₗ barMap i m = LinearMap.id := by
      refine PiTensorProduct.ext (MultilinearMap.ext fun x ↦ ?_)
      change barMap r m (barMap i m (PiTensorProduct.tprod k x)) = PiTensorProduct.tprod k x
      rw [barMap_tprod, barMap_tprod]
      exact congrArg (PiTensorProduct.tprod k) (funext fun j ↦ hri (x j))
    exact congrArg (fun g ↦ g z) h₁
  refine isHUnital_iff.2 fun m z hz ↦ ?_
  obtain ⟨w, hw⟩ := isHUnital_iff.1 hD m (barMap i (m + 1) z) (by
    rw [← barMap_barDiff, hz, map_zero])
  exact ⟨barMap r (m + 2) w, by rw [← barMap_barDiff, hw, h]⟩

end Retract

section Quotient

variable {R : Type*} [CommRing R] {D : Type*} [NonUnitalRing D] [Module R D]

/-- A submodule `J` of an algebra `D` is a two-sided ideal if `d x` and `x d` belong to `J` for all
`x ∈ J` and all `d ∈ D`. -/
class IsTwoSidedIdeal (J : Submodule R D) : Prop where
  mul_mem_left (d : D) {x : D} (hx : x ∈ J) : d * x ∈ J
  mul_mem_right (d : D) {x : D} (hx : x ∈ J) : x * d ∈ J

variable (J : Submodule R D) [IsTwoSidedIdeal J]

/-- The product on the quotient `D ⧸ J` by a two-sided ideal, with `[a] [b] = [a b]`. -/
instance instMulQuotient : Mul (D ⧸ J) where
  mul := Quotient.map₂ (· * ·) fun a a' h b b' h' ↦ by
    rw [← Quotient.eq_iff_equiv, Quotient.eq, Submodule.quotientRel_def] at h h' ⊢
    have h₁ : a * b - a' * b' = a * (b - b') + (a - a') * b' := by
      rw [mul_sub, sub_mul, sub_add_sub_cancel]
    rw [h₁]
    exact add_mem (IsTwoSidedIdeal.mul_mem_left a h') (IsTwoSidedIdeal.mul_mem_right b' h)

theorem mk_mul_mk (a b : D) :
    (Submodule.Quotient.mk a * Submodule.Quotient.mk b : D ⧸ J) = Submodule.Quotient.mk (a * b) :=
  rfl

/-- The quotient of an algebra by a two-sided ideal is an algebra, in general without unit. The
additive group and the module structure are those of the quotient of modules. -/
instance instNonUnitalRingQuotient : NonUnitalRing (D ⧸ J) :=
  { (inferInstance : AddCommGroup (D ⧸ J)) with
    left_distrib := by
      rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
      exact congrArg Submodule.Quotient.mk (mul_add a b c)
    right_distrib := by
      rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
      exact congrArg Submodule.Quotient.mk (add_mul a b c)
    zero_mul := by
      rintro ⟨a⟩
      exact congrArg Submodule.Quotient.mk (zero_mul a)
    mul_zero := by
      rintro ⟨a⟩
      exact congrArg Submodule.Quotient.mk (mul_zero a)
    mul_assoc := by
      rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
      exact congrArg Submodule.Quotient.mk (mul_assoc a b c) }

variable {k : Type*} [CommRing k] [Algebra k R] [Module k D] [IsScalarTower k R D]

instance [IsScalarTower k D D] : IsScalarTower k (D ⧸ J) (D ⧸ J) := ⟨by
  rintro c ⟨a⟩ ⟨b⟩
  exact congrArg Submodule.Quotient.mk (smul_mul_assoc c a b)⟩

instance [SMulCommClass k D D] : SMulCommClass k (D ⧸ J) (D ⧸ J) := ⟨by
  rintro c ⟨a⟩ ⟨b⟩
  exact congrArg Submodule.Quotient.mk (mul_smul_comm c a b).symm⟩

end Quotient

/-- Let `S` be a two-sided ideal of a complex algebra `D`. If `S` and `D` are H-unital over a field
`k ⊆ ℂ`, then so is `D ⧸ S`. -/
theorem isHUnital_quotient {k : Type*} [Field k] [Algebra k ℂ] {D : Type*} [NonUnitalRing D]
    [Module ℂ D] [Module k D] [IsScalarTower k ℂ D] [IsScalarTower k D D] [SMulCommClass k D D]
    (S : NonUnitalSubalgebra ℂ D) [IsTwoSidedIdeal S.toSubmodule] (hS : IsHUnital k S)
    (hD : IsHUnital k D) : IsHUnital k (D ⧸ S.toSubmodule) := by
  let i : S →ₙₐ[k] D :=
    { toFun := Subtype.val
      map_smul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let q : D →ₙₐ[k] D ⧸ S.toSubmodule :=
    { toFun := Submodule.Quotient.mk
      map_smul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  refine IsHUnital.of_quotient (i := i) (q := q) Subtype.val_injective (fun x ↦ ?_)
    (Submodule.Quotient.mk_surjective _) hS hD
  exact (Submodule.Quotient.mk_eq_zero _).trans ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩

end SmoothKernels
