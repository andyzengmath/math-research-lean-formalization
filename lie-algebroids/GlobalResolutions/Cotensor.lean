module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

/-!
# Constant-anchor cotensors

The linear part of Lemma 5.1. The pullback is taken over the ground field.
The vector space of parameters may be infinite-dimensional.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Cotensor

variable {k F T Ω : Type*} [Field k]
  [AddCommGroup F] [Module k F] [AddCommGroup T] [Module k T]
  [AddCommGroup Ω] [Module k Ω]

variable (ρ : F →ₗ[k] T) (e : Ω) (ε : Ω →ₗ[k] k)

/-- The fiber product of `ρ ⊗ 1` and `t ↦ t ⊗ e`. -/
def pullback : Submodule k ((F ⊗[k] Ω) × T) :=
  ((ρ.rTensor Ω).comp (LinearMap.fst k _ T)).eqLocus
    (((TensorProduct.mk k T Ω).flip e).comp (LinearMap.snd k _ T))

@[simp] theorem mem_pullback (z : F ⊗[k] Ω) (t : T) :
    (z, t) ∈ pullback ρ e ↔ ρ.rTensor Ω z = t ⊗ₜ[k] e := Iff.rfl

theorem condition (x : pullback ρ e) : ρ.rTensor Ω x.val.1 = x.val.2 ⊗ₜ[k] e :=
  x.property

/-- The anchor of the cotensor. -/
def projection : pullback ρ e →ₗ[k] T :=
  (LinearMap.snd k _ T).comp (pullback ρ e).subtype

@[simp] theorem projection_apply (x : pullback ρ e) : projection ρ e x = x.val.2 := rfl

/-- Constant extension is defined even for a noninjective anchor. -/
def constant : F →ₗ[k] pullback ρ e :=
  (((TensorProduct.mk k F Ω).flip e).prod ρ).codRestrict (pullback ρ e) fun _ => rfl

@[simp] theorem constant_val (a : F) : (constant ρ e a).val = (a ⊗ₜ[k] e, ρ a) := rfl

/-- The parameter space is flat over the field, including in infinite dimension. -/
theorem tensor_injective (hρ : Function.Injective ρ) : Function.Injective (ρ.rTensor Ω) :=
  Module.Flat.rTensor_preserves_injective_linearMap ρ hρ

/-- With zero anchor component, tensor exactness identifies the allowed forms
with forms valued in the kernel of the anchor. -/
def homogeneousEquiv : (ρ.ker ⊗[k] Ω) ≃ₗ[k] (ρ.rTensor Ω).ker :=
  (LinearEquiv.ofInjective (ρ.ker.subtype.rTensor Ω)
    (tensor_injective ρ.ker.subtype ρ.ker.injective_subtype)).trans
      (LinearEquiv.ofEq _ _ (Module.Flat.rTensor_exact Ω
        ρ.exact_subtype_ker_map).linearMap_ker_eq.symm)

@[simp] theorem homogeneousEquiv_val (u : ρ.ker ⊗[k] Ω) :
    (homogeneousEquiv ρ u).val = ρ.ker.subtype.rTensor Ω u := rfl

/-- In each nonzero homogeneous degree the anchor component is zero, so the
cotensor component consists of the kernel of `ρ ⊗ 1` on the forms of that degree. -/
theorem homogeneous_ker_eq_bot (hρ : Function.Injective ρ) :
    LinearMap.ker (ρ.rTensor Ω) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (tensor_injective ρ hρ)

theorem projection_injective (hρ : Function.Injective ρ) :
    Function.Injective (projection ρ e) := by
  intro x y hxy
  change x.val.2 = y.val.2 at hxy
  refine Subtype.ext (Prod.ext ?_ hxy)
  apply tensor_injective ρ hρ
  rw [condition, condition, hxy]

theorem eq_zero_of_projection_eq_zero (hρ : Function.Injective ρ)
    (x : pullback ρ e) (hx : projection ρ e x = 0) : x = 0 :=
  projection_injective ρ e hρ (hx.trans (map_zero _).symm)

/-- Evaluation of the parameter factor at a vertex. -/
def tensorEval : F ⊗[k] Ω →ₗ[k] F :=
  (TensorProduct.rid k F).toLinearMap.comp (ε.lTensor F)

@[simp] theorem tensorEval_tmul (a : F) (ω : Ω) :
    tensorEval ε (a ⊗ₜ[k] ω) = ε ω • a := by
  simp [tensorEval]

theorem tensorEval_naturality (z : F ⊗[k] Ω) :
    ρ (tensorEval ε z) = tensorEval ε (ρ.rTensor Ω z) := by
  induction z using TensorProduct.inductionOn with
  | tmul => simp
  | add _ _ hx hy => simp [hx, hy]

def evaluate : pullback ρ e →ₗ[k] F :=
  (tensorEval ε).comp ((LinearMap.fst k _ T).comp (pullback ρ e).subtype)

theorem evaluate_constant (he : ε e = 1) (a : F) : evaluate ρ e ε (constant ρ e a) = a := by
  change tensorEval ε (a ⊗ₜ[k] e) = a
  rw [tensorEval_tmul, he, one_smul]

theorem anchor_evaluate (he : ε e = 1) (x : pullback ρ e) :
    ρ (evaluate ρ e ε x) = projection ρ e x := by
  change ρ (tensorEval ε x.val.1) = x.val.2
  rw [tensorEval_naturality, condition, tensorEval_tmul, he, one_smul]

/-- Constant extension is an isomorphism, with inverse given by any vertex evaluation. -/
def constantEquiv (he : ε e = 1) (hρ : Function.Injective ρ) : F ≃ₗ[k] pullback ρ e where
  toLinearMap := constant ρ e
  invFun := evaluate ρ e ε
  left_inv := evaluate_constant ρ e ε he
  right_inv x := projection_injective ρ e hρ (anchor_evaluate ρ e ε he x)

@[simp] theorem constantEquiv_val (he : ε e = 1) (hρ : Function.Injective ρ) (a : F) :
    (constantEquiv ρ e ε he hρ a).val = (a ⊗ₜ[k] e, ρ a) := rfl

@[simp] theorem projection_constantEquiv (he : ε e = 1) (hρ : Function.Injective ρ) (a : F) :
    projection ρ e (constantEquiv ρ e ε he hρ a) = ρ a := rfl

theorem projection_comp_constantEquiv (he : ε e = 1) (hρ : Function.Injective ρ) :
    (projection ρ e).comp (constantEquiv ρ e ε he hρ).toLinearMap = ρ :=
  LinearMap.ext (projection_constantEquiv ρ e ε he hρ)

@[simp] theorem constantEquiv_symm_apply (he : ε e = 1) (hρ : Function.Injective ρ)
    (x : pullback ρ e) : (constantEquiv ρ e ε he hρ).symm x = tensorEval ε x.val.1 := rfl

theorem tensor_eq_constant (he : ε e = 1) (hρ : Function.Injective ρ) (x : pullback ρ e) :
    x.val.1 = tensorEval ε x.val.1 ⊗ₜ[k] e :=
  congrArg (fun y : pullback ρ e => y.val.1) ((constantEquiv ρ e ε he hρ).apply_symm_apply x).symm

theorem evaluate_independent (he : ε e = 1) (ε' : Ω →ₗ[k] k) (he' : ε' e = 1)
    (hρ : Function.Injective ρ) : evaluate ρ e ε = evaluate ρ e ε' :=
  LinearMap.ext fun x =>
    hρ ((anchor_evaluate ρ e ε he x).trans (anchor_evaluate ρ e ε' he' x).symm)

/-- For the empty test the parameter space is zero, so the projection itself is
an isomorphism for every anchor. -/
def emptyEquiv [Subsingleton Ω] : pullback ρ e ≃ₗ[k] T where
  toLinearMap := projection ρ e
  invFun t := ⟨(0, t), show ρ.rTensor Ω 0 = t ⊗ₜ[k] e from Subsingleton.elim _ _⟩
  left_inv _ := Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
  right_inv _ := rfl

@[simp] theorem emptyEquiv_apply [Subsingleton Ω] (x : pullback ρ e) :
    emptyEquiv ρ e x = projection ρ e x := rfl

/-! ## Vertex splitting for an arbitrary anchor -/

/-- Forms in the kernels of both the anchor and evaluation. -/
def reduced : (ρ.ker ⊗[k] ε.ker) →ₗ[k] pullback ρ e :=
  ((TensorProduct.map ρ.ker.subtype ε.ker.subtype).prod 0).codRestrict (pullback ρ e) fun w => by
    change ρ.rTensor Ω (TensorProduct.map ρ.ker.subtype ε.ker.subtype w) = (0 : T) ⊗ₜ[k] e
    rw [LinearMap.rTensor_map, ρ.exact_subtype_ker_map.linearMap_comp_eq_zero,
      TensorProduct.map_zero_left, LinearMap.zero_apply, TensorProduct.zero_tmul]

theorem reduced_injective : Function.Injective (reduced ρ e ε) := by
  intro u v h
  apply TensorProduct.map_injective_of_flat_flat ρ.ker.subtype ε.ker.subtype
    ρ.ker.injective_subtype ε.ker.injective_subtype
  exact congrArg (fun x : pullback ρ e => x.val.1) h

@[simp] theorem evaluate_reduced (w : ρ.ker ⊗[k] ε.ker) :
    evaluate ρ e ε (reduced ρ e ε w) = 0 := by
  change TensorProduct.rid k F (ε.lTensor F (TensorProduct.map ρ.ker.subtype ε.ker.subtype w)) = 0
  rw [LinearMap.lTensor_map, ε.exact_subtype_ker_map.linearMap_comp_eq_zero,
    TensorProduct.map_zero_right, LinearMap.zero_apply, map_zero]

/-- First lift the zero-anchor component through the inclusion of `ker ρ`.
Then vanishing at the vertex lifts its parameter factor through `ker ε`. -/
theorem exact_reduced_evaluate (he : ε e = 1) :
    Function.Exact (reduced ρ e ε) (evaluate ρ e ε) := by
  intro x
  constructor
  · intro hx
    have ht : x.val.2 = 0 := by
      change projection ρ e x = 0
      rw [← anchor_evaluate ρ e ε he, hx, map_zero]
    have hz : ρ.rTensor Ω x.val.1 = 0 := by rw [condition, ht, TensorProduct.zero_tmul]
    obtain ⟨u, hu'⟩ := (homogeneousEquiv (Ω := Ω) ρ).surjective ⟨x.val.1, hz⟩
    have hu : ρ.ker.subtype.rTensor Ω u = x.val.1 := congrArg Subtype.val hu'
    have hu0 : ε.lTensor ρ.ker u = 0 := by
      apply (TensorProduct.rid k ρ.ker).injective
      rw [map_zero]
      change tensorEval ε u = 0
      apply ρ.ker.injective_subtype
      rw [tensorEval_naturality, hu, map_zero]
      exact hx
    obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact ρ.ker ε.exact_subtype_ker_map u).mp hu0
    refine ⟨w, Subtype.ext (Prod.ext ?_ ht.symm)⟩
    change TensorProduct.map ρ.ker.subtype ε.ker.subtype w = x.val.1
    rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hw, hu]
  · rintro ⟨w, rfl⟩
    exact evaluate_reduced ρ e ε w

/-- The underlying vector-space splitting of the constant-anchor cotensor. -/
def splitting (he : ε e = 1) : pullback ρ e ≃ₗ[k] F × (ρ.ker ⊗[k] ε.ker) :=
  ((exact_reduced_evaluate ρ e ε he).splitSurjectiveEquiv (reduced_injective ρ e ε)
    ⟨constant ρ e, LinearMap.ext (evaluate_constant ρ e ε he)⟩).val.trans
      (LinearEquiv.prodComm k _ _)

theorem splitting_symm_apply (he : ε e = 1) (p : F × (ρ.ker ⊗[k] ε.ker)) :
    (splitting ρ e ε he).symm p = reduced ρ e ε p.2 + constant ρ e p.1 := rfl

@[simp] theorem splitting_fst (he : ε e = 1) (x : pullback ρ e) :
    (splitting ρ e ε he x).1 = evaluate ρ e ε x := by
  obtain ⟨p, rfl⟩ := (splitting ρ e ε he).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, splitting_symm_apply, map_add, evaluate_reduced,
    evaluate_constant ρ e ε he, zero_add]

theorem splitting_snd (he : ε e = 1) (x : pullback ρ e) :
    TensorProduct.map ρ.ker.subtype ε.ker.subtype (splitting ρ e ε he x).2 =
      x.val.1 - evaluate ρ e ε x ⊗ₜ[k] e := by
  have h := (splitting ρ e ε he).symm_apply_apply x
  rw [splitting_symm_apply, splitting_fst] at h
  exact eq_sub_of_add_eq (congrArg (fun y : pullback ρ e => y.val.1) h)

end GlobalResolutions.Cotensor
