module

public import HUnital.RapidMatrices
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Rapidly decreasing matrices as compact operators

Every matrix `b` in the algebra `𝒮` of rapidly decreasing matrices defines a bounded operator on the
Hilbert space `ℓ²(ℕ)` with `(b x) i = ∑ k, b i k * x k` (`rapidMatrices.toOperator_apply`). This
operator is compact (`rapidMatrices.isCompactOperator_toOperator`). The map from `𝒮` to the bounded
operators is an injective homomorphism of algebras with involution (`rapidMatrices.operatorHom`,
`rapidMatrices.operatorHom_injective`). In particular the product of matrices is the composition of
operators. This is the part of Lemma 4.1 of the paper *Negative algebraic K-theory of smooth kernel
algebras*, label `lem:rapid-matrix-algebra`, on operators.

The operator is the sum of the absolutely convergent series `∑ b i k • E i k`, where `E i k` is the
operator of rank one with `E i k x = x k • e i` and `e i` is the vector with index `i` of the
standard basis.
-/

@[expose] public section

open InnerProductSpace Set
open scoped ComplexConjugate lp

namespace HUnital

namespace rapidMatrices

variable (b c : rapidMatrices)

/-- The vector with index `i` of the standard basis of `ℓ²(ℕ)`. -/
noncomputable def basisVector (i : ℕ) : ℓ²(ℕ, ℂ) := lp.single 2 i 1

theorem norm_basisVector (i : ℕ) : ‖basisVector i‖ = 1 := by
  rw [basisVector, lp.norm_single two_pos, norm_one]

theorem inner_basisVector (i : ℕ) (x : ℓ²(ℕ, ℂ)) : inner ℂ (basisVector i) x = x i := by
  rw [basisVector, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]

theorem basisVector_apply (i j : ℕ) : basisVector i j = if j = i then 1 else 0 := by
  rw [basisVector, lp.single_apply, Pi.single_apply]

theorem norm_le_weight (i k : ℕ) : ‖b.1 i k‖ ≤
    rapidSeminorm 4 b.1 * (((1 + i : ℝ) ^ 2)⁻¹ * ((1 + k : ℝ) ^ 2)⁻¹) := by
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, mul_assoc]
  have h := weight_mul_norm_le b i k 2 2
  rwa [show ((2 : ℕ) : ℝ) + (2 : ℕ) = 4 by norm_num] at h

theorem summable_toOperator : Summable fun p : ℕ × ℕ ↦
    b.1 p.1 p.2 • rankOne ℂ (basisVector p.1) (basisVector p.2) := by
  refine .of_norm_bounded ((summable_weight.mul_of_nonneg summable_weight (fun k ↦ by positivity)
    fun k ↦ by positivity).mul_left (rapidSeminorm 4 b.1)) fun p ↦ ?_
  rw [norm_smul, norm_rankOne, norm_basisVector, norm_basisVector, mul_one, mul_one]
  exact norm_le_weight b p.1 p.2

/-- The bounded operator on `ℓ²(ℕ)` with the matrix `b`. -/
noncomputable def toOperator : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  ∑' p : ℕ × ℕ, b.1 p.1 p.2 • rankOne ℂ (basisVector p.1) (basisVector p.2)

/-- The operator acts by the product of the matrix with a vector. -/
theorem toOperator_apply (x : ℓ²(ℕ, ℂ)) (i : ℕ) : toOperator b x i = ∑' k, b.1 i k * x k := by
  let Φ : (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) →L[ℂ] ℂ :=
    (innerSL ℂ (basisVector i)).comp (ContinuousLinearMap.apply ℂ ℓ²(ℕ, ℂ) x)
  have h (p : ℕ × ℕ) : Φ (b.1 p.1 p.2 • rankOne ℂ (basisVector p.1) (basisVector p.2)) =
      b.1 p.1 p.2 * (x p.2 * if i = p.1 then 1 else 0) := by
    rw [map_smul, smul_eq_mul]
    congr 1
    change inner ℂ (basisVector i) (inner ℂ (basisVector p.2) x • basisVector p.1) = _
    rw [inner_smul_right, inner_basisVector, inner_basisVector, basisVector_apply]
  calc toOperator b x i = Φ (toOperator b) := (inner_basisVector i _).symm
    _ = ∑' p : ℕ × ℕ, b.1 p.1 p.2 * (x p.2 * if i = p.1 then 1 else 0) :=
      (Φ.map_tsum (summable_toOperator b)).trans (tsum_congr h)
    _ = ∑' k, b.1 i k * (x k * if i = i then 1 else 0) := by
      refine ((Prod.mk_right_injective i).tsum_eq fun p hp ↦ ⟨p.2, ?_⟩).symm
      by_contra hp'
      refine hp ?_
      have hip : i ≠ p.1 := fun h ↦ hp' (Prod.ext h rfl)
      change b.1 p.1 p.2 * (x p.2 * if i = p.1 then 1 else 0) = 0
      rw [ite_eq_right hip, mul_zero, mul_zero]
    _ = ∑' k, b.1 i k * x k := by simp

/-- The operators of the matrices in `𝒮` are compact. -/
theorem isCompactOperator_toOperator : IsCompactOperator (toOperator b) := by
  have h : toOperator b ∈ compactOperator (RingHom.id ℂ) ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ) :=
    tsum_mem isClosed_setOfPred_isCompactOperator fun p ↦ Submodule.smul_mem _ _
      ((isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (basisVector p.2))).clm_comp
        (ContinuousLinearMap.toSpanSingleton ℂ (basisVector p.1)))
  exact h

/-- The product of matrices is the composition of operators. -/
theorem toOperator_mul : toOperator (b * c) = toOperator b * toOperator c := by
  refine ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun i ↦ ?_)
  change toOperator (b * c) x i = toOperator b (toOperator c x) i
  simp only [toOperator_apply, mul_apply, ← tsum_mul_right, ← tsum_mul_left, ← mul_assoc]
  refine Summable.tsum_comm (.of_norm_bounded ((summable_weight.mul_of_nonneg summable_weight
    (fun k ↦ by positivity) fun k ↦ by positivity).mul_left
      (rapidSeminorm 2 b.1 * rapidSeminorm 2 c.1 * ‖x‖)) fun p ↦ ?_)
  have h₁ := norm_le_right b i p.1
  have h₂ := norm_le_right c p.1 p.2
  have h₃ := lp.norm_apply_le_norm two_ne_zero x p.2
  have h₄ := seminorm_nonneg b 2
  have h₅ := seminorm_nonneg c 2
  calc ‖b.1 i p.1 * c.1 p.1 p.2 * x p.2‖ = ‖b.1 i p.1‖ * ‖c.1 p.1 p.2‖ * ‖x p.2‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ rapidSeminorm 2 b.1 * ((1 + p.1 : ℝ) ^ 2)⁻¹ *
        (rapidSeminorm 2 c.1 * ((1 + p.2 : ℝ) ^ 2)⁻¹) * ‖x‖ := by gcongr
    _ = _ := by ring

/-- The operator of the adjoint matrix is the adjoint operator. -/
theorem toOperator_star : toOperator (star b) = star (toOperator b) := by
  rw [toOperator, toOperator, tsum_star, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  rw [star_smul, ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne]
  rfl

theorem toOperator_basisVector_apply (i k : ℕ) : toOperator b (basisVector k) i = b.1 i k := by
  rw [toOperator_apply, tsum_eq_single k fun l hl ↦ by
    rw [basisVector_apply, ite_eq_right hl, mul_zero], basisVector_apply, ite_eq_left rfl, mul_one]

/-- The homomorphism `b ↦ toOperator b` of algebras with involution from `𝒮` to the bounded
operators on `ℓ²(ℕ)`. -/
noncomputable def operatorHom : rapidMatrices →⋆ₙₐ[ℂ] (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) where
  toFun := toOperator
  map_smul' z b := by
    refine ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun i ↦ ?_)
    change toOperator (z • b) x i = z * toOperator b x i
    rw [toOperator_apply, toOperator_apply, ← tsum_mul_left]
    exact tsum_congr fun k ↦ mul_assoc z (b.1 i k) (x k)
  map_zero' := by
    refine ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun i ↦ ?_)
    rw [toOperator_apply]
    exact (tsum_congr fun k ↦ zero_mul (x k)).trans tsum_zero
  map_add' b c := by
    rw [toOperator, toOperator, toOperator,
      ← (summable_toOperator b).tsum_add (summable_toOperator c)]
    exact tsum_congr fun p ↦ add_smul (b.1 p.1 p.2) (c.1 p.1 p.2) _
  map_mul' := toOperator_mul
  map_star' := toOperator_star

theorem operatorHom_apply : operatorHom b = toOperator b := rfl

theorem operatorHom_injective : Function.Injective operatorHom := fun b c h ↦
  Subtype.ext (funext₂ fun i k ↦ by
    rw [← toOperator_basisVector_apply b, ← toOperator_basisVector_apply c]
    exact congrArg (fun T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) ↦ T (basisVector k) i) h)

end rapidMatrices

end HUnital
