module

public import BanachK.MatrixNorm
public import KernelKZero.FiniteRankApproximation
public import KernelKZero.RankOne
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# The group `K_{ℂ,0}` of the algebra of compact operators on a Hilbert space

Let `H` be a complex Hilbert space and `h` a vector with `‖h‖ = 1`. The projection `x ↦ ⟪h, x⟫ h` is
an idempotent in the algebra `compactOperators H` of the compact operators on `H`. This file proves
the well-known fact that the group `K_{ℂ,0}` of this algebra is infinite cyclic, and that the class
of this projection is a generator (`zsmul_operatorTensor_bijective`).

The projection is a minimal idempotent, and every compact operator is a norm limit of finite sums of
operators `x ↦ ⟪g, x⟫ f` (`exists_sum_rankOne_near`). A matrix of compact operators with small norms
is quasi-regular by the Neumann series (`exists_isQuasiregular_of_norm_le`). So the theorem follows
from `zsmul_relCls_bijective`.
-/

@[expose] public section

open BanachK InnerProductSpace

namespace KernelKZero

section SmallMatrices

open scoped Matrix.Norms.Operator

/-- Let `I` be a subalgebra of a Banach algebra `A` with `x * a ∈ I` for `x ∈ I` and `a ∈ A`. For
given `n` there is a constant `δ > 0` such that an `n × n` matrix over `I` is quasi-regular if the
norms of its entries are at most `δ`. -/
theorem exists_isQuasiregular_of_norm_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (I : NonUnitalSubalgebra ℂ A) (hI : ∀ x ∈ I, ∀ a, x * a ∈ I) (n : ℕ) :
    ∃ δ > 0, ∀ S : Matrix (Fin n) (Fin n) I, (∀ k l, ‖(S k l : A)‖ ≤ δ) → IsQuasiregular S := by
  refine ⟨(n + 1 : ℝ)⁻¹, by positivity, fun S hS ↦ ?_⟩
  let F : Matrix (Fin n) (Fin n) I →ₙ+* Matrix (Fin n) (Fin n) A :=
    matrixHom (NonUnitalSubalgebraClass.subtype I : I →ₙ+* A)
  have hF : Function.Injective F := Matrix.map_injective Subtype.val_injective
  -- the matrix `1 + S` is invertible over `A`
  have h₁ : ‖F S‖ < 1 := by
    have h : ‖F S‖ ≤ n * (n + 1 : ℝ)⁻¹ := norm_le_of_row_sum_le (by positivity) fun k ↦ by
      refine (Finset.sum_le_card_nsmul _ _ _ fun l _ ↦ hS k l).trans_eq ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine h.trans_lt ?_
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    exact lt_add_one _
  have h₂ : IsUnit (1 + F S) := by
    have h := isUnit_one_sub_of_norm_lt_one (x := -F S) (by rwa [norm_neg])
    rwa [sub_neg_eq_add] at h
  obtain ⟨u, hu⟩ := h₂
  -- the inverse is `1 + S'` with a matrix `S'` over `I`
  let S' : Matrix (Fin n) (Fin n) I := Matrix.of fun k l ↦ ⟨-(F S * (u⁻¹).val) k l, by
    rw [Matrix.mul_apply]
    exact neg_mem (sum_mem fun m _ ↦ hI _ (S k m).2 _)⟩
  have h₃ : F S' = -(F S * (u⁻¹).val) := rfl
  have h₄ : F S' = (u⁻¹).val - 1 := by
    have h := u.mul_inv
    rw [hu, add_mul, one_mul] at h
    rw [h₃, ← h]
    abel
  refine isQuasiregular_iff.2 ⟨S', hF ?_, hF ?_⟩
  · have h := u.mul_inv
    rw [hu, add_mul, one_mul] at h
    rw [map_add, map_add, map_mul, map_zero, h₄, mul_sub, mul_one]
    calc (u⁻¹).val - 1 + F S + (F S * (u⁻¹).val - F S) = (u⁻¹).val + F S * (u⁻¹).val - 1 := by abel
      _ = 0 := by rw [h, sub_self]
  · have h := u.inv_mul
    rw [hu, mul_add, mul_one] at h
    rw [map_add, map_add, map_mul, map_zero, h₄, sub_mul, one_mul]
    calc F S + ((u⁻¹).val - 1) + ((u⁻¹).val * F S - F S) =
          (u⁻¹).val + (u⁻¹).val * F S - 1 := by abel
      _ = 0 := by rw [h, sub_self]

end SmallMatrices

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (H) in
/-- The algebra of the compact operators on a complex inner product space `H`. -/
def compactOperators : NonUnitalSubalgebra ℂ (H →L[ℂ] H) where
  __ := compactOperator (RingHom.id ℂ) H H
  mul_mem' {S T} hS _ := IsCompactOperator.comp_clm (f := S) hS T

theorem mem_compactOperators {S : H →L[ℂ] H} : S ∈ compactOperators H ↔ IsCompactOperator S := .rfl

/-- The operator `x ↦ ⟪g, x⟫ f`. -/
noncomputable def operatorTensor (f g : H) : compactOperators H := ⟨rankOne ℂ f g,
  (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ g)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ f)⟩

theorem coe_operatorTensor (f g : H) : (operatorTensor f g : H →L[ℂ] H) = rankOne ℂ f g := rfl

theorem operatorTensor_mul (f g f' g' : H) :
    operatorTensor f g * operatorTensor f' g' = inner ℂ g f' • operatorTensor f g' :=
  Subtype.ext (rankOne_comp_rankOne f g f' g')

theorem mul_operatorTensor (S : compactOperators H) (f g : H) :
    S * operatorTensor f g = operatorTensor (S.1 f) g := Subtype.ext (comp_rankOne f g S.1)

variable {h : H}

theorem inner_self_eq_one (hh : ‖h‖ = 1) : inner ℂ h h = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hh]
  simp

theorem isIdempotentElem_operatorTensor (hh : ‖h‖ = 1) : IsIdempotentElem (operatorTensor h h) :=
  isIdempotentElem_tensor operatorTensor_mul (inner_self_eq_one hh)

theorem isMinimalFamily_operatorTensor (hh : ‖h‖ = 1) :
    IsMinimalFamily fun _ : Unit ↦ operatorTensor h h := by
  refine isMinimalFamily_tensor operatorTensor_mul mul_operatorTensor (inner_self_eq_one hh) ?_
  have h₀ : h ≠ 0 := norm_ne_zero_iff.1 (by rw [hh]; exact one_ne_zero)
  exact fun h₁ ↦ rankOne_ne_zero h₀ h₀ (congrArg Subtype.val h₁)

variable [CompleteSpace H]

/-- Every compact operator is a norm limit of finite sums of operators `x ↦ ⟪g, x⟫ f`. -/
theorem exists_sum_rankOne_near {S : H →L[ℂ] H} (hS : IsCompactOperator S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (f g : Fin m → H), ‖S - ∑ i, rankOne ℂ (f i) (g i)‖ ≤ ε := by
  -- the image of the unit ball lies in a small neighborhood of a subspace of finite dimension
  obtain ⟨t, -, ht, hSt⟩ := (hS.isCompact_closure_image_closedBall 1).finite_cover_balls hε
  let U : Submodule ℂ H := Submodule.span ℂ t
  have hU : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ ht
  let b := stdOrthonormalBasis ℂ U
  have h₁ : ∑ i, rankOne ℂ (b i : H) (ContinuousLinearMap.adjoint S (b i)) =
      U.starProjection ∘L S := by
    rw [b.starProjection_eq_sum_rankOne]
    ext x
    simp [ContinuousLinearMap.adjoint_inner_left]
  refine ⟨_, fun i ↦ b i, fun i ↦ ContinuousLinearMap.adjoint S (b i), ?_⟩
  rw [h₁]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hε.le fun x hx ↦ ?_
  have h₂ : S x ∈ closure (S '' Metric.closedBall 0 1) :=
    subset_closure ⟨x, by rw [mem_closedBall_zero_iff, hx], rfl⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hSt h₂)
  change ‖S x - U.starProjection (S x)‖ ≤ ε
  rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
  exact (Metric.infDist_le_dist_of_mem (Submodule.subset_span hy)).trans (Metric.mem_ball.1 hxy).le

/-- Every square matrix of compact operators is the sum of a quasi-regular matrix and a matrix whose
entries belong to the linear span of the products `x * p * y`, where `p` is the projection to the
line spanned by `h`. -/
theorem hasFiniteRankApproximation_compactOperators (hh : ‖h‖ = 1) :
    HasFiniteRankApproximation fun _ : Unit ↦ operatorTensor h h := by
  intro n S
  obtain ⟨δ, hδ, hq⟩ := exists_isQuasiregular_of_norm_le (compactOperators H)
    (fun S hS T ↦ IsCompactOperator.comp_clm (f := S) hS T) n
  choose m f g hfg using fun k l ↦ exists_sum_rankOne_near (mem_compactOperators.1 (S k l).2) hδ
  refine ⟨Matrix.of fun k l ↦ ∑ i, operatorTensor (f k l i) (g k l i), fun k l ↦
    sum_mem fun i _ ↦ tensor_mem_finiteRank operatorTensor_mul (inner_self_eq_one hh) _ _,
    hq _ fun k l ↦ ?_⟩
  refine le_trans (le_of_eq ?_) (hfg k l)
  have h₁ : ((∑ i, operatorTensor (f k l i) (g k l i) : compactOperators H) : H →L[ℂ] H) =
      ∑ i, rankOne ℂ (f k l i) (g k l i) :=
    map_sum (NonUnitalSubalgebraClass.subtype (compactOperators H)) _ _
  exact congrArg (fun z ↦ ‖(S k l).1 - z‖) h₁

/-- **The group `K₀` of the compact operators.** Let `h` be a vector of norm `1` in a complex
Hilbert space `H`. The group `K_{ℂ,0}` of the algebra of the compact operators on `H` is infinite
cyclic, and the class of the projection `x ↦ ⟪h, x⟫ h` is a generator. -/
theorem zsmul_operatorTensor_bijective (hh : ‖h‖ = 1) : Function.Bijective fun n : ℤ ↦
    n • relCls (operatorTensor h h) (isIdempotentElem_operatorTensor hh) :=
  zsmul_relCls_bijective (isMinimalFamily_operatorTensor hh)
    (hasFiniteRankApproximation_compactOperators hh)

end KernelKZero
