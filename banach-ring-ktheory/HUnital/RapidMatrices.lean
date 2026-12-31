module

public import HUnital.FlatIdeals
public import HUnital.Insertion
public import HUnital.RapidSequence
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The algebra of rapidly decreasing matrices is H-unital

Let `𝒮` be the space of the complex matrices `b = (b i j)` with `i, j ≥ 0` for which the seminorms
`q_r(b) = sup (1 + i + j) ^ r * |b i j|` are finite for all `r ≥ 0`, here `rapidMatrices`. The
matrix product is absolutely convergent on `𝒮` and satisfies
`q_r(b * c) ≤ C * q_{r+2}(b) * q_{r+2}(c)` for every real number `r ≥ 0`
(`rapidMatrices.rapidSeminorm_mul_le`), and `𝒮` is a complex algebra without unit, with the adjoint
matrix as involution (`rapidMatrices.mul_apply`, `rapidMatrices.star_apply`).

The algebra `𝒮` is H-unital over every subfield of `ℂ` (`isHUnital_rapidMatrices`). Indeed, by
`exists_rapid_divisor`, finitely many elements of `𝒮` have a common left factor, a diagonal matrix
with positive rapidly decreasing entries. For an algebra `A` with unit, finitely many elements of
`𝒮 ⊗[ℂ] A` are sums of pure tensors, and if `D` is a common left factor of the elements of `𝒮` which
occur there, then `D ⊗ 1` is a common left factor of the given elements. So `𝒮 ⊗[ℂ] A` is H-unital
(`isHUnital_rapidMatrices_tensorProduct`), in particular the algebra of polynomials and Laurent
polynomials with coefficients in `𝒮` (`isHUnital_rapidMatrices_polynomial`).

This file contains Lemma 4.2 of the paper *Negative algebraic K-theory of smooth kernel algebras*,
label `lem:rapid-hunital`, and the part of Lemma 4.1, label `lem:rapid-matrix-algebra`, on the
product and the involution. The part on operators is in `HUnital.RapidOperators`.
-/

@[expose] public section

open Asymptotics Filter Set Topology
open scoped ComplexConjugate TensorProduct

namespace HUnital

/-- The number `q_r(b) = sup (1 + i + j) ^ r * |b i j|` for a matrix `b` and a real number `r`. This
is a seminorm on `rapidMatrices`. If the supremum is infinite, then the value is `0` by convention.
-/
noncomputable def rapidSeminorm (r : ℝ) (b : Matrix ℕ ℕ ℂ) : ℝ :=
  ⨆ p : ℕ × ℕ, (1 + p.1 + p.2 : ℝ) ^ r * ‖b p.1 p.2‖

theorem one_le_weight (i j : ℕ) : (1 : ℝ) ≤ 1 + i + j := by
  have h₁ : (0 : ℝ) ≤ i := i.cast_nonneg
  have h₂ : (0 : ℝ) ≤ j := j.cast_nonneg
  linarith

theorem weight_nonneg (r : ℝ) (i j : ℕ) : 0 ≤ (1 + i + j : ℝ) ^ r :=
  Real.rpow_nonneg (zero_le_one.trans (one_le_weight i j)) r

/-- The space `𝒮` of the matrices for which the numbers `(1 + i + j) ^ r * |b i j|` are bounded for
every real number `r`. It suffices to consider natural numbers `r`, see `mem_rapidMatrices_iff`. -/
def rapidMatrices : Submodule ℂ (Matrix ℕ ℕ ℂ) where
  carrier := {b | ∀ r : ℝ, BddAbove (range fun p : ℕ × ℕ ↦ (1 + p.1 + p.2 : ℝ) ^ r * ‖b p.1 p.2‖)}
  add_mem' {b c} hb hc r := by
    obtain ⟨B, hB⟩ := hb r
    obtain ⟨C, hC⟩ := hc r
    refine ⟨B + C, ?_⟩
    rintro _ ⟨p, rfl⟩
    calc (1 + p.1 + p.2 : ℝ) ^ r * ‖b p.1 p.2 + c p.1 p.2‖
        ≤ (1 + p.1 + p.2 : ℝ) ^ r * (‖b p.1 p.2‖ + ‖c p.1 p.2‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_nonneg r p.1 p.2)
      _ = (1 + p.1 + p.2 : ℝ) ^ r * ‖b p.1 p.2‖ + (1 + p.1 + p.2 : ℝ) ^ r * ‖c p.1 p.2‖ :=
          mul_add ..
      _ ≤ B + C := add_le_add (hB ⟨p, rfl⟩) (hC ⟨p, rfl⟩)
  zero_mem' r := ⟨0, by rintro _ ⟨p, rfl⟩; simp⟩
  smul_mem' z b hb r := by
    obtain ⟨B, hB⟩ := hb r
    refine ⟨‖z‖ * B, ?_⟩
    rintro _ ⟨p, rfl⟩
    calc (1 + p.1 + p.2 : ℝ) ^ r * ‖z • b p.1 p.2‖
        = ‖z‖ * ((1 + p.1 + p.2 : ℝ) ^ r * ‖b p.1 p.2‖) := by rw [norm_smul]; ring
      _ ≤ ‖z‖ * B := mul_le_mul_of_nonneg_left (hB ⟨p, rfl⟩) (norm_nonneg z)

/-- A matrix belongs to `𝒮` if and only if `(1 + i + j) ^ r * |b i j|` is bounded for every natural
number `r`. -/
theorem mem_rapidMatrices_iff {b : Matrix ℕ ℕ ℂ} : b ∈ rapidMatrices ↔
    ∀ r : ℕ, ∃ c, ∀ i j : ℕ, (1 + i + j : ℝ) ^ r * ‖b i j‖ ≤ c := by
  refine ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h r
    exact ⟨c, fun i j ↦ by simpa only [Real.rpow_natCast] using hc ⟨(i, j), rfl⟩⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge r
    obtain ⟨c, hc⟩ := h n
    refine ⟨c, ?_⟩
    rintro _ ⟨p, rfl⟩
    refine le_trans ?_ (hc p.1 p.2)
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_weight p.1 p.2) hn)
      (norm_nonneg _)

namespace rapidMatrices

variable (b c d : rapidMatrices) {r : ℝ} (i j k : ℕ)

theorem le_seminorm (r : ℝ) : (1 + i + j : ℝ) ^ r * ‖b.1 i j‖ ≤ rapidSeminorm r b.1 :=
  le_ciSup (f := fun p : ℕ × ℕ ↦ (1 + p.1 + p.2 : ℝ) ^ r * ‖b.1 p.1 p.2‖) (b.2 r) (i, j)

theorem seminorm_nonneg (r : ℝ) : 0 ≤ rapidSeminorm r b.1 :=
  (mul_nonneg (weight_nonneg r 0 0) (norm_nonneg _)).trans (le_seminorm b 0 0 r)

theorem norm_le : ‖b.1 i j‖ ≤ rapidSeminorm 0 b.1 := by
  simpa only [Real.rpow_zero, one_mul] using le_seminorm b i j 0

/-- Decay in the first index, uniformly in the second one, with a weight for the second one. -/
theorem weight_mul_norm_le (p q : ℕ) :
    (1 + i : ℝ) ^ p * ((1 + j : ℝ) ^ q * ‖b.1 i j‖) ≤ rapidSeminorm (p + q) b.1 := by
  refine le_trans ?_ (le_seminorm b i j (p + q))
  have hi : (0 : ℝ) ≤ i := i.cast_nonneg
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  rw [Real.rpow_add (by positivity), Real.rpow_natCast, Real.rpow_natCast, mul_assoc]
  gcongr ?_ ^ p * (?_ ^ q * _) <;> linarith

theorem norm_le_left : ‖b.1 i j‖ ≤ rapidSeminorm 2 b.1 * ((1 + i : ℝ) ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  simpa only [pow_zero, one_mul, Nat.cast_ofNat, Nat.cast_zero, add_zero] using
    weight_mul_norm_le b i j 2 0

theorem norm_le_right : ‖b.1 i j‖ ≤ rapidSeminorm 2 b.1 * ((1 + j : ℝ) ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  simpa only [pow_zero, one_mul, Nat.cast_ofNat, Nat.cast_zero, zero_add] using
    weight_mul_norm_le b i j 0 2

/-- The series `∑ 1 / (1 + k) ^ 2` which bounds the matrix products. -/
theorem summable_weight : Summable fun k : ℕ ↦ ((1 + k : ℝ) ^ 2)⁻¹ := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  refine h.congr fun k ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, add_comm]

theorem mul_le_weight (hr : 0 ≤ r) : (1 + i + j : ℝ) ^ r * ‖b.1 i k * c.1 k j‖ ≤
    rapidSeminorm (r + 2) b.1 * rapidSeminorm (r + 2) c.1 * ((1 + k : ℝ) ^ 2)⁻¹ := by
  have hi : (0 : ℝ) ≤ i := i.cast_nonneg
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have h₁ : (1 + i + k : ℝ) ^ r * ‖b.1 i k‖ ≤ rapidSeminorm (r + 2) b.1 * ((1 + k : ℝ) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (le_seminorm b i k (r + 2))
    rw [Real.rpow_add (by positivity), Real.rpow_two, mul_right_comm]
    gcongr _ * ?_ ^ 2 * _
    linarith
  have h₂ : (1 + k + j : ℝ) ^ r * ‖c.1 k j‖ ≤ rapidSeminorm (r + 2) c.1 := by
    refine le_trans ?_ (le_seminorm c k j (r + 2))
    gcongr
    · exact one_le_weight k j
    · linarith
  have h₃ : (1 + i + j : ℝ) ≤ (1 + i + k) * (1 + k + j) := by nlinarith [mul_nonneg hi hj]
  calc (1 + i + j : ℝ) ^ r * ‖b.1 i k * c.1 k j‖
      ≤ ((1 + i + k) * (1 + k + j) : ℝ) ^ r * ‖b.1 i k * c.1 k j‖ := by gcongr
    _ = (1 + i + k : ℝ) ^ r * ‖b.1 i k‖ * ((1 + k + j : ℝ) ^ r * ‖c.1 k j‖) := by
      rw [Real.mul_rpow (by positivity) (by positivity), norm_mul]; ring
    _ ≤ rapidSeminorm (r + 2) b.1 * ((1 + k : ℝ) ^ 2)⁻¹ * rapidSeminorm (r + 2) c.1 := by
      gcongr
      exact mul_nonneg (seminorm_nonneg b _) (by positivity)
    _ = _ := by ring

/-- The matrix product is absolutely convergent. -/
theorem summable_mul : Summable fun k ↦ b.1 i k * c.1 k j :=
  .of_norm_bounded (summable_weight.mul_left _) fun k ↦ by
    simpa only [Real.rpow_zero, one_mul] using mul_le_weight b c i j k le_rfl

theorem weight_mul_norm_tsum_le (hr : 0 ≤ r) : (1 + i + j : ℝ) ^ r * ‖∑' k, b.1 i k * c.1 k j‖ ≤
    (∑' k : ℕ, ((1 + k : ℝ) ^ 2)⁻¹) * rapidSeminorm (r + 2) b.1 * rapidSeminorm (r + 2) c.1 := by
  have h : (0 : ℝ) < (1 + i + j : ℝ) ^ r :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_weight i j)) r
  have h₁ := tsum_of_norm_bounded (summable_weight.hasSum.mul_left
    (((1 + i + j : ℝ) ^ r)⁻¹ * (rapidSeminorm (r + 2) b.1 * rapidSeminorm (r + 2) c.1)))
    (f := fun k ↦ b.1 i k * c.1 k j) fun k ↦ by
      rw [mul_assoc, le_inv_mul_iff₀ h]
      exact mul_le_weight b c i j k hr
  rw [mul_assoc, le_inv_mul_iff₀ h] at h₁
  exact h₁.trans_eq (by ring)

noncomputable instance : Mul rapidMatrices where
  mul b c := ⟨fun i j ↦ ∑' k, b.1 i k * c.1 k j, mem_rapidMatrices_iff.2 fun r ↦ ⟨_, fun i j ↦
    (Real.rpow_natCast _ r).symm ▸ weight_mul_norm_tsum_le b c i j r.cast_nonneg⟩⟩

theorem mul_apply : (b * c).1 i j = ∑' k, b.1 i k * c.1 k j := rfl

/-- **Lemma 4.1**, the estimate for the seminorms of a product, for every real number `r ≥ 0`. -/
theorem rapidSeminorm_mul_le (hr : 0 ≤ r) : rapidSeminorm r (b * c).1 ≤
    (∑' k : ℕ, ((1 + k : ℝ) ^ 2)⁻¹) * rapidSeminorm (r + 2) b.1 * rapidSeminorm (r + 2) c.1 :=
  ciSup_le fun p ↦ weight_mul_norm_tsum_le b c p.1 p.2 hr

theorem summable_mul_mul : Summable fun p : ℕ × ℕ ↦ b.1 i p.1 * c.1 p.1 p.2 * d.1 p.2 j := by
  refine .of_norm_bounded ((summable_weight.mul_of_nonneg summable_weight (fun k ↦ by positivity)
    fun k ↦ by positivity).mul_left
      (rapidSeminorm 2 b.1 * rapidSeminorm 0 c.1 * rapidSeminorm 2 d.1)) fun p ↦ ?_
  have h₁ := norm_le_right b i p.1
  have h₂ := norm_le_left d p.2 j
  have h₃ := norm_le c p.1 p.2
  have h₄ := seminorm_nonneg b 2
  have h₅ := seminorm_nonneg c 0
  calc ‖b.1 i p.1 * c.1 p.1 p.2 * d.1 p.2 j‖ = ‖b.1 i p.1‖ * ‖c.1 p.1 p.2‖ * ‖d.1 p.2 j‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ rapidSeminorm 2 b.1 * ((1 + p.1 : ℝ) ^ 2)⁻¹ * rapidSeminorm 0 c.1 *
        (rapidSeminorm 2 d.1 * ((1 + p.2 : ℝ) ^ 2)⁻¹) := by gcongr
    _ = _ := by ring

noncomputable instance : NonUnitalRing rapidMatrices :=
  { (inferInstance : AddCommGroup rapidMatrices), (inferInstance : Mul rapidMatrices) with
    left_distrib b c d := Subtype.ext <| funext₂ fun i j ↦ by
      change ∑' k, b.1 i k * (c.1 k j + d.1 k j) = ∑' k, b.1 i k * c.1 k j + ∑' k, b.1 i k * d.1 k j
      simp only [mul_add]
      exact (summable_mul b c i j).tsum_add (summable_mul b d i j)
    right_distrib b c d := Subtype.ext <| funext₂ fun i j ↦ by
      change ∑' k, (b.1 i k + c.1 i k) * d.1 k j = ∑' k, b.1 i k * d.1 k j + ∑' k, c.1 i k * d.1 k j
      simp only [add_mul]
      exact (summable_mul b d i j).tsum_add (summable_mul c d i j)
    zero_mul b := Subtype.ext <| funext₂ fun i j ↦ by
      change ∑' k, 0 * b.1 k j = 0
      simp only [zero_mul, tsum_zero]
    mul_zero b := Subtype.ext <| funext₂ fun i j ↦ by
      change ∑' k, b.1 i k * 0 = 0
      simp only [mul_zero, tsum_zero]
    mul_assoc b c d := Subtype.ext <| funext₂ fun i j ↦ by
      change ∑' k, (∑' l, b.1 i l * c.1 l k) * d.1 k j = ∑' l, b.1 i l * ∑' k, c.1 l k * d.1 k j
      simp only [← tsum_mul_right, ← tsum_mul_left, ← mul_assoc]
      exact (summable_mul_mul b c d i j).tsum_comm }

section Scalars

variable {k : Type*} [CommRing k] [Algebra k ℂ]

instance : IsScalarTower k rapidMatrices rapidMatrices := ⟨fun z b c ↦ Subtype.ext <|
  funext₂ fun i j ↦ by
    change ∑' k, (z • b.1 i k) * c.1 k j = z • ∑' k, b.1 i k * c.1 k j
    simp only [Algebra.smul_def, mul_assoc, tsum_mul_left]⟩

instance : SMulCommClass k rapidMatrices rapidMatrices := ⟨fun z b c ↦ Subtype.ext <|
  funext₂ fun i j ↦ by
    change z • ∑' k, b.1 i k * c.1 k j = ∑' k, b.1 i k * (z • c.1 k j)
    simp only [Algebra.smul_def, mul_left_comm _ (algebraMap k ℂ z), tsum_mul_left]⟩

end Scalars

/-- The adjoint matrix defines an involution of the algebra `𝒮`. -/
noncomputable instance : StarRing rapidMatrices where
  star b := ⟨fun i j ↦ conj (b.1 j i), mem_rapidMatrices_iff.2 fun r ↦ ⟨rapidSeminorm r b.1,
    fun i j ↦ by
      rw [← Real.rpow_natCast, RCLike.norm_conj, add_right_comm]
      exact le_seminorm b j i r⟩⟩
  star_involutive b := Subtype.ext <| funext₂ fun i j ↦ Complex.conj_conj (b.1 i j)
  star_mul b c := Subtype.ext <| funext₂ fun i j ↦ by
    change conj (∑' k, b.1 j k * c.1 k i) = ∑' k, conj (c.1 k i) * conj (b.1 j k)
    rw [Complex.conj_tsum]
    exact tsum_congr fun k ↦ by rw [map_mul, mul_comm]
  star_add b c := Subtype.ext <| funext₂ fun i j ↦ map_add (starRingEnd ℂ) (b.1 j i) (c.1 j i)

theorem star_apply : (star b).1 i j = conj (b.1 j i) := rfl

instance : StarModule ℂ rapidMatrices :=
  ⟨fun z b ↦ Subtype.ext <| funext₂ fun i j ↦ map_mul (starRingEnd ℂ) z (b.1 j i)⟩

/-- Finitely many elements of `𝒮` have a common left factor `D` in `𝒮` such that the multiplication
by `D` is injective. In the proof `D` is a diagonal matrix with positive diagonal entries. -/
theorem exists_leftFactor (s : Finset rapidMatrices) : ∃ D : rapidMatrices,
    (∀ y, D * y = 0 → y = 0) ∧ ∀ d ∈ s, ∃ y, D * y = d := by
  let t (i : ℕ) : ℝ := (1 + i : ℝ)⁻¹
  have ht₀ (i : ℕ) : 0 < t i := by positivity
  have ht₁ (i : ℕ) : t i ≤ 1 := inv_le_one_of_one_le₀ (by linarith [i.cast_nonneg (α := ℝ)])
  have ht : Tendsto t atTop (𝓝 0) := by
    refine tendsto_one_div_add_atTop_nhds_zero_nat.congr fun i ↦ ?_
    rw [one_div, add_comm]
  -- the row profiles
  let a (p : s × ℕ) (i : ℕ) : ℝ := ⨆ j : ℕ, (1 + j : ℝ) ^ p.2 * ‖p.1.1.1 i j‖
  have ha₀ (p : s × ℕ) (i : ℕ) : 0 ≤ a p i := Real.iSup_nonneg fun j ↦ by positivity
  have ha₁ (p : s × ℕ) (i R j : ℕ) :
      (1 + j : ℝ) ^ p.2 * ‖p.1.1.1 i j‖ ≤ rapidSeminorm (R + p.2) p.1.1.1 * t i ^ R := by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact weight_mul_norm_le p.1.1 i j R p.2
  have ha (p : s × ℕ) (R : ℕ) : a p =O[atTop] fun i ↦ t i ^ R := by
    refine .of_bound (rapidSeminorm (R + p.2) p.1.1.1) (.of_forall fun i ↦ ?_)
    rw [Real.norm_of_nonneg (ha₀ p i), Real.norm_of_nonneg (pow_nonneg (ht₀ i).le R)]
    exact Real.iSup_le (ha₁ p i R) (mul_nonneg (seminorm_nonneg _ _) (pow_nonneg (ht₀ i).le R))
  have ha₂ (p : s × ℕ) (i j : ℕ) : (1 + j : ℝ) ^ p.2 * ‖p.1.1.1 i j‖ ≤ a p i :=
    le_ciSup (f := fun j : ℕ ↦ (1 + j : ℝ) ^ p.2 * ‖p.1.1.1 i j‖)
      ⟨_, by rintro _ ⟨j, rfl⟩; exact ha₁ p i 0 j⟩ j
  obtain ⟨ε, hε₀, -, hε, hεa⟩ := exists_rapid_divisor ht₀ ht₁ ht ha
  -- the sequence `ε` is rapidly decreasing
  have hε₁ (r : ℕ) : ∃ C, ∀ i : ℕ, (1 + i : ℝ) ^ r * ε i ≤ C := by
    obtain ⟨C, hC⟩ := (isBigO_nat_atTop_iff fun i h ↦ absurd h (pow_ne_zero r (ht₀ i).ne')).1 (hε r)
    refine ⟨C, fun i ↦ ?_⟩
    have h := hC i
    rw [Real.norm_of_nonneg (hε₀ i).le, Real.norm_of_nonneg (pow_nonneg (ht₀ i).le r), inv_pow,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h
    rwa [mul_comm]
  have hweight (i j : ℕ) : (1 + i + j : ℝ) ≤ (1 + i) * (1 + j) := by
    nlinarith [mul_nonneg (i.cast_nonneg (α := ℝ)) (j.cast_nonneg (α := ℝ))]
  let D : rapidMatrices := ⟨fun i j ↦ if i = j then (ε i : ℂ) else 0,
    mem_rapidMatrices_iff.2 fun r ↦ by
      obtain ⟨C, hC⟩ := hε₁ (r + r)
      have hC₀ : 0 ≤ C := (mul_nonneg (by positivity) (hε₀ 0).le).trans (hC 0)
      refine ⟨C, fun i j ↦ ?_⟩
      split_ifs with hij
      · subst hij
        rw [Complex.norm_real, Real.norm_of_nonneg (hε₀ i).le]
        refine le_trans ?_ (hC i)
        rw [pow_add, ← mul_pow]
        have := (hε₀ i).le
        gcongr
        exact hweight i i
      · rwa [norm_zero, mul_zero]⟩
  have hD (y : rapidMatrices) (i j : ℕ) : (D * y).1 i j = ε i * y.1 i j := by
    refine (tsum_eq_single i fun k hk ↦ ?_).trans ?_
    · change (if i = k then (ε i : ℂ) else 0) * y.1 k j = 0
      rw [ite_eq_right (Ne.symm hk), zero_mul]
    · change (if i = i then (ε i : ℂ) else 0) * y.1 i j = ε i * y.1 i j
      rw [ite_eq_left rfl]
  have hεC (i : ℕ) : (ε i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hε₀ i).ne'
  refine ⟨D, fun y hy ↦ Subtype.ext (funext₂ fun i j ↦ ?_), fun b hb ↦
    ⟨⟨fun i j ↦ (ε i : ℂ)⁻¹ * b.1 i j, mem_rapidMatrices_iff.2 fun r ↦ ?_⟩,
      Subtype.ext (funext₂ fun i j ↦ ?_)⟩⟩
  · have h : (ε i : ℂ) * y.1 i j = 0 := by rw [← hD, hy]; rfl
    exact (mul_eq_zero.1 h).resolve_left (hεC i)
  · -- the quotient of a row profile by `ε` is rapidly decreasing
    obtain ⟨C, hC⟩ := hε₁ r
    obtain ⟨C', hC'⟩ := (isBigO_nat_atTop_iff fun i h ↦ absurd h (pow_ne_zero 2 (hε₀ i).ne')).1
      (hεa (⟨b, hb⟩, r) 2)
    refine ⟨|C'| * C, fun i j ↦ ?_⟩
    have h₁ : (1 + j : ℝ) ^ r * ‖b.1 i j‖ ≤ |C'| * ε i ^ 2 := by
      refine (ha₂ (⟨b, hb⟩, r) i j).trans ((le_abs_self _).trans ((hC' i).trans ?_))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    have h₂ := hε₀ i
    calc (1 + i + j : ℝ) ^ r * ‖(ε i : ℂ)⁻¹ * b.1 i j‖
        ≤ ((1 + i) * (1 + j) : ℝ) ^ r * ‖(ε i : ℂ)⁻¹ * b.1 i j‖ := by gcongr; exact hweight i j
      _ = (1 + i : ℝ) ^ r * (ε i)⁻¹ * ((1 + j : ℝ) ^ r * ‖b.1 i j‖) := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h₂.le, mul_pow]; ring
      _ ≤ (1 + i : ℝ) ^ r * (ε i)⁻¹ * (|C'| * ε i ^ 2) := by gcongr
      _ = |C'| * ((1 + i : ℝ) ^ r * ε i) := by field_simp
      _ ≤ |C'| * C := by gcongr; exact hC i
  · rw [hD]
    exact mul_inv_cancel_left₀ (hεC i) _

end rapidMatrices

/-- **Lemma 4.2**, first part: the algebra `𝒮` of rapidly decreasing matrices is H-unital over every
field `k ⊆ ℂ`, for example over `ℚ`. -/
theorem isHUnital_rapidMatrices {k : Type*} [Field k] [Algebra k ℂ] : IsHUnital k rapidMatrices :=
  isHUnital_of_leftFactor rapidMatrices.exists_leftFactor

/-- If finite subsets of `D` have common left factors with injective multiplication, then so do
finite subsets of `D ⊗[K] A` for every algebra `A` with unit. -/
theorem exists_leftFactor_tensorProduct {K D A : Type*} [Field K] [NonUnitalRing D] [Module K D]
    [IsScalarTower K D D] [SMulCommClass K D D] [Ring A] [Algebra K A]
    (h : ∀ s : Finset D, ∃ x : D, (∀ y, x * y = 0 → y = 0) ∧ ∀ d ∈ s, ∃ y, x * y = d)
    (s : Finset (D ⊗[K] A)) :
    ∃ x : D ⊗[K] A, (∀ y, x * y = 0 → y = 0) ∧ ∀ d ∈ s, ∃ y, x * y = d := by
  classical
  choose S hS using fun z : D ⊗[K] A ↦ TensorProduct.exists_finset z
  obtain ⟨x, hx, hs⟩ := h (s.biUnion fun z ↦ (S z).image Prod.fst)
  have hmul (y : D ⊗[K] A) : (x ⊗ₜ[K] (1 : A)) * y = (LinearMap.mulLeft K x).rTensor A y := by
    induction y with
    | tmul d a => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl
    | add y z hy hz => rw [mul_add, hy, hz, map_add]
  refine ⟨x ⊗ₜ 1, fun y hy ↦ ?_, fun z hz ↦ ?_⟩
  · have h₁ : Function.Injective ((LinearMap.mulLeft K x).rTensor A) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ ((injective_iff_map_eq_zero _).2 hx)
    exact h₁ (by rw [← hmul, hy, map_zero])
  · choose! y hy using hs
    refine ⟨∑ p ∈ S z, y p.1 ⊗ₜ p.2, ?_⟩
    rw [hmul, map_sum]
    refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans (hS z).symm
    rw [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply,
      hy p.1 (Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_image_of_mem _ hp⟩)]

/-- The algebra `𝒮 ⊗[ℂ] A` is H-unital for every complex algebra `A` with unit. For the algebra `A`
of the polynomials in finitely many variables see `isHUnital_rapidMatrices_polynomial`. -/
theorem isHUnital_rapidMatrices_tensorProduct {k A : Type*} [Field k] [Algebra k ℂ] [Ring A]
    [Algebra ℂ A] : IsHUnital k (rapidMatrices ⊗[ℂ] A) :=
  isHUnital_of_leftFactor (exists_leftFactor_tensorProduct rapidMatrices.exists_leftFactor)

/-- **Lemma 4.2**, second part: the algebra `𝒮[Λ]` of the polynomials with coefficients in `𝒮` in
`p` central variables and `q` central invertible variables is H-unital over every field `k ⊆ ℂ`.
Here `𝒮[Λ]` is the tensor product of `𝒮` with the algebra of the complex polynomials in these
variables, which is the monoid algebra of `ℕ ^ p × ℤ ^ q`. -/
theorem isHUnital_rapidMatrices_polynomial {k : Type*} [Field k] [Algebra k ℂ] (p q : ℕ) :
    IsHUnital k (rapidMatrices ⊗[ℂ] AddMonoidAlgebra ℂ ((Fin p → ℕ) × (Fin q → ℤ))) :=
  isHUnital_rapidMatrices_tensorProduct

end HUnital
