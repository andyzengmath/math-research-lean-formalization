module

public import EndpointMatrices.Taylor
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Borel's lemma

Every sequence of complex numbers is the sequence of the derivatives at a given point of a smooth
function on the line (`exists_contDiff_iteratedDeriv_eq`). With a cutoff the derivatives can be
prescribed at two points at the same time (`exists_contDiff_iteratedDeriv_eq_two`). Both statements
are proved for functions with values in a real Banach space.
-/

@[expose] public section

open Set PowerSeries
open scoped ContDiff Nat Topology

namespace EndpointMatrices

/-- A smooth function with compact support whose derivatives at `0` are `1` in degree `k` and `0` in
all other degrees. -/
theorem exists_contDiff_hasCompactSupport_iteratedDeriv (k : ℕ) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      ∀ j, iteratedDeriv j η 0 = if j = k then 1 else 0 := by
  let χ : ContDiffBump (0 : ℝ) := default
  refine ⟨fun x ↦ χ x * (x ^ k / k !), χ.contDiff.mul (by fun_prop),
    χ.hasCompactSupport.mul_right, fun j ↦ ?_⟩
  have h : (fun x ↦ χ x * (x ^ k / k !)) =ᶠ[𝓝 0] fun x ↦ x ^ k / k ! := by
    filter_upwards [χ.eventuallyEq_one] with x hx
    rw [hx, Pi.one_apply, one_mul]
  rw [h.iteratedDeriv_eq, iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]
  split_ifs with hj
  · exact div_self (Nat.cast_ne_zero.2 k.factorial_ne_zero)
  · rw [Nat.cast_zero, zero_div]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The terms of the series in the proof of Borel's lemma. -/
theorem exists_borel_term (k : ℕ) (c : F) :
    ∃ u : ℝ → F, ContDiff ℝ ∞ u ∧ (∀ j, iteratedDeriv j u 0 = if j = k then c else 0) ∧
      (∀ j, ∃ C, ∀ x, ‖iteratedDeriv j u x‖ ≤ C) ∧
      ∀ j < k, ∀ x, ‖iteratedDeriv j u x‖ ≤ (1 / 2) ^ k := by
  obtain ⟨η, hη, hηc, hη₀⟩ := exists_contDiff_hasCompactSupport_iteratedDeriv k
  obtain ⟨M, hM₀, hM⟩ := hηc.exists_bound_iteratedFDeriv hη k
  set t : ℝ := max 1 (2 ^ k * (M * ‖c‖))
  have ht₁ : 1 ≤ t := le_max_left _ _
  have ht₀ : 0 < t := one_pos.trans_le ht₁
  have hsmooth : ContDiff ℝ ∞ fun x ↦ (t ^ k)⁻¹ * η (t * x) :=
    contDiff_const.mul (hη.comp (contDiff_const.mul contDiff_id))
  have hderiv (j : ℕ) (x : ℝ) : iteratedDeriv j (fun x ↦ ((t ^ k)⁻¹ * η (t * x)) • c) x =
      ((t ^ k)⁻¹ * (t ^ j * iteratedDeriv j η (t * x))) • c := by
    rw [iteratedDeriv_smul_const (hsmooth.contDiffAt.of_le (mod_cast le_top)),
      iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul (hη.of_le (mod_cast le_top))]
  have hnorm {j : ℕ} {B : ℝ} (hB : ∀ y, ‖iteratedFDeriv ℝ j η y‖ ≤ B) (x : ℝ) :
      ‖iteratedDeriv j (fun x ↦ ((t ^ k)⁻¹ * η (t * x)) • c) x‖ ≤
        (t ^ k)⁻¹ * t ^ j * (B * ‖c‖) := by
    rw [hderiv, norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), ← mul_assoc, mul_assoc _ _ ‖c‖,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    gcongr
    exact hB _
  refine ⟨fun x ↦ ((t ^ k)⁻¹ * η (t * x)) • c, hsmooth.smul contDiff_const, fun j ↦ ?_,
    fun j ↦ ?_, fun j hj x ↦ (hnorm (hM j hj.le) x).trans ?_⟩
  · rw [hderiv, mul_zero, hη₀]
    split_ifs with h
    · rw [h, mul_one, inv_mul_cancel₀ (pow_pos ht₀ k).ne', one_smul]
    · rw [mul_zero, mul_zero, zero_smul]
  · obtain ⟨C, -, hC⟩ := hηc.exists_bound_iteratedFDeriv hη j
    exact ⟨_, hnorm (hC j le_rfl)⟩
  · have h₁ : (t ^ k)⁻¹ * t ^ j ≤ t⁻¹ := by
      rw [inv_mul_le_iff₀ (pow_pos ht₀ k), ← div_eq_mul_inv, le_div_iff₀ ht₀, ← pow_succ]
      exact pow_le_pow_right₀ ht₁ hj
    calc (t ^ k)⁻¹ * t ^ j * (M * ‖c‖) ≤ t⁻¹ * (M * ‖c‖) := by gcongr
      _ ≤ (1 / 2) ^ k := by
        rw [inv_mul_le_iff₀ ht₀, one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
          mul_comm]
        exact le_max_right _ _

/-- **Borel's lemma** in one variable: every sequence in a real Banach space is the sequence of the
derivatives at `x₀` of a smooth function. -/
theorem exists_contDiff_iteratedDeriv_eq [CompleteSpace F] (x₀ : ℝ) (c : ℕ → F) :
    ∃ f : ℝ → F, ContDiff ℝ ∞ f ∧ ∀ k, iteratedDeriv k f x₀ = c k := by
  choose u hu hu₀ hC hsmall using fun k ↦ exists_borel_term k (c k)
  choose C hC using hC
  let v (j k : ℕ) : ℝ := (1 / 2) ^ k + if k ≤ j then C k j else 0
  have hv (j : ℕ) : Summable (v j) := by
    refine summable_geometric_two.add (summable_of_ne_finset_zero (s := Finset.range (j + 1)) ?_)
    intro k hk
    exact ite_eq_right fun h ↦ hk (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  have huv (j k : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ j (u k) x‖ ≤ v j k := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    by_cases h : k ≤ j
    · simp only [v, ite_eq_left h]
      exact (hC k j x).trans (le_add_of_nonneg_left (by positivity))
    · simp only [v, ite_eq_right h, add_zero]
      exact hsmall k j (not_le.1 h) x
  have hsum : ContDiff ℝ ∞ fun x ↦ ∑' k, u k x :=
    contDiff_tsum (N := ⊤) hu (fun j _ ↦ hv j) fun j k x _ ↦ huv j k x
  refine ⟨fun x ↦ ∑' k, u k (x - x₀), hsum.comp (contDiff_id.sub contDiff_const), fun j ↦ ?_⟩
  rw [iteratedDeriv_comp_sub_const j (fun x ↦ ∑' k, u k x) x₀]
  beta_reduce
  rw [sub_self, iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_tsum_apply (N := ⊤) hu
    (fun j _ ↦ hv j) (fun j k x _ ↦ huv j k x) le_top, tsum_eq_single j fun k hk ↦ ?_,
    ← iteratedDeriv_eq_iteratedFDeriv, hu₀, ite_eq_left rfl]
  rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, hu₀, ite_eq_right hk.symm,
    norm_zero]

/-- The derivatives of a smooth function can be prescribed at two different points. -/
theorem exists_contDiff_iteratedDeriv_eq_two [CompleteSpace F] {x₀ x₁ : ℝ} (h : x₀ ≠ x₁)
    (c d : ℕ → F) : ∃ f : ℝ → F, ContDiff ℝ ∞ f ∧ (∀ k, iteratedDeriv k f x₀ = c k) ∧
      ∀ k, iteratedDeriv k f x₁ = d k := by
  obtain ⟨f, hf, hfc⟩ := exists_contDiff_iteratedDeriv_eq x₀ c
  obtain ⟨g, hg, hgd⟩ := exists_contDiff_iteratedDeriv_eq x₁ d
  obtain ⟨χ, h₁, h₀, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
    (modelWithCornersSelf ℝ ℝ) (isClosed_singleton (x := x₁)) (isClosed_singleton (x := x₀))
    (disjoint_singleton.2 h.symm)
  rw [nhdsSet_singleton] at h₀ h₁
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  refine ⟨fun x ↦ χ x • f x + (1 - χ x) • g x,
    (hχ.smul hf).add ((contDiff_const.sub hχ).smul hg), fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [← hfc k]
    refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
    filter_upwards [h₀] with x hx
    simp [hx]
  · rw [← hgd k]
    refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
    filter_upwards [h₁] with x hx
    simp [hx]

end EndpointMatrices
