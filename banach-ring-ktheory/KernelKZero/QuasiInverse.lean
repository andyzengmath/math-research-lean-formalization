module

public import KernelKZero.MatrixEquation
public import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
public import SmoothKernels.KernelFamilies

/-!
# Small matrices of smooth kernels are quasi-regular

An element `x` of a ring without unit is quasi-regular if there is `y` with `x + y + x y = 0` and
`x + y + y x = 0`, that is, if `1 + x` is invertible after a unit has been added. This file shows
that a square matrix of smooth families of kernels on the line is quasi-regular if the supports of
its entries lie in a given square `[-R, R] × [-R, R]` and its entries are uniformly small
(`isQuasiregular_kernelFamilies`).

The quasi-inverse is the solution of an integral equation, see `KernelKZero.MatrixEquation`. Since
the solution is unique, it vanishes outside the same square, and it has the same periods as the
given matrix.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace KernelKZero

/-- In a ring without unit let `y` be a right quasi-inverse of `x`. If `y` has a right quasi-inverse
too, then `x` is quasi-regular. -/
theorem isQuasiregular_of_right {M : Type*} [NonUnitalRing M] {x y z : M}
    (h₁ : y + x + x * y = 0) (h₂ : z + y + y * z = 0) : IsQuasiregular x := by
  have h : x = z := by
    calc x = x + (z + y + y * z) + x * (z + y + y * z) := by
          rw [h₂, mul_zero, add_zero, add_zero]
      _ = (y + x + x * y) + z + (y + x + x * y) * z := by
          simp only [mul_add, add_mul, mul_assoc]
          abel
      _ = z := by rw [h₁, zero_mul, zero_add, add_zero]
  refine isQuasiregular_iff.2 ⟨y, h₁, ?_⟩
  rw [← h] at h₂
  exact h₂

section Families

open SmoothKernels

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {Γ : AddSubgroup B} {n : ℕ}

theorem kernelFamilies_sum_apply {ι : Type*} (s : Finset ι) (K : ι → kernelFamilies Γ)
    (p : (B ⧸ Γ) × ℝ × ℝ) : (∑ i ∈ s, K i).1 p = ∑ i ∈ s, (K i).1 p := by
  rw [← Finset.sum_apply]
  exact congrFun (map_sum (kernelFamilies Γ).subtype K s) p

/-- Let `R ≥ 0` and `0 ≤ θ < 1`, and let `S` be a square matrix of families of kernels which vanish
outside `[-R, R] × [-R, R]`. If `2 R ∑ l, |S k l| ≤ θ` for every row `k`, then `S` has a right
quasi-inverse `S'` which vanishes outside the same square, and `2 R ∑ l, |S' k l| ≤ θ / (1 - θ)` for
every row `k`. -/
theorem exists_right_quasiInverse {R θ : ℝ} (hR : 0 ≤ R) (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    {S : Matrix (Fin n) (Fin n) (kernelFamilies Γ)}
    (hSR : ∀ k l x u v, R < |u| ∨ R < |v| → (S k l).1 (x, u, v) = 0)
    (hSθ : ∀ x u v k, (R - -R) * ∑ l, ‖(S k l).1 (x, u, v)‖ ≤ θ) :
    ∃ S' : Matrix (Fin n) (Fin n) (kernelFamilies Γ), S' + S + S * S' = 0 ∧
      (∀ k l x u v, R < |u| ∨ R < |v| → (S' k l).1 (x, u, v) = 0) ∧
      ∀ x u v k, (R - -R) * ∑ l, ‖(S' k l).1 (x, u, v)‖ ≤ θ / (1 - θ) := by
  have hR' : -R ≤ R := by linarith
  let s (k l : Fin n) (p : B × ℝ × ℝ) : ℂ := (S k l).1 (p.1, p.2)
  have hs (k l : Fin n) : ContDiff ℝ ∞ (s k l) := (S k l).2.1
  have hsθ (x : B) : ∀ u ∈ Icc (-R) R, ∀ w ∈ Icc (-R) R, ∀ k,
      (R - -R) * ∑ l, ‖s k l (x, u, w)‖ ≤ θ := fun u _ w _ k ↦ hSθ x u w k
  obtain ⟨t, ht, hst⟩ := exists_solution hR' hθ₀ hθ hs hsθ
  have htc (k l : Fin n) := (ht k l).continuous
  -- the solution is periodic
  have hper (k l : Fin n) {x₁ x₂ : B} (h : (x₁ : B ⧸ Γ) = x₂) (u v : ℝ) :
      t k l (x₁, u, v) = t k l (x₂, u, v) := by
    have h₁ (k l : Fin n) (u w : ℝ) : s k l (x₁, u, w) = s k l (x₂, u, w) :=
      congrArg (fun x ↦ (S k l).1 (x, u, w)) h
    exact solution_congr hθ (fun k l ↦ (hs k l).continuous) htc hsθ hst h₁
      (fun k l u ↦ h₁ k l u v) k l u
  -- a bound on the interval
  have hbound (x : B) (v : ℝ) {C : ℝ} (hC : ∀ k, ∀ u ∈ Icc (-R) R, ∑ l, ‖s k l (x, u, v)‖ ≤ C)
      (k : Fin n) {u : ℝ} (hu : u ∈ Icc (-R) R) : (1 - θ) * ∑ l, ‖t k l (x, u, v)‖ ≤ C := by
    refine row_sum_le_of_solution hθ (s := fun k l p ↦ s k l (x, p))
      (fun k l ↦ (hs k l).continuous.comp (continuous_const.prodMk continuous_id)) (hsθ x)
      (f := fun k l u ↦ t k l (x, u, v)) (g := fun k l u ↦ -s k l (x, u, v))
      (fun k l ↦ by have := htc k l; fun_prop)
      (fun k l ↦ by have := (hs k l).continuous; fun_prop) (fun k l u _ ↦ ?_)
      (fun k u hu ↦ by simpa only [norm_neg] using hC k u hu) k hu
    linear_combination hst k l x u v
  -- the support of the solution
  have hzero (k l : Fin n) (x : B) (u v : ℝ) (huv : R < |u| ∨ R < |v|) : t k l (x, u, v) = 0 := by
    have h := hst k l x u v
    have h₁ : s k l (x, u, v) = 0 := hSR k l x u v huv
    have h₂ : ∑ m, ∫ w in Icc (-R) R, s k m (x, u, w) * t m l (x, w, v) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ ?_
      rcases huv with hu | hv
      · rw [show s k m (x, u, w) = 0 from hSR k m x u w (.inl hu), zero_mul]
      · have h₃ : t m l (x, w, v) = 0 := by
          refine solution_eq_zero hθ (s := fun k l p ↦ s k l (x, p))
            (fun k l ↦ (hs k l).continuous.comp (continuous_const.prodMk continuous_id)) (hsθ x)
            (f := fun k l u ↦ t k l (x, u, v)) (fun k l ↦ by have := htc k l; fun_prop)
            (fun k l u _ ↦ ?_) m l hw
          have h₄ := hst k l x u v
          rwa [show s k l (x, u, v) = 0 from hSR k l x u v (.inr hv), add_zero] at h₄
        rw [h₃, mul_zero]
    rwa [h₁, h₂, add_zero, add_zero] at h
  -- the solution as a matrix of families
  let S' : Matrix (Fin n) (Fin n) (kernelFamilies Γ) := Matrix.of fun k l ↦
    ⟨fun p ↦ t k l (p.1.out, p.2), by
      have h : (fun p : B × ℝ × ℝ ↦ t k l ((p.1 : B ⧸ Γ).out, p.2)) = t k l :=
        funext fun p ↦ hper k l (QuotientAddGroup.out_eq' _) p.2.1 p.2.2
      exact (congrArg (ContDiff ℝ ∞) h).mpr (ht k l), R, fun x u v ↦ hzero k l _ u v⟩
  have hS' (k l : Fin n) (x : B) (u v : ℝ) : (S' k l).1 (x, u, v) = t k l (x, u, v) :=
    hper k l (QuotientAddGroup.out_eq' _) u v
  have hR₁ {w : ℝ} (hw : w ∉ Icc (-R) R) : R < |w| := not_le.1 fun h ↦ hw (abs_le.1 h)
  refine ⟨S', ?_, fun k l x u v ↦ hzero k l _ u v, fun x u v k ↦ ?_⟩
  · refine Matrix.ext fun k l ↦ Subtype.ext (funext fun ⟨x, u, v⟩ ↦ ?_)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine Eq.trans ?_ (hst k l x u v)
    refine congrArg₂ (· + ·) (congrArg (· + s k l (x, u, v)) (hS' k l x u v)) ?_
    refine (congrArg (fun K : kernelFamilies Γ ↦ K.1 (x, u, v)) (Matrix.mul_apply)).trans ?_
    rw [kernelFamilies_sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [kernelFamilies.mul_apply,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-R) R)
      fun w hw ↦ by rw [hSR k m x u w (.inr (hR₁ hw)), zero_mul]]
    exact setIntegral_congr_fun measurableSet_Icc fun w _ ↦ congrArg (s k m (x, u, w) * ·)
      (hS' m l x w v)
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    simp only [hS']
    by_cases hu : u ∈ Icc (-R) R
    · rw [le_div_iff₀ (sub_pos.2 hθ)]
      rcases hR.eq_or_lt with h₀ | h₀
      · rw [← h₀, neg_zero, sub_zero, zero_mul, zero_mul]
        exact hθ₀
      · have h₁ : 0 < R - -R := by linarith
        have h₂ := hbound x v (C := θ / (R - -R))
          (fun k u _ ↦ (le_div_iff₀' h₁).2 (hSθ x u v k)) k hu
        rw [le_div_iff₀' h₁] at h₂
        linarith
    · have h₁ : ∑ l, ‖t k l (x, u, v)‖ = 0 := Finset.sum_eq_zero fun l _ ↦ by
        rw [hzero k l x u v (.inl (hR₁ hu)), norm_zero]
      rw [h₁, mul_zero]
      exact div_nonneg hθ₀ (sub_pos.2 hθ).le

/-- **Small matrices of families of kernels are quasi-regular.** For given `n` and `R` there is a
constant `δ > 0` such that an `n × n` matrix of families of kernels with support in
`[-R, R] × [-R, R]` is quasi-regular if the absolute values of its entries are at most `δ`. -/
theorem isQuasiregular_kernelFamilies (n : ℕ) (R : ℝ) :
    ∃ δ > 0, ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {Γ : AddSubgroup B}
      (S : Matrix (Fin n) (Fin n) (kernelFamilies Γ)),
      (∀ k l x u v, R < |u| ∨ R < |v| → (S k l).1 (x, u, v) = 0) →
      (∀ k l p, ‖(S k l).1 p‖ ≤ δ) → IsQuasiregular S := by
  have hR : 0 < |R| + 1 := by positivity
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨(4 * (|R| + 1 - -(|R| + 1)) * (n + 1))⁻¹, by rw [sub_neg_eq_add]; positivity,
    fun {B} _ _ {Γ} S hS hδ ↦ ?_⟩
  have h₁ : ∀ k l x u v, |R| + 1 < |u| ∨ |R| + 1 < |v| → (S k l).1 (x, u, v) = 0 :=
    fun k l x u v h ↦ hS k l x u v (h.imp (lt_trans (lt_of_le_of_lt (le_abs_self R) (lt_add_one _)))
      (lt_trans (lt_of_le_of_lt (le_abs_self R) (lt_add_one _))))
  have h₂ : ∀ x u v k, (|R| + 1 - -(|R| + 1)) * ∑ l, ‖(S k l).1 (x, u, v)‖ ≤ 1 / 4 := by
    intro x u v k
    have h₃ : ∑ l, ‖(S k l).1 (x, u, v)‖ ≤ n * (4 * (|R| + 1 - -(|R| + 1)) * (n + 1))⁻¹ := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun l _ ↦ hδ k l (x, u, v)).trans_eq ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sub_neg_eq_add] at h₃ ⊢
    refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans ?_
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨S', h₃, h₄, h₅⟩ := exists_right_quasiInverse hR.le (by norm_num) (by norm_num) h₁ h₂
  obtain ⟨S'', h₆, -, -⟩ := exists_right_quasiInverse hR.le (by norm_num) (by norm_num) h₄ h₅
  exact isQuasiregular_of_right h₃ h₆

end Families

end KernelKZero
