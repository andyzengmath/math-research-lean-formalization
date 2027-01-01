module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Differential operators of infinite order

For a sequence `c` of positive numbers let `Q_c = ∑ (-1) ^ k c_k (d/du) ^ (2k)`, a differential
operator of infinite order on the line (`evenOp`). The series `Q_c f` need not converge for every
smooth function `f`. For countably many smooth functions `F i (u, p)`, which depend on parameters
`p` in a space of finite dimension and vanish for `|u| > a`, the numbers `c_k` can be chosen so
small that all the series `Q_c F i` converge and are smooth in `(u, p)`. This is
`exists_contDiff_evenOp`.

Such operators were used by J. Dixmier and P. Malliavin, *Factorisations de fonctions et de vecteurs
indéfiniment différentiables*, Bull. Sci. Math. 102 (1978), 305–330.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff

namespace SmoothKernels

/-- For countably many sequences `M i` of numbers and positive numbers `b k` there are positive
numbers `c k ≤ b k` such that for every `i` the inequality `c k * M i k ≤ (1 / 2) ^ k` holds for all
large `k`. -/
theorem exists_small_coeff {ι : Type*} [Countable ι] (M : ι → ℕ → ℝ) {b : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) : ∃ c : ℕ → ℝ, (∀ k, 0 < c k) ∧ (∀ k, c k ≤ b k) ∧
      ∀ i, ∀ᶠ k in atTop, c k * M i k ≤ (1 / 2) ^ k := by
  obtain ⟨φ, hφ⟩ := exists_injective_nat ι
  have hS (k : ℕ) : {i | φ i ≤ k}.Finite := (finite_Iic k).preimage hφ.injOn
  let B (k : ℕ) : ℝ := 1 + ∑ i ∈ (hS k).toFinset, |M i k|
  have hB (k : ℕ) : 0 < B k := by positivity
  refine ⟨fun k ↦ min (b k) ((1 / 2) ^ k / B k), fun k ↦ lt_min (hb k) (by positivity),
    fun k ↦ min_le_left _ _, fun i ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (φ i)] with k hk
  have h₁ : |M i k| ≤ B k :=
    (Finset.single_le_sum (f := fun i ↦ |M i k|) (fun _ _ ↦ abs_nonneg _)
      ((hS k).mem_toFinset.2 hk)).trans (le_add_of_nonneg_left zero_le_one)
  calc min (b k) ((1 / 2) ^ k / B k) * M i k
      ≤ min (b k) ((1 / 2) ^ k / B k) * B k := by
        refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₁) ?_
        exact le_min (hb k).le (by positivity)
    _ ≤ (1 / 2) ^ k / B k * B k := mul_le_mul_of_nonneg_right (min_le_right _ _) (hB k).le
    _ = (1 / 2) ^ k := div_mul_cancel₀ _ (hB k).ne'

/-- The differential operator `Q_c = ∑ (-1) ^ k c_k (d/du) ^ (2k)` of infinite order. If the series
does not converge absolutely at a point `u`, the value is zero by convention. -/
noncomputable def evenOp (c : ℕ → ℝ) (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∑' k, ((-1) ^ k * c k) • iteratedDeriv (2 * k) f u

@[simp] theorem evenOp_zero (c : ℕ → ℝ) : evenOp c 0 = 0 := by
  funext u
  simp [evenOp]

section Support

variable {f : ℝ → ℂ} {a : ℝ}

/-- If `f` vanishes for `|u| > a`, then so do its derivatives. -/
theorem iteratedDeriv_eq_zero (hf : ∀ u, a < |u| → f u = 0) (n : ℕ) {u : ℝ} (hu : a < |u|) :
    iteratedDeriv n f u = 0 := by
  have h : f =ᶠ[𝓝 u] fun _ ↦ (0 : ℂ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with v hv
    exact hf v hv
  rw [h.iteratedDeriv_eq]
  simp

theorem evenOp_eq_zero (c : ℕ → ℝ) (hf : ∀ u, a < |u| → f u = 0) {u : ℝ} (hu : a < |u|) :
    evenOp c f u = 0 := by
  simp only [evenOp, iteratedDeriv_eq_zero hf _ hu, smul_zero, tsum_zero]

end Support

section Parameters

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The partial derivatives with respect to the first variable of a smooth function on `ℝ × P` are
smooth, and they have compact support if the function has compact support. -/
theorem contDiff_iteratedDeriv_left {F : ℝ × P → ℂ} (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    ContDiff ℝ ∞ (fun q : ℝ × P ↦ iteratedDeriv n (fun u ↦ F (u, q.2)) q.1) ∧
      (HasCompactSupport F →
        HasCompactSupport fun q : ℝ × P ↦ iteratedDeriv n (fun u ↦ F (u, q.2)) q.1) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using ⟨hF, id⟩
  | succ n ih =>
    have h : (fun q : ℝ × P ↦ iteratedDeriv (n + 1) (fun u ↦ F (u, q.2)) q.1) =
        fun q ↦ fderiv ℝ (fun q : ℝ × P ↦ iteratedDeriv n (fun u ↦ F (u, q.2)) q.1) q (1, 0) := by
      funext q
      rw [iteratedDeriv_succ]
      have h₁ : HasDerivAt (fun u : ℝ ↦ (u, q.2)) (1, 0) q.1 :=
        HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2)
      exact ((ih.1.differentiable (by simp) (q.1, q.2)).hasFDerivAt.comp_hasDerivAt q.1 h₁).deriv
    rw [h]
    exact ⟨(ih.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
      fun hc ↦ (ih.2 hc).fderiv_apply ℝ (1, 0)⟩

/-- Let `F i` be countably many smooth functions on `ℝ × P` which vanish for `|u| > a`, where `P`
has finite dimension, and let `b k` be positive numbers. There are positive numbers `c k ≤ b k` such
that all the functions `Q_c F i` are smooth in both variables. Moreover, for every `i` and `p` the
term with the index `k` of the series `Q_c F i` is bounded by `(1 / 2) ^ k` for all large `k`,
uniformly in `u`. -/
theorem exists_contDiff_evenOp [FiniteDimensional ℝ P] {ι : Type*} [Countable ι] {a : ℝ}
    {F : ι → ℝ × P → ℂ} (hF : ∀ i, ContDiff ℝ ∞ (F i)) (hFa : ∀ i u p, a < |u| → F i (u, p) = 0)
    {b : ℕ → ℝ} (hb : ∀ k, 0 < b k) :
    ∃ c : ℕ → ℝ, (∀ k, 0 < c k) ∧ (∀ k, c k ≤ b k) ∧
      ∀ i, ContDiff ℝ ∞ (fun q : ℝ × P ↦ evenOp c (fun u ↦ F i (u, q.2)) q.1) ∧
        ∀ p, ∀ᶠ k in atTop, ∀ u,
          c k * ‖iteratedDeriv (2 * k) (fun u ↦ F i (u, p)) u‖ ≤ (1 / 2) ^ k := by
  -- the functions with a cutoff in the parameters
  have hr (r : ℕ) : (r : ℝ) + 1 < r + 2 := by linarith
  let χ (r : ℕ) : ContDiffBump (0 : P) := ⟨r + 1, r + 2, by positivity, hr r⟩
  have hχ (r : ℕ) {p : P} (hp : p ∈ ball (0 : P) (r + 1)) : χ r p = 1 :=
    (χ r).one_of_mem_closedBall (ball_subset_closedBall hp)
  let H (j : ι × ℕ) (q : ℝ × P) : ℂ := χ j.2 q.2 • F j.1 q
  have hH (j : ι × ℕ) : ContDiff ℝ ∞ (H j) := ((χ j.2).contDiff.comp contDiff_snd).smul (hF j.1)
  have hHc (j : ι × ℕ) : HasCompactSupport (H j) := by
    refine .intro ((isCompact_Icc (a := -a) (b := a)).prod (isCompact_closedBall (0 : P) (j.2 + 2)))
      fun q hq ↦ ?_
    by_cases h₁ : a < |q.1|
    · change χ j.2 q.2 • F j.1 (q.1, q.2) = 0
      rw [hFa j.1 q.1 q.2 h₁, smul_zero]
    · have h₂ : q.2 ∉ closedBall (0 : P) (j.2 + 2) := fun h₂ ↦ hq ⟨abs_le.1 (not_lt.1 h₁), h₂⟩
      have h₃ : χ j.2 q.2 = 0 := (χ j.2).zero_of_le_dist (not_le.1 h₂).le
      change χ j.2 q.2 • F j.1 q = 0
      rw [h₃, zero_smul]
  have hHF (i : ι) (r : ℕ) {p : P} (hp : p ∈ ball (0 : P) (r + 1)) :
      (fun u ↦ H (i, r) (u, p)) = fun u ↦ F i (u, p) := by
    funext u
    change χ r p • F i (u, p) = F i (u, p)
    rw [hχ r hp, one_smul]
  let G (j : ι × ℕ) (k : ℕ) (q : ℝ × P) : ℂ := iteratedDeriv (2 * k) (fun u ↦ H j (u, q.2)) q.1
  have hG (j : ι × ℕ) (k : ℕ) : ContDiff ℝ ∞ (G j k) := (contDiff_iteratedDeriv_left (hH j) _).1
  have hM (j : ι × ℕ) (m k : ℕ) : ∃ M, ∀ q, ‖iteratedFDeriv ℝ m (G j k) q‖ ≤ M :=
    ((hG j k).continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (((contDiff_iteratedDeriv_left (hH j) _).2 (hHc j)).iteratedFDeriv m)
  choose M hM using hM
  obtain ⟨c, hc₀, hcb, hc⟩ := exists_small_coeff (fun (l : (ι × ℕ) × ℕ) k ↦ M l.1 l.2 k) hb
  have hcM (j : ι × ℕ) (m : ℕ) : ∀ᶠ k in atTop, ∀ q,
      c k * ‖iteratedFDeriv ℝ m (G j k) q‖ ≤ (1 / 2) ^ k := by
    filter_upwards [hc (j, m)] with k hk q
    exact (mul_le_mul_of_nonneg_left (hM j m k q) (hc₀ k).le).trans hk
  have hY (j : ι × ℕ) : ContDiff ℝ ∞ fun q ↦ ∑' k, ((-1) ^ k * c k) • G j k q := by
    refine contDiff_tsum_of_eventually (v := fun _ k ↦ (1 / 2) ^ k)
      (fun k ↦ (hG j k).const_smul _) (fun _ _ ↦ summable_geometric_two) fun m _ ↦ ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hcM j m] with k hk q
    rw [iteratedFDeriv_const_smul_apply' ((hG j k).contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (hc₀ k).le]
    exact hk q
  have hp (p : P) : ∃ r : ℕ, p ∈ ball (0 : P) (r + 1) := by
    obtain ⟨r, hr⟩ := exists_nat_gt ‖p‖
    exact ⟨r, by rw [mem_ball_zero_iff]; linarith⟩
  refine ⟨c, hc₀, hcb, fun i ↦ ⟨contDiff_iff_contDiffAt.2 fun q ↦ ?_, fun p ↦ ?_⟩⟩
  · obtain ⟨r, hr⟩ := hp q.2
    refine (hY (i, r)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ball.preimage continuous_snd).mem_nhds hr] with x hx
    simp only [evenOp, G, hHF i r hx]
  · obtain ⟨r, hr⟩ := hp p
    filter_upwards [hcM (i, r) 0] with k hk u
    have h₁ := hk (u, p)
    simp only [norm_iteratedFDeriv_zero, G, hHF i r hr] at h₁
    exact h₁

end Parameters

end SmoothKernels
