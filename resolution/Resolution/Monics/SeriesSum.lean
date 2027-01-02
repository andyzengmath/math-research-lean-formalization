module

public import Resolution.Monics.Analytic
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Sums of convergent power series

`seriesSum F x` is the sum `∑ F_k x ^ k` of a power series `F` in finitely many variables at a point
`x`. If `F` belongs to the ring `convergentSeries σ`, then this function is analytic near the origin
(`analyticAt_seriesSum`), and it determines the series (`eq_zero_of_seriesSum_eventuallyEq`). Sums
and products of convergent series correspond to sums and products of functions. Conversely, every
function that is analytic at the origin is the sum of a convergent power series near it
(`exists_seriesSum_eventuallyEq`).

In Mathlib a function is analytic at a point if near this point it is a sum of homogeneous parts
that are given by continuous multilinear maps. Such a map is a combination of the products
`v ↦ v₁ (i₁) ⋯ vₙ (iₙ)` of coordinates, and these products are indexed by the words `i₁ ⋯ iₙ` in the
variables. So both directions compare a power series with a sum over words. The exponent of a word
counts how often each variable occurs, and the coefficient of a monomial in the power series of an
analytic function is the sum of the coefficients of the words with its exponent. There are `m ^ n`
words of length `n` in `m` variables, so the sum over words converges absolutely on a polydisc of
smaller radius.
-/

@[expose] public section

noncomputable section

open Filter Topology MvPowerSeries
open scoped ENNReal NNReal

namespace Resolution

/-! ### Words -/

section Words

variable {σ : Type*}

/-- The exponent of the product of the letters of a word. It counts how often a letter occurs. -/
private def content (w : Σ n : ℕ, Fin n → σ) : σ →₀ ℕ := ∑ j, .single (w.2 j) 1

private theorem degree_content (w : Σ n : ℕ, Fin n → σ) : (content w).degree = w.1 := by
  simp [content]

private theorem content_surjective : Function.Surjective (content (σ := σ)) := by
  intro k
  induction k using Finsupp.induction_linear with
  | zero => exact ⟨⟨0, Fin.elim0⟩, by simp [content]⟩
  | add k l hk hl =>
    obtain ⟨⟨m, v⟩, rfl⟩ := hk
    obtain ⟨⟨n, w⟩, rfl⟩ := hl
    exact ⟨⟨m + n, Fin.append v w⟩, by simp [content, Fin.sum_univ_add]⟩
  | single i n => exact ⟨⟨n, fun _ ↦ i⟩, by simp [content]⟩

/-- The words with a given exponent have the same length. -/
private theorem length_eq {k : σ →₀ ℕ} (w : content ⁻¹' {k}) : w.1.1 = k.degree := by
  rw [← degree_content, show content w.1 = k from w.2]

/-- A word with the exponent `k`. -/
private def wordOf (k : σ →₀ ℕ) : Σ n : ℕ, Fin n → σ := Function.surjInv content_surjective k

private theorem content_wordOf (k : σ →₀ ℕ) : content (wordOf k) = k :=
  Function.surjInv_eq content_surjective k

private theorem wordOf_injective : Function.Injective (wordOf (σ := σ)) :=
  Function.injective_surjInv content_surjective

/-- Coefficients of words that describe the power series `F`. Only the words `wordOf k` occur. -/
private def wordCoeff (F : MvPowerSeries σ ℝ) (w : Σ n : ℕ, Fin n → σ) : ℝ :=
  open Classical in if wordOf (content w) = w then coeff (content w) F else 0

private theorem wordCoeff_wordOf (F : MvPowerSeries σ ℝ) (k : σ →₀ ℕ) :
    wordCoeff F (wordOf k) = coeff k F := by
  simp [wordCoeff, content_wordOf]

private theorem wordCoeff_eq_zero (F : MvPowerSeries σ ℝ) {w : Σ n : ℕ, Fin n → σ}
    (h : w ∉ Set.range wordOf) : wordCoeff F w = 0 := by
  rw [wordCoeff, ite_eq_right fun e ↦ h ⟨_, e⟩]

/-- The power series whose coefficient at `k` is the sum of the coefficients of all words with the
exponent `k`. -/
private def groupWords (A : (Σ n : ℕ, Fin n → σ) → ℝ) : MvPowerSeries σ ℝ :=
  fun k ↦ ∑' w : content ⁻¹' {k}, A w

private theorem coeff_groupWords (A : (Σ n : ℕ, Fin n → σ) → ℝ) (k : σ →₀ ℕ) :
    coeff k (groupWords A) = ∑' w : content ⁻¹' {k}, A w := rfl

/-- If a sum over words converges absolutely on a polydisc, then so does the power series that is
obtained by grouping the words. -/
private theorem groupWords_mem {A : (Σ n : ℕ, Fin n → σ) → ℝ} {r : ℝ} (hr : 0 < r)
    (h : Summable fun w ↦ |A w| * r ^ w.1) : groupWords A ∈ convergentSeries σ := by
  have total := (HasSum.tsum_fiberwise h.hasSum content).summable
  refine ⟨r, hr, .of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) total⟩
  have inj := Subtype.val_injective (p := (· ∈ content ⁻¹' {k}))
  have abs : Summable fun w : content ⁻¹' {k} ↦ ‖A w‖ := by
    refine (summable_mul_right_iff (pow_pos hr k.degree).ne').mp ?_
    exact (h.comp_injective inj).congr fun w ↦ by
      rw [Function.comp_apply, length_eq, Real.norm_eq_abs]
  have bound := norm_tsum_le_tsum_norm abs
  have factor : ∑' w : content ⁻¹' {k}, |A w| * r ^ w.1.1 =
      (∑' w : content ⁻¹' {k}, ‖A w‖) * r ^ k.degree := by
    rw [← tsum_mul_right]
    exact tsum_congr fun w ↦ by rw [length_eq, Real.norm_eq_abs]
  rw [factor]
  exact mul_le_mul_of_nonneg_right bound (by positivity)

variable [Fintype σ]

/-- The product of the values of the letters of a word is the value of a monomial. -/
private theorem prod_letters (x : σ → ℝ) (w : Σ n : ℕ, Fin n → σ) :
    ∏ j, x (w.2 j) = ∏ i, x i ^ content w i := by
  classical
  simp only [content, _root_.sum_apply, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [Finsupp.single_apply, pow_ite]

/-- On the polydisc of radius `r` the product of the letters of a word of length `n` is bounded
by `r ^ n`. -/
private theorem abs_prod_letters_le {x : σ → ℝ} {r : ℝ} (hx : ‖x‖ ≤ r)
    (w : Σ n : ℕ, Fin n → σ) : |∏ j, x (w.2 j)| ≤ r ^ w.1 := by
  rw [Finset.abs_prod]
  calc _ ≤ ∏ _j : Fin w.1, r :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ (norm_le_pi_norm x _).trans hx
    _ = _ := by simp

private theorem summable_word {A : (Σ n : ℕ, Fin n → σ) → ℝ} {r : ℝ}
    (h : Summable fun w ↦ |A w| * r ^ w.1) {x : σ → ℝ} (hx : ‖x‖ ≤ r) :
    Summable fun w ↦ A w * ∏ j, x (w.2 j) := by
  refine .of_norm_bounded h fun w ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_prod_letters_le hx w) (abs_nonneg _)

/-- The formal multilinear series whose homogeneous part of degree `n` is the sum of the words of
length `n` with the coefficients `A`. -/
private def wordSeries (A : (Σ n : ℕ, Fin n → σ) → ℝ) :
    FormalMultilinearSeries ℝ (σ → ℝ) ℝ := fun n ↦
  ∑ w : Fin n → σ, A ⟨n, w⟩ •
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap fun j ↦
      ContinuousLinearMap.proj (w j)

private theorem wordSeries_apply (A : (Σ n : ℕ, Fin n → σ) → ℝ) (n : ℕ) (v : Fin n → σ → ℝ) :
    wordSeries A n v = ∑ w : Fin n → σ, A ⟨n, w⟩ * ∏ j, v j (w j) := by
  simp [wordSeries]

private theorem norm_wordSeries_le (A : (Σ n : ℕ, Fin n → σ) → ℝ) (n : ℕ) :
    ‖wordSeries A n‖ ≤ ∑ w : Fin n → σ, |A ⟨n, w⟩| := by
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    fun v ↦ ?_
  rw [wordSeries_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
  rw [norm_mul, norm_prod, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ norm_le_pi_norm (v j) _)
    (abs_nonneg _)

/-- A sum over words that converges absolutely on a polydisc is an analytic function. -/
private theorem hasFPowerSeriesOnBall_wordSeries {A : (Σ n : ℕ, Fin n → σ) → ℝ} {r : ℝ≥0}
    (hr : 0 < r) (h : Summable fun w ↦ |A w| * (r : ℝ) ^ w.1) :
    HasFPowerSeriesOnBall (fun x ↦ ∑' w, A w * ∏ j, x (w.2 j)) (wordSeries A) 0 r where
  r_le := by
    refine FormalMultilinearSeries.le_radius_of_summable _ ?_
    refine .of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) h.sigma
    rw [tsum_fintype]
    change _ ≤ ∑ w : Fin n → σ, |A ⟨n, w⟩| * (r : ℝ) ^ n
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (norm_wordSeries_le A n) (by positivity)
  r_pos := by exact_mod_cast hr
  hasSum {y} hy := by
    have small : ‖y‖ ≤ r := by
      have := (Metric.mem_eball.mp hy).le
      rw [edist_zero_right] at this
      exact_mod_cast this
    simp only [wordSeries_apply, zero_add]
    exact (summable_word h small).hasSum.sigma fun n ↦ hasSum_fintype _

end Words

/-! ### The sum of a power series -/

section Series

variable {σ : Type*} [Fintype σ]

/-- The sum of the power series `F` at the point `x`, that is, `∑ F_k x ^ k`. It has the value zero
if the series does not converge absolutely at `x`. -/
def seriesSum (F : MvPowerSeries σ ℝ) (x : σ → ℝ) : ℝ := ∑' k, coeff k F * ∏ i, x i ^ k i

/-- On the polydisc of radius `r` a monomial of degree `n` is bounded by `r ^ n`. -/
private theorem abs_prod_pow_le {x : σ → ℝ} {r : ℝ} (hx : ‖x‖ ≤ r) (k : σ →₀ ℕ) :
    |∏ i, x i ^ k i| ≤ r ^ k.degree := by
  rw [Finset.abs_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm x i).trans hx) _

/-- A power series that is absolutely summable with the radius `r` converges absolutely at all
points of the closed polydisc of this radius. -/
theorem summable_seriesSum {F : MvPowerSeries σ ℝ} {r : ℝ}
    (h : Summable fun d : σ →₀ ℕ ↦ |coeff d F| * r ^ d.degree) {x : σ → ℝ} (hx : ‖x‖ ≤ r) :
    Summable fun k : σ →₀ ℕ ↦ coeff k F * ∏ i, x i ^ k i := by
  refine .of_norm_bounded h fun k ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_prod_pow_le hx k) (abs_nonneg _)

theorem eventually_summable_seriesSum {F : MvPowerSeries σ ℝ} (hF : F ∈ convergentSeries σ) :
    ∀ᶠ x : σ → ℝ in 𝓝 0, Summable fun k : σ →₀ ℕ ↦ coeff k F * ∏ i, x i ^ k i := by
  obtain ⟨r, hr, h⟩ := hF
  filter_upwards [Metric.ball_mem_nhds 0 hr] with x hx
  exact summable_seriesSum h (mem_ball_zero_iff.mp hx).le

theorem seriesSum_add {F G : MvPowerSeries σ ℝ} {x : σ → ℝ}
    (hF : Summable fun k : σ →₀ ℕ ↦ coeff k F * ∏ i, x i ^ k i)
    (hG : Summable fun k : σ →₀ ℕ ↦ coeff k G * ∏ i, x i ^ k i) :
    seriesSum (F + G) x = seriesSum F x + seriesSum G x := by
  simp only [seriesSum, map_add, add_mul]
  exact hF.tsum_add hG

/-- At a point where two power series converge absolutely, the sum of their product is the product
of their sums. -/
theorem seriesSum_mul {F G : MvPowerSeries σ ℝ} {x : σ → ℝ}
    (hF : Summable fun k : σ →₀ ℕ ↦ coeff k F * ∏ i, x i ^ k i)
    (hG : Summable fun k : σ →₀ ℕ ↦ coeff k G * ∏ i, x i ^ k i) :
    seriesSum (F * G) x = seriesSum F x * seriesSum G x := by
  classical
  have product := summable_mul_of_summable_norm (R := ℝ) (f := fun k ↦ coeff k F * ∏ i, x i ^ k i)
    (g := fun k ↦ coeff k G * ∏ i, x i ^ k i) hF.abs hG.abs
  refine (tsum_congr fun k ↦ ?_).trans
    (hF.tsum_mul_tsum_eq_tsum_sum_antidiagonal hG product).symm
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hp]
  simp only [_root_.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

theorem seriesSum_monomial (d : σ →₀ ℕ) (c : ℝ) (x : σ → ℝ) :
    seriesSum (monomial d c) x = c * ∏ i, x i ^ d i := by
  classical
  rw [seriesSum, tsum_eq_single d fun k hk ↦ by rw [coeff_monomial, ite_eq_right hk, zero_mul],
    coeff_monomial, ite_eq_left rfl]

theorem seriesSum_X (i : σ) (x : σ → ℝ) : seriesSum (X i) x = x i := by
  classical
  rw [X, seriesSum_monomial, one_mul]
  simp [Finsupp.single_apply, pow_ite]

theorem seriesSum_algebraMap (c : ℝ) (x : σ → ℝ) :
    seriesSum (algebraMap ℝ (MvPowerSeries σ ℝ) c) x = c := by
  rw [show algebraMap ℝ (MvPowerSeries σ ℝ) c = monomial 0 c from rfl, seriesSum_monomial]
  simp

/-- The sum of a power series is a sum over words. -/
private theorem tsum_wordCoeff (F : MvPowerSeries σ ℝ) (x : σ → ℝ) :
    ∑' w, wordCoeff F w * ∏ j, x (w.2 j) = seriesSum F x := by
  rw [seriesSum, ← wordOf_injective.tsum_eq fun w hw ↦ ?_]
  · refine tsum_congr fun k ↦ ?_
    rw [wordCoeff_wordOf, prod_letters, content_wordOf]
  · by_contra h
    exact hw (by simp only [wordCoeff_eq_zero F h, zero_mul])

/-- The sum of a power series that is absolutely summable with the radius `r` has a convergent
expansion into homogeneous parts on the ball of this radius. -/
private theorem hasFPowerSeriesOnBall_seriesSum {F : MvPowerSeries σ ℝ} {r : ℝ≥0} (hr : 0 < r)
    (h : Summable fun d : σ →₀ ℕ ↦ |coeff d F| * (r : ℝ) ^ d.degree) :
    HasFPowerSeriesOnBall (seriesSum F) (wordSeries (wordCoeff F)) 0 r := by
  have sum : Summable fun w ↦ |wordCoeff F w| * (r : ℝ) ^ w.1 := by
    refine (wordOf_injective.summable_iff fun w hw ↦ ?_).mp (h.congr fun k ↦ ?_)
    · rw [wordCoeff_eq_zero F hw, abs_zero, zero_mul]
    · rw [Function.comp_apply, wordCoeff_wordOf, ← degree_content, content_wordOf]
  exact (hasFPowerSeriesOnBall_wordSeries hr sum).congr fun x _ ↦ tsum_wordCoeff F x

/-- The sum of a power series that is absolutely summable with the radius `r` is analytic on the
open polydisc of this radius. -/
theorem analyticOnNhd_seriesSum {F : MvPowerSeries σ ℝ} {r : ℝ}
    (h : Summable fun d : σ →₀ ℕ ↦ |coeff d F| * r ^ d.degree) :
    AnalyticOnNhd ℝ (seriesSum F) (Metric.ball 0 r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.mpr hr]
    exact analyticOnNhd_empty
  · lift r to ℝ≥0 using hr.le
    have := (hasFPowerSeriesOnBall_seriesSum (by exact_mod_cast hr) h).analyticOnNhd
    rwa [Metric.eball_coe] at this

/-- The sum of a convergent power series is analytic at the origin. -/
theorem analyticAt_seriesSum {F : MvPowerSeries σ ℝ} (hF : F ∈ convergentSeries σ) :
    AnalyticAt ℝ (seriesSum F) 0 := by
  obtain ⟨r, hr, h⟩ := hF
  exact analyticOnNhd_seriesSum h 0 (Metric.mem_ball_self hr)

/-- A convergent power series whose sum vanishes near the origin is zero. -/
theorem eq_zero_of_seriesSum_eventuallyEq {F : MvPowerSeries σ ℝ} (hF : F ∈ convergentSeries σ)
    (zero : seriesSum F =ᶠ[𝓝 0] 0) : F = 0 := by
  classical
  obtain ⟨r, hr, h⟩ := hF
  lift r to ℝ≥0 using hr.le
  have series : HasFPowerSeriesAt 0 (wordSeries (wordCoeff F)) (0 : σ → ℝ) :=
    (hasFPowerSeriesOnBall_seriesSum (by exact_mod_cast hr) h).hasFPowerSeriesAt.congr zero
  -- the homogeneous parts are polynomials that vanish at all points
  have poly (n : ℕ) : ∑ w : Fin n → σ,
      MvPolynomial.monomial (content ⟨n, w⟩) (wordCoeff F ⟨n, w⟩) = 0 := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [map_sum, map_zero, ← series.apply_eq_zero n y, wordSeries_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    exact congrArg _ (prod_letters y ⟨n, w⟩).symm
  ext k
  have part := congrArg (fun P ↦ P.coeff k) (poly (wordOf k).1)
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single (wordOf k).2 (fun w _ ne ↦ ?_) (by simp),
    MvPolynomial.coeff_monomial] at part
  · rw [map_zero, ← wordCoeff_wordOf F k]
    simpa [content_wordOf] using part
  · rw [MvPolynomial.coeff_monomial]
    split_ifs with e
    · refine wordCoeff_eq_zero F ?_
      rintro ⟨k', hk'⟩
      rw [← hk', content_wordOf] at e
      subst e
      exact ne (eq_of_heq (Sigma.ext_iff.mp hk').2).symm
    · rfl

/-- Grouping the words does not change the sum. -/
private theorem seriesSum_groupWords {A : (Σ n : ℕ, Fin n → σ) → ℝ} {r : ℝ}
    (h : Summable fun w ↦ |A w| * r ^ w.1) {x : σ → ℝ} (hx : ‖x‖ ≤ r) :
    seriesSum (groupWords A) x = ∑' w, A w * ∏ j, x (w.2 j) := by
  rw [← (HasSum.tsum_fiberwise (summable_word h hx).hasSum content).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [coeff_groupWords, ← tsum_mul_right]
  refine tsum_congr fun w ↦ ?_
  rw [prod_letters, show content w.1 = k from w.2]

/-- Near the origin, every function that is analytic there is the sum of a convergent power
series. -/
theorem exists_seriesSum_eventuallyEq {f : (σ → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ F ∈ convergentSeries σ, seriesSum F =ᶠ[𝓝 0] f := by
  classical
  obtain ⟨p, R, hp⟩ := hf
  -- the coefficient of a word is the value of the multilinear map at the basis vectors
  let A (w : Σ n : ℕ, Fin n → σ) : ℝ := p w.1 fun j ↦ Pi.single (w.2 j) 1
  have expand (n : ℕ) (x : σ → ℝ) :
      p n (fun _ ↦ x) = ∑ w : Fin n → σ, A ⟨n, w⟩ * ∏ j, x (w j) := by
    have split : x = ∑ i, x i • Pi.single i (1 : ℝ) := pi_eq_sum_univ' x
    calc p n (fun _ ↦ x) = p n fun _ ↦ ∑ i, x i • Pi.single i (1 : ℝ) := by rw [← split]
      _ = _ := by
        rw [ContinuousMultilinearMap.map_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
  have bound (w : Σ n : ℕ, Fin n → σ) : |A w| ≤ ‖p w.1‖ := by
    refine ((p w.1).le_opNorm _).trans_eq ?_
    simp only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one]
  obtain ⟨ρ, pos, lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hρ : 0 < (ρ : ℝ) := by exact_mod_cast pos
  obtain ⟨r, hr, le, card⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ Fintype.card σ * r ≤ ρ := by
    refine ⟨ρ / (Fintype.card σ + 1), by positivity, div_le_self hρ.le (by simp), ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have sum : Summable fun w ↦ |A w| * r ^ w.1 := by
    refine (summable_sigma_of_nonneg fun w ↦ by positivity).mpr
      ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩
    refine .of_nonneg_of_le (fun n ↦ tsum_nonneg fun w ↦ by positivity) (fun n ↦ ?_)
      (p.summable_norm_mul_pow (lt.trans_le hp.r_le))
    rw [tsum_fintype]
    calc ∑ w : Fin n → σ, |A ⟨n, w⟩| * r ^ n ≤ ∑ _w : Fin n → σ, ‖p n‖ * r ^ n :=
          Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right (bound ⟨n, w⟩) (by positivity)
      _ = ‖p n‖ * (Fintype.card σ * r) ^ n := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
          ring
      _ ≤ ‖p n‖ * (ρ : ℝ) ^ n := by gcongr
  refine ⟨groupWords A, groupWords_mem hr sum, ?_⟩
  filter_upwards [Metric.ball_mem_nhds 0 hr] with x hx
  have small : ‖x‖ < r := mem_ball_zero_iff.mp hx
  have mem : x ∈ Metric.eball (0 : σ → ℝ) R := by
    refine Metric.mem_eball.mpr (lt_trans ?_ lt)
    rw [edist_zero_right]
    exact_mod_cast small.trans_le le
  rw [seriesSum_groupWords sum small.le]
  refine HasSum.unique ((summable_word sum small.le).hasSum.sigma fun n ↦ hasSum_fintype _) ?_
  have := hp.hasSum mem
  simpa only [expand, zero_add] using this

end Series

/-! ### Changes of the variables -/

section Rename

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- The value of a monomial in the variables that are the images of an injective map. -/
private theorem prod_pow_embDomain (e : σ ↪ τ) (x : τ → ℝ) (k : σ →₀ ℕ) :
    ∏ j, x j ^ k.embDomain e j = ∏ i, x (e i) ^ k i := by
  rw [← Finsupp.prod_fintype (k.embDomain e) (fun j n ↦ x j ^ n) fun _ ↦ pow_zero _,
    Finsupp.prod_embDomain, Finsupp.prod_fintype k (fun i n ↦ x (e i) ^ n) fun _ ↦ pow_zero _]

/-- If the variables of a power series `F` are regarded as some of the variables of a larger set,
then the sum of the resulting series at `x` is the sum of `F` at the corresponding coordinates of
`x`. -/
theorem seriesSum_rename (e : σ ↪ τ) (F : MvPowerSeries σ ℝ) (x : τ → ℝ) :
    seriesSum (rename e F) x = seriesSum F fun i ↦ x (e i) := by
  rw [seriesSum, ← (Finsupp.embDomain_injective e).tsum_eq fun d hd ↦ ?_]
  · refine tsum_congr fun k ↦ ?_
    rw [coeff_embDomain_rename, prod_pow_embDomain]
  · by_contra h
    refine hd ?_
    simp only
    rw [coeff_rename_eq_zero, zero_mul]
    rintro ⟨k, rfl⟩
    exact h ⟨k, Finsupp.embDomain_eq_mapDomain e k⟩

/-- If some of the variables of a power series are set to zero, then the sum of the resulting series
is the sum of the original one at the points where the corresponding coordinates vanish. -/
theorem seriesSum_killCompl (e : σ ↪ τ) (F : MvPowerSeries τ ℝ) {x : τ → ℝ}
    (hx : ∀ j ∉ Set.range e, x j = 0) :
    seriesSum (killCompl e F) (fun i ↦ x (e i)) = seriesSum F x := by
  rw [eq_comm, seriesSum, ← (Finsupp.embDomain_injective e).tsum_eq fun d hd ↦ ?_]
  · refine tsum_congr fun k ↦ ?_
    rw [coeff_killCompl, prod_pow_embDomain]
  · refine (Finsupp.mem_range_embDomain_iff e d).mpr fun j hj ↦ ?_
    by_contra h
    refine hd ?_
    simp only
    rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    rw [hx j h, zero_pow (Finsupp.mem_support_iff.mp hj)]

end Rename

end Resolution
