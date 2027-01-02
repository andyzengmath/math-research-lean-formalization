module

public import Resolution.Analysis.FourierParameter
public import Resolution.Analysis.Hadamard
public import Resolution.Monics.Contour
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Division of smooth functions by monic polynomials with parameters

Let `p_l(t) = t ^ d + ∑ l_j t ^ j` be the universal monic polynomial of degree `d`
(`universalMonic`). This file constructs a quotient `monicQuotient l φ` and the coefficients
`monicRemainder l φ` of a remainder for every smooth function `φ` on the line and every
`l : Fin d → ℝ`, such that `φ = p_l Q + R` with a polynomial `R` of degree less than `d`
(`eq_mul_monicQuotient_add`). Both are linear in `φ`. If `l` and `φ` depend smoothly on a parameter
in an open subset of a finite-dimensional space, then the quotient is a smooth function of the
parameter and of the variable (`contDiffOn_monicQuotient`), and the coefficients of the remainder
are smooth functions of the parameter (`contDiffOn_monicRemainder`). This is the theorem of Mather
on the division of smooth functions by monic polynomials, without the statement that the quotient
and the remainder depend continuously on `φ`. In general the quotient and the remainder are not
unique; the functions defined here are one choice.

The proof follows the idea of Mather to divide the exponential functions first. If the absolute
values of the coefficients `l` have a sum of at most one, then all roots of `p_l` are in the closed
unit disc. On the interval `(-3, 3)` the function `φ` is a Fourier series of exponential functions,
and the quotient is the series of the quotients of the exponential functions (`innerQuotient`). It
converges with all derivatives, because the Fourier coefficients decay rapidly, also with
parameters, and the quotients of the exponential functions grow at most polynomially. The remainder
is a polynomial of degree less than `d` on the interval; outside of the interval `[-2, 2]` the
quotient is determined by the remainder, since the polynomial `p_l` has no root there. General
coefficients are reduced to this case by a change of the scale which depends smoothly on `l`
(`rootScale`).
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped ContDiff Real

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- The universal monic polynomial of degree `d`: the value at `t` of the monic polynomial with the
lower coefficients `l`. For a family `p` of functions, `monicFamily p b t` is by definition equal to
`universalMonic (fun j ↦ p j b) t`. -/
def universalMonic (l : Fin d → ℝ) (t : ℝ) : ℝ := t ^ d + ∑ j, l j * t ^ (j : ℕ)

/-- A smooth function on the line which is one on `[-3, 3]` and zero for `|s| ≥ 3.1`. -/
def lineCutoff : ContDiffBump (0 : ℝ) := ⟨3, 31 / 10, by norm_num, by norm_num⟩

private theorem lineCutoff_eq_one {s : ℝ} (hs : |s| ≤ 3) : lineCutoff s = 1 :=
  lineCutoff.one_of_mem_closedBall (by simpa [lineCutoff] using hs)

private theorem lineCutoff_eq_zero {s : ℝ} (hs : 31 / 10 < |s|) : lineCutoff s = 0 :=
  lineCutoff.zero_of_le_dist (by simpa [lineCutoff] using hs.le)

/-! ### The quotient on a bounded interval -/

/-- The quotient of a smooth function on the interval `(-3, 3)` by the monic polynomial with the
lower coefficients `l`: the Fourier series of the product of the function with `lineCutoff`, in
which every exponential function is replaced by its smooth quotient `waveQuotient`. It is a quotient
on `[-3, 3]` if the lower coefficients are in `[-1, 1]` (`sub_mul_innerQuotient`). -/
def innerQuotient (l : Fin d → ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (if n = 0 then 1 else 2) / (2 * π) *
    (fourierCoefficient (fun s ↦ ((lineCutoff s * φ s : ℝ) : ℂ)) n * waveQuotient n l t).re

/-- Near every point the terms of the series for the quotient agree with a rapidly decaying sequence
of smooth functions. -/
private theorem exists_rapidDecay [FiniteDimensional ℝ E] {B : Set E} (opB : IsOpen B)
    {l : E → Fin d → ℝ} (hl : ContDiffOn ℝ ∞ l B) {F : E × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (B ×ˢ univ)) {b₀ : E} (hb : b₀ ∈ B) (t₀ : ℝ) :
    ∃ u : ℕ → E × ℝ → ℝ, RapidDecay u ∧ ∀ᶠ q in 𝓝 (b₀, t₀), ∀ n,
      (if n = 0 then 1 else 2) / (2 * π) *
        (fourierCoefficient (fun s ↦ ((lineCutoff s * F (q.1, s) : ℝ) : ℂ)) n *
          waveQuotient n (l q.1) q.2).re = u n q := by
  obtain ⟨ζ, sζ, oneζ, suppζ⟩ := exists_cutoff
    (inter_mem (opB.mem_nhds hb) (Metric.ball_mem_nhds b₀ one_pos))
  obtain ⟨η, sη, oneη, suppη⟩ := exists_cutoff (Metric.ball_mem_nhds (b₀, t₀) one_pos)
  have compact : HasCompactSupport ζ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall b₀ 1) fun x hx ↦
      Metric.ball_subset_closedBall (suppζ (subset_tsupport ζ hx)).2
  have compact' : HasCompactSupport η := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (b₀, t₀) 1) fun x hx ↦
      Metric.ball_subset_closedBall (suppη (subset_tsupport η hx))
  -- the coefficients and the dividend, cut off in the parameter
  have sl : ContDiff ℝ ∞ fun b ↦ ζ b • l b :=
    contDiff_cutoff_smul opB sζ (suppζ.trans inter_subset_left) hl
  have growth : HasTemperateGrowth fun b ↦ ζ b • l b :=
    (compact.smul_right).hasTemperateGrowth sl
  have sF : ContDiff ℝ ∞ fun q : E × ℝ ↦ ζ q.1 • (lineCutoff q.2 * F q) := by
    refine contDiff_cutoff_smul (opB.prod isOpen_univ) (χ := fun q : E × ℝ ↦ ζ q.1)
      (sζ.comp contDiff_fst) (fun q hq ↦ ?_)
      ((lineCutoff.contDiff.comp contDiff_snd).contDiffOn.mul hF)
    exact ⟨(suppζ (tsupport_comp_subset_preimage ζ continuous_fst hq)).1, mem_univ _⟩
  have suppF : HasCompactSupport fun q : E × ℝ ↦ ((ζ q.1 • (lineCutoff q.2 * F q) : ℝ) : ℂ) := by
    refine HasCompactSupport.intro (compact.isCompact.prod (isCompact_closedBall (0 : ℝ) (31 / 10)))
      fun q hq ↦ ?_
    by_cases h : q.1 ∈ tsupport ζ
    · have far : 31 / 10 < |q.2| := by
        by_contra! le
        exact hq ⟨h, by simpa using le⟩
      rw [lineCutoff_eq_zero far]
      simp
    · rw [image_eq_zero_of_notMem_tsupport h]
      simp
  have decay := rapidDecay_fourierCoefficient (Complex.ofRealCLM.contDiff.comp sF) suppF
    (a := 31 / 10) (by linarith [Real.pi_gt_d2]) fun x s hs ↦ by
      rw [comp_apply, lineCutoff_eq_zero hs]
      simp
  have all := (((decay.comp_right (ContinuousLinearMap.fst ℝ E ℝ)).mul
    (polynomialGrowth_waveQuotient growth sη compact')).comp_left Complex.reCLM).smul
      (w := fun n ↦ (if n = 0 then 1 else 2) / (2 * π)) (c := 1) fun n ↦ ?_
  · refine ⟨_, all, ?_⟩
    have near : ∀ᶠ q : E × ℝ in 𝓝 (b₀, t₀), ζ q.1 = 1 :=
      (continuous_fst.tendsto (b₀, t₀)).eventually oneζ
    filter_upwards [near, oneη] with q h₁ h₂ n
    simp [h₁, h₂]
  · have pos := Real.pi_gt_three
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    split_ifs <;> linarith

/-- The quotient on the interval `(-3, 3)` is a smooth function of the parameter and of the variable
for every smooth family of dividends and every smooth family of monic polynomials. -/
theorem contDiffOn_innerQuotient [FiniteDimensional ℝ E] {B : Set E} (opB : IsOpen B)
    {l : E → Fin d → ℝ} (hl : ContDiffOn ℝ ∞ l B) {F : E × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (B ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun q : E × ℝ ↦ innerQuotient (l q.1) (fun s ↦ F (q.1, s)) q.2)
      (B ×ˢ univ) := by
  rintro ⟨b₀, t₀⟩ ⟨hb, -⟩
  obtain ⟨u, decay, eq⟩ := exists_rapidDecay opB hl hF hb t₀
  refine (decay.contDiff_tsum.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [eq] with q hq
  exact tsum_congr hq

/-- The series for the quotient converges for every smooth dividend. -/
private theorem summable_innerQuotient (l : Fin d → ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    Summable fun n : ℕ ↦ (if n = 0 then 1 else 2) / (2 * π) *
      (fourierCoefficient (fun s ↦ ((lineCutoff s * φ s : ℝ) : ℂ)) n * waveQuotient n l t).re := by
  obtain ⟨u, decay, eq⟩ := exists_rapidDecay (E := ℝ) isOpen_univ (l := fun _ ↦ l)
    contDiff_const.contDiffOn (F := fun q ↦ φ q.2) (hφ.comp contDiff_snd).contDiffOn (mem_univ 0) t
  exact (decay.summable (0, t)).congr fun n ↦ (eq.self_of_nhds n).symm

private theorem continuous_cut {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (n : ℕ) : Continuous fun s ↦
    ((lineCutoff s * φ s : ℝ) : ℂ) * Complex.exp (-(n * s * Complex.I)) := by
  have h₁ := lineCutoff.continuous
  have h₂ := hφ.continuous
  fun_prop

/-- The quotient on the interval `(-3, 3)` is additive in the dividend. -/
private theorem innerQuotient_add (l : Fin d → ℝ) {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) : innerQuotient l (fun s ↦ φ s + ψ s) t =
      innerQuotient l φ t + innerQuotient l ψ t := by
  rw [innerQuotient, innerQuotient, innerQuotient,
    ← (summable_innerQuotient l hφ t).tsum_add (summable_innerQuotient l hψ t)]
  refine tsum_congr fun n ↦ ?_
  have split : fourierCoefficient (fun s ↦ ((lineCutoff s * (φ s + ψ s) : ℝ) : ℂ)) n =
      fourierCoefficient (fun s ↦ ((lineCutoff s * φ s : ℝ) : ℂ)) n +
        fourierCoefficient (fun s ↦ ((lineCutoff s * ψ s : ℝ) : ℂ)) n := by
    rw [fourierCoefficient, fourierCoefficient, fourierCoefficient, ← intervalIntegral.integral_add
      ((continuous_cut hφ n).intervalIntegrable _ _) ((continuous_cut hψ n).intervalIntegrable _ _)]
    congr 1
    ext s
    push_cast
    ring
  rw [split, add_mul, Complex.add_re, mul_add]

/-- The quotient on the interval `(-3, 3)` commutes with multiplication by a real number. -/
private theorem innerQuotient_mul (l : Fin d → ℝ) (c : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    innerQuotient l (fun s ↦ c * φ s) t = c * innerQuotient l φ t := by
  rw [innerQuotient, innerQuotient, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have pull : fourierCoefficient (fun s ↦ ((lineCutoff s * (c * φ s) : ℝ) : ℂ)) n =
      c * fourierCoefficient (fun s ↦ ((lineCutoff s * φ s : ℝ) : ℂ)) n := by
    rw [fourierCoefficient, fourierCoefficient, ← intervalIntegral.integral_const_mul]
    congr 1
    ext s
    push_cast
    ring
  rw [pull, mul_assoc, Complex.re_ofReal_mul]
  ring

/-- **The remainder is a polynomial.** For lower coefficients in `[-1, 1]` the difference of a
smooth function and the product of the monic polynomial with the quotient is a polynomial of degree
less than `d` on the interval `[-3, 3]`: it is determined by its values at `d` points. -/
theorem sub_mul_innerQuotient {l : Fin d → ℝ} (hl : ∀ j, |l j| ≤ 1) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {t : ℝ} (ht : |t| ≤ 3) :
    φ t - universalMonic l t * innerQuotient l φ t =
      ∑ i, nodeWeight d t i * (φ (divisionNode d i) -
        universalMonic l (divisionNode d i) * innerQuotient l φ (divisionNode d i)) := by
  have smooth : ContDiff ℝ ∞ fun s ↦ lineCutoff s * φ s := lineCutoff.contDiff.mul hφ
  have real (t : ℝ) : complexMonic l t = universalMonic l t := by
    simp only [complexMonic, universalMonic]
    push_cast
    rfl
  -- the remainder as a series
  have series {t : ℝ} (ht : |t| ≤ 3) : HasSum (fun n : ℕ ↦ (if n = 0 then 1 else 2) / (2 * π) *
      (fourierCoefficient (fun s ↦ ((lineCutoff s * φ s : ℝ) : ℂ)) n *
        (Complex.exp (n * t * Complex.I) - complexMonic l t * waveQuotient n l t)).re)
          (φ t - universalMonic l t * innerQuotient l φ t) := by
    have first := hasSum_fourierCoefficient smooth (a := 31 / 10) (by linarith [Real.pi_gt_d2])
      (fun s hs ↦ by rw [lineCutoff_eq_zero hs, zero_mul]) (t := t)
      (by linarith [Real.pi_gt_three])
    rw [lineCutoff_eq_one ht, one_mul] at first
    refine (first.sub ((summable_innerQuotient l hφ t).hasSum.mul_left
      (universalMonic l t))).congr_fun fun n ↦ ?_
    rw [real, mul_sub, Complex.sub_re, mul_left_comm _ (universalMonic l t : ℂ),
      Complex.re_ofReal_mul]
    ring
  have combined := hasSum_sum fun (i : Fin d) (_ : i ∈ Finset.univ) ↦
    (series ((abs_divisionNode_le i).trans (by norm_num))).mul_left (nodeWeight d t i)
  refine (series ht).unique (combined.congr_fun fun n ↦ ?_)
  rw [exp_sub_waveQuotient hl n ht, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm _ (nodeWeight d t i : ℂ), Complex.re_ofReal_mul]
  ring

/-! ### Coefficients with small absolute values -/

/-- The coefficients of the remainder of the division by a monic polynomial whose lower coefficients
have absolute values with sum at most one. -/
def normalizedRemainder (l : Fin d → ℝ) (φ : ℝ → ℝ) (j : Fin d) : ℝ :=
  ∑ i, (nodeBasis d i).coeff j * (φ (divisionNode d i) -
    universalMonic l (divisionNode d i) * innerQuotient l φ (divisionNode d i))

/-- The quotient of the division by a monic polynomial whose lower coefficients have absolute values
with sum at most one. All roots of this polynomial are in the closed unit disc; therefore the
quotient outside of the interval `(-3, 3)` is determined by the remainder. -/
def normalizedQuotient (l : Fin d → ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if |t| < 3 then innerQuotient l φ t else
    (φ t - ∑ j, normalizedRemainder l φ j * t ^ (j : ℕ)) / universalMonic l t

private theorem sum_normalizedRemainder (l : Fin d → ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    ∑ j, normalizedRemainder l φ j * t ^ (j : ℕ) =
      ∑ i, nodeWeight d t i * (φ (divisionNode d i) -
        universalMonic l (divisionNode d i) * innerQuotient l φ (divisionNode d i)) := by
  simp only [normalizedRemainder, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nodeWeight, Polynomial.eval_eq_sum_range' (natDegree_nodeBasis_lt i),
    ← Fin.sum_univ_eq_sum_range (fun j ↦ (nodeBasis d i).coeff j * t ^ j), Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- A monic polynomial whose lower coefficients have absolute values with sum at most one has no
real root outside of the interval `(-2, 2)`. -/
private theorem universalMonic_ne_zero {l : Fin d → ℝ} (hl : ∑ j, |l j| ≤ 1) {t : ℝ}
    (ht : 2 ≤ |t|) : universalMonic l t ≠ 0 := by
  cases d with
  | zero => simp [universalMonic]
  | succ m =>
    have le : |∑ j, l j * t ^ (j : ℕ)| ≤ |t| ^ m := by
      calc _ ≤ ∑ j, |l j| * |t| ^ m := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith)
              (Nat.lt_succ_iff.mp j.2)) (abs_nonneg _)
        _ ≤ _ := by
            rw [← Finset.sum_mul]
            exact mul_le_of_le_one_left (by positivity) hl
    intro zero
    have eq : t ^ (m + 1) = -∑ j, l j * t ^ (j : ℕ) := by
      rw [universalMonic] at zero
      linarith
    have abs := congrArg abs eq
    rw [abs_neg, abs_pow, pow_succ] at abs
    have pos : 0 < |t| ^ m := by positivity
    nlinarith

private theorem abs_le_one_of_sum {l : Fin d → ℝ} (hl : ∑ j, |l j| ≤ 1) (j : Fin d) : |l j| ≤ 1 :=
  (Finset.single_le_sum (f := fun j ↦ |l j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans hl

/-- Outside of `[-2, 2]` the quotient is determined by the remainder. -/
private theorem normalizedQuotient_eq {l : Fin d → ℝ} (hl : ∑ j, |l j| ≤ 1) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {t : ℝ} (ht : 2 ≤ |t|) : normalizedQuotient l φ t =
      (φ t - ∑ j, normalizedRemainder l φ j * t ^ (j : ℕ)) / universalMonic l t := by
  rw [normalizedQuotient]
  split_ifs with h
  · rw [eq_div_iff (universalMonic_ne_zero hl ht), sum_normalizedRemainder,
      ← sub_mul_innerQuotient (abs_le_one_of_sum hl) hφ h.le]
    ring
  · rfl

private theorem eq_mul_normalizedQuotient_add {l : Fin d → ℝ} (hl : ∑ j, |l j| ≤ 1) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (t : ℝ) : φ t = universalMonic l t * normalizedQuotient l φ t +
      ∑ j, normalizedRemainder l φ j * t ^ (j : ℕ) := by
  by_cases h : |t| < 3
  · rw [normalizedQuotient, ite_eq_left h, sum_normalizedRemainder,
      ← sub_mul_innerQuotient (abs_le_one_of_sum hl) hφ h.le]
    ring
  · have ht : 2 ≤ |t| := by linarith
    rw [normalizedQuotient_eq hl hφ ht, mul_div_cancel₀ _ (universalMonic_ne_zero hl ht)]
    ring

private theorem contDiffOn_normalizedRemainder [FiniteDimensional ℝ E] {B : Set E}
    (opB : IsOpen B) {l : E → Fin d → ℝ} (hl : ContDiffOn ℝ ∞ l B) {F : E × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (B ×ˢ univ)) (j : Fin d) :
    ContDiffOn ℝ ∞ (fun b ↦ normalizedRemainder (l b) (fun s ↦ F (b, s)) j) B := by
  have slice (t : ℝ) : ContDiffOn ℝ ∞ (fun b : E ↦ (b, t)) B :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have coefficient (j : Fin d) : ContDiffOn ℝ ∞ (fun b ↦ l b j) B := contDiffOn_pi.mp hl j
  refine ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul (ContDiffOn.sub ?_ (ContDiffOn.mul ?_ ?_))
  · exact hF.comp (slice _) fun b hb ↦ ⟨hb, mem_univ _⟩
  · exact contDiffOn_const.add (ContDiffOn.sum fun j _ ↦ (coefficient j).mul contDiffOn_const)
  · exact (contDiffOn_innerQuotient opB hl hF).comp (slice _) fun b hb ↦ ⟨hb, mem_univ _⟩

private theorem contDiffOn_normalizedQuotient [FiniteDimensional ℝ E] {B : Set E}
    (opB : IsOpen B) {l : E → Fin d → ℝ} (hl : ContDiffOn ℝ ∞ l B)
    (small : ∀ b ∈ B, ∑ j, |l b j| ≤ 1) {F : E × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (B ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun q : E × ℝ ↦ normalizedQuotient (l q.1) (fun s ↦ F (q.1, s)) q.2)
      (B ×ˢ univ) := by
  have op : IsOpen (B ×ˢ (univ : Set ℝ)) := opB.prod isOpen_univ
  have line (b : E) (hb : b ∈ B) : ContDiff ℝ ∞ fun s ↦ F (b, s) :=
    contDiffOn_univ.mp (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun s _ ↦ ⟨hb, mem_univ _⟩)
  have coefficient (j : Fin d) : ContDiffOn ℝ ∞ (fun q : E × ℝ ↦ l q.1 j) (B ×ˢ univ) :=
    (contDiffOn_pi.mp hl j).comp contDiff_fst.contDiffOn fun q hq ↦ hq.1
  rintro ⟨b₀, t₀⟩ ⟨hb, -⟩
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h : |t₀| < 3
  · refine ((contDiffOn_innerQuotient opB hl hF).contDiffAt
      (op.mem_nhds ⟨hb, mem_univ t₀⟩)).congr_of_eventuallyEq ?_
    have near : ∀ᶠ q : E × ℝ in 𝓝 (b₀, t₀), |q.2| < 3 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds h
    filter_upwards [near] with q hq
    rw [normalizedQuotient, ite_eq_left hq]
  · have far : 2 < |t₀| := by linarith
    have monic : ContDiffOn ℝ ∞ (fun q : E × ℝ ↦ universalMonic (l q.1) q.2) (B ×ˢ univ) :=
      (contDiff_snd.pow d).contDiffOn.add (ContDiffOn.sum fun j _ ↦
        (coefficient j).mul (contDiff_snd.pow _).contDiffOn)
    have part (j : Fin d) : ContDiffOn ℝ ∞ (fun q : E × ℝ ↦ normalizedRemainder (l q.1)
        (fun s ↦ F (q.1, s)) j) (B ×ˢ univ) :=
      (contDiffOn_normalizedRemainder opB hl hF j).comp contDiff_fst.contDiffOn fun q hq ↦ hq.1
    have rest : ContDiffOn ℝ ∞ (fun q : E × ℝ ↦ F q - ∑ j, normalizedRemainder (l q.1)
        (fun s ↦ F (q.1, s)) j * q.2 ^ (j : ℕ)) (B ×ˢ univ) :=
      hF.sub (ContDiffOn.sum fun j _ ↦ (part j).mul (contDiff_snd.pow _).contDiffOn)
    have inside := op.mem_nhds (⟨hb, mem_univ t₀⟩ : (b₀, t₀) ∈ B ×ˢ (univ : Set ℝ))
    refine ((rest.contDiffAt inside).div (monic.contDiffAt inside)
      (universalMonic_ne_zero (small b₀ hb) far.le)).congr_of_eventuallyEq ?_
    have near : ∀ᶠ q : E × ℝ in 𝓝 (b₀, t₀), 2 < |q.2| :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds far
    filter_upwards [near, inside] with q h₁ h₂
    exact normalizedQuotient_eq (small q.1 h₂.1) (line q.1 h₂.1) h₁.le

private theorem normalizedRemainder_add (l : Fin d → ℝ) {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (j : Fin d) : normalizedRemainder l (fun s ↦ φ s + ψ s) j =
      normalizedRemainder l φ j + normalizedRemainder l ψ j := by
  rw [normalizedRemainder, normalizedRemainder, normalizedRemainder, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [innerQuotient_add l hφ hψ]; ring

private theorem normalizedRemainder_mul (l : Fin d → ℝ) (c : ℝ) (φ : ℝ → ℝ) (j : Fin d) :
    normalizedRemainder l (fun s ↦ c * φ s) j = c * normalizedRemainder l φ j := by
  rw [normalizedRemainder, normalizedRemainder, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [innerQuotient_mul]; ring

private theorem normalizedQuotient_add (l : Fin d → ℝ) {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) : normalizedQuotient l (fun s ↦ φ s + ψ s) t =
      normalizedQuotient l φ t + normalizedQuotient l ψ t := by
  rw [normalizedQuotient, normalizedQuotient, normalizedQuotient]
  split_ifs
  · exact innerQuotient_add l hφ hψ t
  · simp only [normalizedRemainder_add l hφ hψ, add_mul, Finset.sum_add_distrib]
    ring

private theorem normalizedQuotient_mul (l : Fin d → ℝ) (c : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    normalizedQuotient l (fun s ↦ c * φ s) t = c * normalizedQuotient l φ t := by
  rw [normalizedQuotient, normalizedQuotient]
  split_ifs
  · exact innerQuotient_mul l c φ t
  · simp only [normalizedRemainder_mul, mul_assoc, ← Finset.mul_sum]
    ring

/-! ### The division operators -/

/-- A number which is larger than the absolute values of all roots of the monic polynomial with the
lower coefficients `l`. It is a smooth function of the coefficients. -/
def rootScale (l : Fin d → ℝ) : ℝ := 1 + d + ∑ j, l j ^ 2

/-- The lower coefficients of the monic polynomial whose roots are the roots of the given polynomial
divided by the number `rootScale l`. -/
def scaledCoefficients (l : Fin d → ℝ) (j : Fin d) : ℝ := l j * (rootScale l)⁻¹ ^ (d - (j : ℕ))

private theorem one_le_rootScale (l : Fin d → ℝ) : 1 ≤ rootScale l := by
  have : 0 ≤ ∑ j, l j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (l j)
  have : (0 : ℝ) ≤ d := by positivity
  rw [rootScale]
  linarith

private theorem rootScale_pos (l : Fin d → ℝ) : 0 < rootScale l :=
  zero_lt_one.trans_le (one_le_rootScale l)

private theorem sum_abs_scaledCoefficients_le (l : Fin d → ℝ) :
    ∑ j, |scaledCoefficients l j| ≤ 1 := by
  have pos := rootScale_pos l
  calc ∑ j, |scaledCoefficients l j| ≤ ∑ j, (1 + l j ^ 2) * (rootScale l)⁻¹ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [scaledCoefficients, abs_mul, abs_of_nonneg (a := (rootScale l)⁻¹ ^ _) (by positivity)]
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · nlinarith [sq_nonneg (|l j| - 1), sq_abs (l j), abs_nonneg (l j)]
        · exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_rootScale l))
            (Nat.sub_ne_zero_of_lt j.2)
    _ = (d + ∑ j, l j ^ 2) * (rootScale l)⁻¹ := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        simp
    _ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one pos, rootScale]
        linarith

private theorem universalMonic_eq (l : Fin d → ℝ) (t : ℝ) : universalMonic l t =
    rootScale l ^ d * universalMonic (scaledCoefficients l) ((rootScale l)⁻¹ * t) := by
  have pos := rootScale_pos l
  rw [universalMonic, universalMonic, mul_add, ← mul_pow, mul_inv_cancel_left₀ pos.ne',
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have split : rootScale l ^ d = rootScale l ^ (d - (j : ℕ)) * rootScale l ^ (j : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel j.2.le]
  rw [scaledCoefficients, split, mul_pow, inv_pow, inv_pow]
  field_simp

/-- **The quotient of the universal division.** The value at `t` of the quotient of the smooth
function `φ` by the monic polynomial with the lower coefficients `l`. For a function `φ` that is not
smooth the formula also gives a number, but this number has no meaning. -/
def monicQuotient (l : Fin d → ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (rootScale l)⁻¹ ^ d * normalizedQuotient (scaledCoefficients l) (fun s ↦ φ (rootScale l * s))
    ((rootScale l)⁻¹ * t)

/-- **The remainder of the universal division.** The coefficient of `t ^ j` in the remainder, a
polynomial of degree less than `d`, of the division of the smooth function `φ` by the monic
polynomial with the lower coefficients `l`. For a function `φ` that is not smooth the formula also
gives a number, but this number has no meaning. -/
def monicRemainder (l : Fin d → ℝ) (φ : ℝ → ℝ) (j : Fin d) : ℝ :=
  (rootScale l)⁻¹ ^ (j : ℕ) *
    normalizedRemainder (scaledCoefficients l) (fun s ↦ φ (rootScale l * s)) j

private theorem contDiff_scaled {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) :
    ContDiff ℝ ∞ fun s ↦ φ (c * s) := hφ.comp (contDiff_const.mul contDiff_id)

/-- **Division of a smooth function by a monic polynomial.** Every smooth function on the line is
the product of the monic polynomial with the quotient plus the remainder. -/
theorem eq_mul_monicQuotient_add (l : Fin d → ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    φ t = universalMonic l t * monicQuotient l φ t +
      ∑ j, monicRemainder l φ j * t ^ (j : ℕ) := by
  have pos := rootScale_pos l
  have key := eq_mul_normalizedQuotient_add (sum_abs_scaledCoefficients_le l)
    (contDiff_scaled hφ (rootScale l)) ((rootScale l)⁻¹ * t)
  rw [mul_inv_cancel_left₀ pos.ne'] at key
  rw [key, universalMonic_eq l t, monicQuotient]
  congr 1
  · rw [inv_pow]
    field_simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [monicRemainder, mul_pow]
    ring

/-- The quotient is additive in the dividend. -/
theorem monicQuotient_add (l : Fin d → ℝ) {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) : monicQuotient l (fun s ↦ φ s + ψ s) t =
      monicQuotient l φ t + monicQuotient l ψ t := by
  rw [monicQuotient, monicQuotient, monicQuotient,
    normalizedQuotient_add _ (contDiff_scaled hφ _) (contDiff_scaled hψ _), mul_add]

/-- The quotient commutes with multiplication of the dividend by a real number. -/
theorem monicQuotient_mul (l : Fin d → ℝ) (c : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    monicQuotient l (fun s ↦ c * φ s) t = c * monicQuotient l φ t := by
  rw [monicQuotient, monicQuotient, normalizedQuotient_mul]
  ring

/-- The remainder is additive in the dividend. -/
theorem monicRemainder_add (l : Fin d → ℝ) {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (j : Fin d) : monicRemainder l (fun s ↦ φ s + ψ s) j =
      monicRemainder l φ j + monicRemainder l ψ j := by
  rw [monicRemainder, monicRemainder, monicRemainder,
    normalizedRemainder_add _ (contDiff_scaled hφ _) (contDiff_scaled hψ _), mul_add]

/-- The remainder commutes with multiplication of the dividend by a real number. -/
theorem monicRemainder_mul (l : Fin d → ℝ) (c : ℝ) (φ : ℝ → ℝ) (j : Fin d) :
    monicRemainder l (fun s ↦ c * φ s) j = c * monicRemainder l φ j := by
  rw [monicRemainder, monicRemainder, normalizedRemainder_mul]
  ring

section Families

variable {B : Set E} {l : E → Fin d → ℝ} {F : E × ℝ → ℝ}

private theorem contDiffOn_rootScale (hl : ContDiffOn ℝ ∞ l B) :
    ContDiffOn ℝ ∞ (fun b ↦ rootScale (l b)) B :=
  contDiffOn_const.add (ContDiffOn.sum fun j _ ↦ (contDiffOn_pi.mp hl j).pow 2)

private theorem contDiffOn_inv_rootScale (hl : ContDiffOn ℝ ∞ l B) :
    ContDiffOn ℝ ∞ (fun b ↦ (rootScale (l b))⁻¹) B :=
  (contDiffOn_rootScale hl).inv fun b _ ↦ (rootScale_pos (l b)).ne'

private theorem contDiffOn_scaledCoefficients (hl : ContDiffOn ℝ ∞ l B) :
    ContDiffOn ℝ ∞ (fun b ↦ scaledCoefficients (l b)) B :=
  contDiffOn_pi.mpr fun j ↦ (contDiffOn_pi.mp hl j).mul ((contDiffOn_inv_rootScale hl).pow _)

private theorem contDiffOn_scaled (hl : ContDiffOn ℝ ∞ l B) (hF : ContDiffOn ℝ ∞ F (B ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun q : E × ℝ ↦ F (q.1, rootScale (l q.1) * q.2)) (B ×ˢ univ) := by
  have scale : ContDiffOn ℝ ∞ (fun q : E × ℝ ↦ rootScale (l q.1)) (B ×ˢ univ) :=
    (contDiffOn_rootScale hl).comp contDiff_fst.contDiffOn fun q hq ↦ hq.1
  exact hF.comp (contDiff_fst.contDiffOn.prodMk (scale.mul contDiff_snd.contDiffOn))
    fun q hq ↦ ⟨hq.1, mem_univ _⟩

/-- **Smoothness of the quotient.** For a smooth family of monic polynomials and a smooth family of
dividends over an open set, the quotient is a smooth function of the parameter and of the
variable. -/
theorem contDiffOn_monicQuotient [FiniteDimensional ℝ E] (opB : IsOpen B) (hl : ContDiffOn ℝ ∞ l B)
    (hF : ContDiffOn ℝ ∞ F (B ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun q : E × ℝ ↦ monicQuotient (l q.1) (fun s ↦ F (q.1, s)) q.2)
      (B ×ˢ univ) := by
  have inverse : ContDiffOn ℝ ∞ (fun q : E × ℝ ↦ (rootScale (l q.1))⁻¹) (B ×ˢ univ) :=
    (contDiffOn_inv_rootScale hl).comp contDiff_fst.contDiffOn fun q hq ↦ hq.1
  have main := contDiffOn_normalizedQuotient opB (contDiffOn_scaledCoefficients hl)
    (fun b _ ↦ sum_abs_scaledCoefficients_le (l b)) (contDiffOn_scaled hl hF)
  exact (inverse.pow d).mul (main.comp (contDiff_fst.contDiffOn.prodMk
    (inverse.mul contDiff_snd.contDiffOn)) fun q hq ↦ ⟨hq.1, mem_univ _⟩)

/-- **Smoothness of the remainder.** For a smooth family of monic polynomials and a smooth family of
dividends over an open set, the coefficients of the remainder are smooth functions of the
parameter. -/
theorem contDiffOn_monicRemainder [FiniteDimensional ℝ E] (opB : IsOpen B) (hl : ContDiffOn ℝ ∞ l B)
    (hF : ContDiffOn ℝ ∞ F (B ×ˢ univ)) (j : Fin d) :
    ContDiffOn ℝ ∞ (fun b ↦ monicRemainder (l b) (fun s ↦ F (b, s)) j) B :=
  ((contDiffOn_inv_rootScale hl).pow _).mul (contDiffOn_normalizedRemainder opB
    (contDiffOn_scaledCoefficients hl) (contDiffOn_scaled hl hF) j)

end Families

end Resolution
