module

public import Resolution.Analysis.Growth
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Division of exponential functions by monic polynomials

Let `p_l(t) = t ^ d + ∑ l_j t ^ j` be the monic polynomial with the lower coefficients `l`, where
`|l_j| ≤ 1`. This file constructs for every natural number `n` a smooth function `q_n(l, t)`
(`waveQuotient`) such that `exp (i n t) - p_l(t) q_n(l, t)` is a polynomial of degree less than `d`
on the interval `[-3, 3]` (`exp_sub_waveQuotient`), and such that all derivatives of `q_n` grow at
most polynomially in `n` (`polynomialGrowth_waveQuotient`).

If a circle around the interval does not meet the roots of `p_l`, then the integral over the circle
of `exp (i n z) / (2 π i p_l(z) (z - t))` is such a quotient. The exponential function is bounded
on the circle if the circle is above the line `Im z = -2 / (n + 1)`. Among `d + 1` concentric
circles whose lowest points are between the lines `Im z = -1 / (n + 1)` and `Im z = -2 / (n + 1)`
there is one with a distance of at least `1 / (2 (d + 1) (n + 1))` from every root. On this circle
`|p_l|` is at least `(2 (d + 1) (n + 1)) ^ (-d)` (`exists_contour`). The same circle can be used for
all coefficients in a small cube whose size is a constant times a negative power of `n + 1`. The
function `q_n` is the sum of these integrals with the weights of a smooth partition of unity for the
cubes.

The estimates for the derivatives follow from one fact. The integrand is a fixed function of
temperate growth in the coefficients, in `t`, in the point `z` of the circle and in finitely many
further parameters (`contourKernel`), and all parameters are bounded by a polynomial in `n`.
-/

@[expose] public section

noncomputable section

open Function Set
open scoped ContDiff Real

namespace Resolution

/-! ### Two auxiliary smooth functions -/

/-- A smooth function with support in `[-1, 1]` whose translates by the integers have the sum
one. -/
def unitBump (x : ℝ) : ℝ := Real.smoothTransition (x + 1) - Real.smoothTransition x

theorem unitBump_eq_zero {x : ℝ} (hx : 1 ≤ |x|) : unitBump x = 0 := by
  rcases le_abs.mp hx with h | h
  · rw [unitBump, Real.smoothTransition.one_of_one_le h,
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  · rw [unitBump, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

theorem contDiff_unitBump : ContDiff ℝ ∞ unitBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

@[fun_prop]
theorem hasTemperateGrowth_unitBump : unitBump.HasTemperateGrowth := by
  refine HasCompactSupport.hasTemperateGrowth ?_ contDiff_unitBump
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx ↦ ?_
  refine unitBump_eq_zero ?_
  by_contra! lt
  exact hx (abs_le.mp lt.le)

/-- For `|x| ≤ M` the translates of the bump function by the integers from `-M` to `M` have the sum
one at `x`. -/
theorem sum_unitBump {x : ℝ} {M : ℕ} (hx : |x| ≤ M) :
    ∑ i ∈ Finset.range (2 * M + 1), unitBump (x + M - i) = 1 := by
  have step (i : ℕ) : unitBump (x + M - i) =
      Real.smoothTransition (x + M + 1 - i) - Real.smoothTransition (x + M + 1 - (i + 1 : ℕ)) := by
    rw [unitBump]
    congr 2
    · ring
    · push_cast
      ring
  simp only [step]
  rw [Finset.sum_range_sub' fun i : ℕ ↦ Real.smoothTransition (x + M + 1 - i)]
  have := abs_le.mp hx
  rw [Real.smoothTransition.one_of_one_le (by push_cast; linarith),
    Real.smoothTransition.zero_of_nonpos (by push_cast; linarith), sub_zero]

/-- A smooth function on the complex plane which is equal to `1 / w` for `1 ≤ ‖w‖`. -/
def smoothInv (w : ℂ) : ℂ :=
  (‖w‖ ^ 2 + (1 - Real.smoothTransition (2 * ‖w‖ ^ 2 - 1)))⁻¹ • (starRingEnd ℂ) w

theorem smoothInv_eq {w : ℂ} (hw : 1 ≤ ‖w‖) : smoothInv w = w⁻¹ := by
  rw [smoothInv, Real.smoothTransition.one_of_one_le (by nlinarith), sub_self, add_zero,
    Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.real_smul, mul_comm]

@[fun_prop]
theorem hasTemperateGrowth_smoothInv : smoothInv.HasTemperateGrowth := by
  have cut : HasTemperateGrowth fun w : ℂ ↦ 1 - Real.smoothTransition (2 * ‖w‖ ^ 2 - 1) := by
    refine HasCompactSupport.hasTemperateGrowth ?_ ?_
    · refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun w hw ↦ ?_
      rw [mem_closedBall_zero_iff, not_le] at hw
      rw [Real.smoothTransition.one_of_one_le (by nlinarith), sub_self]
    · exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul (hasTemperateGrowth_norm_sq ℂ).1).sub contDiff_const))
  have conj : HasTemperateGrowth fun w : ℂ ↦ (starRingEnd ℂ) w :=
    Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth
  refine HasTemperateGrowth.fun_smul (hasTemperateGrowth_inv
    ((hasTemperateGrowth_norm_sq ℂ).fun_add cut) one_half_pos fun w ↦ ?_) conj
  have le := Real.smoothTransition.le_one (2 * ‖w‖ ^ 2 - 1)
  rcases le_total (2 * ‖w‖ ^ 2 - 1) 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos h]
    nlinarith [sq_nonneg ‖w‖]
  · linarith

/-! ### Monic polynomials on the complex plane -/

variable {d : ℕ}

/-- The value at the complex number `z` of the monic polynomial of degree `d` with the real lower
coefficients `l`. -/
def complexMonic (l : Fin d → ℝ) (z : ℂ) : ℂ := z ^ d + ∑ j, (l j : ℂ) * z ^ (j : ℕ)

/-- A monic polynomial of degree `d` is a product of `d` linear factors over the complex numbers. -/
private theorem exists_complexMonic_eq_prod (l : Fin d → ℝ) :
    ∃ a : Fin d → ℂ, ∀ z, complexMonic l z = ∏ i, (z - a i) := by
  let q : Polynomial ℂ := .X ^ d + ∑ j : Fin d, .C (l j : ℂ) * .X ^ (j : ℕ)
  have small := Polynomial.degree_sum_fin_lt fun j ↦ (l j : ℂ)
  have monic : q.Monic := Polynomial.monic_X_pow_add small
  have degree : q.natDegree = d := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.natDegree_X_pow]
  have split : q.Splits := IsAlgClosed.splits _
  have card : Fintype.card (Fin d) = Fintype.card q.roots := by
    rw [Multiset.card_coe, ← split.natDegree_eq_card_roots, degree, Fintype.card_fin]
  let e := Fintype.equivOfCardEq card
  refine ⟨fun i ↦ (e i : ℂ), fun z ↦ ?_⟩
  have value : complexMonic l z = q.eval z := by
    simp only [complexMonic, q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [value, split.eval_eq_prod_roots_of_monic monic, ← Multiset.map_univ]
  exact (e.prod_comp fun a ↦ z - (a : ℂ)).symm

/-! ### The contours -/

/-- The centre of the contours for the frequency `n`. -/
def contourCentre (n : ℕ) : ℂ := ⟨0, 5 * (n + 1)⟩

/-- The radius of the contour with the number `i ≤ d` for the frequency `n`. The lowest point of the
contour has the imaginary part `-(1 + i / (d + 1)) / (n + 1)`. -/
def contourRadius (d n i : ℕ) : ℝ := 5 * (n + 1) + (1 + i / (d + 1)) / (n + 1)

private theorem exists_contourRadius_eq {d n i : ℕ} (hi : i ≤ d) :
    ∃ h : ℝ, contourRadius d n i = 5 * (n + 1) + h ∧ 1 ≤ (n + 1) * h ∧ (n + 1) * h ≤ 2 ∧
      0 < h ∧ h ≤ 2 := by
  have pos : (0 : ℝ) < n + 1 := by positivity
  have le : (i : ℝ) / (d + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hi.trans (Nat.le_succ d)
  have nonneg : (0 : ℝ) ≤ (i : ℝ) / (d + 1) := by positivity
  have eq : (n + 1 : ℝ) * ((1 + i / (d + 1)) / (n + 1)) = 1 + i / (d + 1) := by field_simp
  refine ⟨_, rfl, by rw [eq]; linarith, by rw [eq]; linarith, by positivity, ?_⟩
  rw [div_le_iff₀ pos]
  have : (0 : ℝ) ≤ n := by positivity
  linarith

variable {n i : ℕ} {z : ℂ}

private theorem norm_contourCentre : ‖contourCentre n‖ = 5 * (n + 1) := by
  have : contourCentre n = ((5 * (n + 1) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [contourCentre]
  rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- The absolute values of the points of the contours are at most `12 (n + 1)`. -/
private theorem norm_le_of_mem_contour (hi : i ≤ d)
    (hz : ‖z - contourCentre n‖ = contourRadius d n i) : ‖z‖ ≤ 12 * (n + 1) := by
  obtain ⟨h, hR, -, -, -, h2⟩ := exists_contourRadius_eq (n := n) hi
  have tri : ‖z‖ ≤ ‖z - contourCentre n‖ + ‖contourCentre n‖ := by
    simpa using norm_add_le (z - contourCentre n) (contourCentre n)
  rw [hz, hR, norm_contourCentre] at tri
  have : (0 : ℝ) ≤ n := by positivity
  linarith

/-- The exponential function with the frequency `n` is bounded on the contours. -/
private theorem norm_exp_le_of_mem_contour (hi : i ≤ d)
    (hz : ‖z - contourCentre n‖ = contourRadius d n i) :
    ‖Complex.exp (n * z * Complex.I)‖ ≤ Real.exp 2 := by
  obtain ⟨h, hR, -, h2, h3, -⟩ := exists_contourRadius_eq (n := n) hi
  have im := Complex.abs_im_le_norm (z - contourCentre n)
  rw [hz, hR, Complex.sub_im] at im
  have low : -h ≤ z.im := by
    have := (abs_le.mp im).1
    simp only [contourCentre] at this
    linarith
  have re : (n * z * Complex.I).re = -(n * z.im) := by simp
  rw [Complex.norm_exp, re]
  refine Real.exp_le_exp.mpr ?_
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith

/-- The interval `[-3, 3]` is in the interior of the contours, and its points have a distance of at
least `1 / (14 (n + 1))` from the contours. -/
private theorem contour_dist_real (hi : i ≤ d) {t : ℝ} (ht : |t| ≤ 3) :
    ‖(t : ℂ) - contourCentre n‖ < contourRadius d n i ∧
      1 ≤ 14 * (n + 1) * (contourRadius d n i - ‖(t : ℂ) - contourCentre n‖) := by
  obtain ⟨h, hR, h1, -, h3, h2⟩ := exists_contourRadius_eq (n := n) hi
  have sq : ‖(t : ℂ) - contourCentre n‖ ^ 2 = t ^ 2 + (5 * (n + 1)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [contourCentre]
    ring
  have t2 : t ^ 2 ≤ 9 := by
    have := abs_le.mp ht
    nlinarith
  have n0 : (0 : ℝ) ≤ n := by positivity
  have w0 := norm_nonneg ((t : ℂ) - contourCentre n)
  have key : 1 ≤ (contourRadius d n i - ‖(t : ℂ) - contourCentre n‖) *
      (contourRadius d n i + ‖(t : ℂ) - contourCentre n‖) := by
    have : (contourRadius d n i - ‖(t : ℂ) - contourCentre n‖) *
        (contourRadius d n i + ‖(t : ℂ) - contourCentre n‖) =
          contourRadius d n i ^ 2 - ‖(t : ℂ) - contourCentre n‖ ^ 2 := by ring
    rw [this, sq, hR]
    nlinarith
  have R0 : 0 < contourRadius d n i := by rw [hR]; positivity
  have lt : ‖(t : ℂ) - contourCentre n‖ < contourRadius d n i := by
    by_contra! le
    have : (contourRadius d n i - ‖(t : ℂ) - contourCentre n‖) *
      (contourRadius d n i + ‖(t : ℂ) - contourCentre n‖) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  refine ⟨lt, key.trans ?_⟩
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  rw [hR] at lt ⊢
  linarith

/-- For every monic polynomial of degree `d` with real lower coefficients and every frequency `n`,
the absolute value of the polynomial is at least `(2 (d + 1) (n + 1)) ^ (-d)` on one of the `d + 1`
contours. In the proof the distance of this contour from every root is at least
`1 / (2 (d + 1) (n + 1))`. -/
theorem exists_contour (l : Fin d → ℝ) (n : ℕ) : ∃ i ≤ d, ∀ z : ℂ,
    ‖z - contourCentre n‖ = contourRadius d n i →
      (2 * (d + 1) * (n + 1) : ℝ)⁻¹ ^ d ≤ ‖complexMonic l z‖ := by
  obtain ⟨a, ha⟩ := exists_complexMonic_eq_prod l
  have pos : (0 : ℝ) < 2 * (d + 1) * (n + 1) := by positivity
  -- every root is close to at most one of the contours
  have far : ∃ i : Fin (d + 1), ∀ k : Fin d, (2 * (d + 1) * (n + 1) : ℝ)⁻¹ ≤
      |‖a k - contourCentre n‖ - contourRadius d n i| := by
    by_contra! close
    choose f hf using close
    obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have h₁ := hf i
    have h₂ := hf j
    rw [eq] at h₁
    have gap : contourRadius d n i - contourRadius d n j =
        2 * ((i : ℝ) - j) * (2 * (d + 1) * (n + 1) : ℝ)⁻¹ := by
      rw [contourRadius, contourRadius]
      field_simp
      ring
    have one : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      have : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr fun h ↦ ne (Fin.ext (by exact_mod_cast h)))
      exact_mod_cast this
    have large : 2 * (2 * (d + 1) * (n + 1) : ℝ)⁻¹ ≤
        |contourRadius d n i - contourRadius d n j| := by
      rw [gap, abs_mul, abs_mul, abs_two, abs_of_pos (inv_pos.mpr pos)]
      have := inv_pos.mpr pos
      nlinarith
    have tri : |contourRadius d n i - contourRadius d n j| ≤
        |‖a (f j) - contourCentre n‖ - contourRadius d n i| +
          |‖a (f j) - contourCentre n‖ - contourRadius d n j| := by
      rw [abs_sub_comm ‖a (f j) - contourCentre n‖ (contourRadius d n i)]
      exact abs_sub_le _ _ _
    linarith
  obtain ⟨i, hi⟩ := far
  refine ⟨i, Nat.lt_succ_iff.mp i.2, fun z hz ↦ ?_⟩
  rw [ha, norm_prod]
  calc (2 * (d + 1) * (n + 1) : ℝ)⁻¹ ^ d = ∏ _k : Fin d, (2 * (d + 1) * (n + 1) : ℝ)⁻¹ := by simp
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ (inv_pos.mpr pos).le) fun k _ ↦ (hi k).trans ?_
      rw [← hz, abs_sub_comm]
      have := abs_norm_sub_norm_le (z - contourCentre n) (a k - contourCentre n)
      rwa [sub_sub_sub_cancel_right] at this

/-- The scale for the frequency `n`. All parameters of the contours and of the cells in the space of
the coefficients are bounded by powers of this number. -/
def contourScale (d n : ℕ) : ℕ := 24 * (d + 1) * (n + 1) ^ 2

private theorem cast_contourScale : (contourScale d n : ℝ) = 24 * (d + 1) * (n + 1) ^ 2 := by
  simp [contourScale]

private theorem one_le_contourScale : (1 : ℝ) ≤ contourScale d n := by
  exact_mod_cast Nat.succ_le_of_lt (by rw [contourScale]; positivity)

/-- If a monic polynomial is not small on a contour, then the same is true for all polynomials with
nearby coefficients. -/
private theorem one_le_scale_mul_norm {l l₀ : Fin d → ℝ}
    (near : ∀ j, |l j - l₀ j| ≤ ((contourScale d n : ℝ) ^ (d + 1))⁻¹) (hz : ‖z‖ ≤ 12 * (n + 1))
    (large : (2 * (d + 1) * (n + 1) : ℝ)⁻¹ ^ d ≤ ‖complexMonic l₀ z‖) :
    1 ≤ (contourScale d n : ℝ) ^ d * ‖complexMonic l z‖ := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = contourScale d n := ⟨_, rfl⟩
  have T1 : 1 ≤ T := hT ▸ one_le_contourScale
  have T0 : 0 < T := by linarith
  have n0 : (0 : ℝ) ≤ n := by positivity
  have d0 : (0 : ℝ) ≤ d := by positivity
  have dT : 24 * (d : ℝ) ≤ T := by
    rw [hT, cast_contourScale]
    nlinarith [mul_nonneg d0 n0, mul_nonneg (mul_nonneg d0 n0) n0, mul_nonneg n0 n0]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 12 * (n + 1) := ⟨_, rfl⟩
  have r12 : 12 ≤ r := by rw [hr]; linarith
  rw [← hr] at hz
  rw [← hT] at near ⊢
  have main : r ^ d ≤ T ^ d * ‖complexMonic l₀ z‖ := by
    calc r ^ d = T ^ d * (2 * (d + 1) * (n + 1) : ℝ)⁻¹ ^ d := by
          rw [← mul_pow, hT, cast_contourScale, hr]
          congr 1
          field_simp
          ring
      _ ≤ _ := by gcongr
  have diff : ‖complexMonic l₀ z - complexMonic l z‖ ≤ d * ((T ^ (d + 1))⁻¹ * r ^ d) := by
    have : complexMonic l₀ z - complexMonic l z = ∑ j, ((l₀ j - l j : ℝ) : ℂ) * z ^ (j : ℕ) := by
      simp only [complexMonic, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_mul,
        Complex.ofReal_sub]
    rw [this]
    refine (norm_sum_le_of_le _ (f := fun j ↦ ((l₀ j - l j : ℝ) : ℂ) * z ^ (j : ℕ))
      (n := fun _ ↦ (T ^ (d + 1))⁻¹ * r ^ d) fun j _ ↦ ?_).trans (by simp)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    refine mul_le_mul (near j) ?_ (by positivity) (by positivity)
    exact (pow_le_pow_left₀ (norm_nonneg z) hz _).trans
      (pow_le_pow_right₀ (by linarith) j.2.le)
  have diff' : T ^ d * ‖complexMonic l₀ z - complexMonic l z‖ ≤ d / T * r ^ d := by
    calc _ ≤ T ^ d * (d * ((T ^ (d + 1))⁻¹ * r ^ d)) := by gcongr
      _ = _ := by
        rw [pow_succ]
        field_simp
  have tri : T ^ d * ‖complexMonic l₀ z‖ ≤
      T ^ d * ‖complexMonic l₀ z - complexMonic l z‖ + T ^ d * ‖complexMonic l z‖ := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa using norm_add_le (complexMonic l₀ z - complexMonic l z) (complexMonic l z)
  have small : (d : ℝ) / T ≤ 1 / 24 := by
    rw [div_le_div_iff₀ T0 (by norm_num)]
    linarith
  have rd : 1 ≤ r ^ d * (1 - d / T) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have : r ≤ r ^ d := le_self_pow₀ (by linarith) hd.ne'
      nlinarith
  linarith

/-! ### The integrand -/

/-- The integrand of the contour integrals as a function of temperate growth in all variables. The
parameters are the amplitude `a`, the point `z` of the contour, the scale `T`, and the centre of the
cell multiplied by `T ^ (d + 1)`. For points `z` with a sufficient distance from `t` and from the
roots of the polynomial `p` with the lower coefficients `l`, the value is a weight times
`a / (p(z) (z - t))`. -/
def contourKernel (l : Fin d → ℝ) (t : ℝ) (q : ℂ × ℂ × ℝ × (Fin d → ℝ)) : ℂ :=
  (∏ j, unitBump (q.2.2.1 ^ (d + 1) * l j - q.2.2.2 j)) •
    (q.1 * (q.2.2.1 ^ d • smoothInv (q.2.2.1 ^ d • complexMonic l q.2.1)) *
      (q.2.2.1 • smoothInv (q.2.2.1 • (q.2.1 - t))))

private theorem hasTemperateGrowth_contourKernel {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {l : X → Fin d → ℝ} {t : X → ℝ} {q : X → ℂ × ℂ × ℝ × (Fin d → ℝ)}
    (hl : l.HasTemperateGrowth) (ht : t.HasTemperateGrowth) (hq : q.HasTemperateGrowth) :
    HasTemperateGrowth fun x ↦ contourKernel (l x) (t x) (q x) := by
  have ha : HasTemperateGrowth fun x ↦ (q x).1 := hasTemperateGrowth_fst hq
  have hq₂ := hasTemperateGrowth_snd hq
  have hz : HasTemperateGrowth fun x ↦ (q x).2.1 := hasTemperateGrowth_fst hq₂
  have hq₃ := hasTemperateGrowth_snd hq₂
  have hT : HasTemperateGrowth fun x ↦ (q x).2.2.1 := hasTemperateGrowth_fst hq₃
  have hk (j : Fin d) : HasTemperateGrowth fun x ↦ (q x).2.2.2 j :=
    hasTemperateGrowth_apply (hasTemperateGrowth_snd hq₃) j
  have hl' (j : Fin d) : HasTemperateGrowth fun x ↦ l x j := hasTemperateGrowth_apply hl j
  have hp : HasTemperateGrowth fun x ↦ complexMonic (l x) (q x).2.1 := by
    unfold complexMonic
    refine (hz.fun_pow d).fun_add (HasTemperateGrowth.sum fun j _ ↦ ?_)
    exact (Complex.hasTemperateGrowth_ofReal.comp (hl' j)).fun_mul (hz.fun_pow j)
  have cells : HasTemperateGrowth fun x ↦
      ∏ j, unitBump ((q x).2.2.1 ^ (d + 1) * l x j - (q x).2.2.2 j) :=
    hasTemperateGrowth_prod fun j _ ↦ hasTemperateGrowth_unitBump.comp
      (((hT.fun_pow (d + 1)).fun_mul (hl' j)).fun_sub (hk j))
  have first : HasTemperateGrowth fun x ↦
      (q x).2.2.1 ^ d • smoothInv ((q x).2.2.1 ^ d • complexMonic (l x) (q x).2.1) :=
    (hT.fun_pow d).fun_smul (hasTemperateGrowth_smoothInv.comp ((hT.fun_pow d).fun_smul hp))
  have second : HasTemperateGrowth fun x ↦
      (q x).2.2.1 • smoothInv ((q x).2.2.1 • ((q x).2.1 - (t x : ℂ))) :=
    hT.fun_smul (hasTemperateGrowth_smoothInv.comp
      (hT.fun_smul (hz.fun_sub (Complex.hasTemperateGrowth_ofReal.comp ht))))
  exact cells.fun_smul ((ha.fun_mul first).fun_mul second)

private theorem contourKernel_eq {l : Fin d → ℝ} {t T : ℝ} {a : ℂ} {k : Fin d → ℝ} (hT : 0 < T)
    (h₁ : 1 ≤ T ^ d * ‖complexMonic l z‖) (h₂ : 1 ≤ T * ‖z - t‖) :
    contourKernel l t (a, z, T, k) = (∏ j, unitBump (T ^ (d + 1) * l j - k j)) •
      (a * (complexMonic l z)⁻¹ * (z - t)⁻¹) := by
  have hT' : 0 < T ^ d := by positivity
  rw [contourKernel]
  simp only
  rw [smoothInv_eq (by rwa [norm_smul, Real.norm_of_nonneg hT'.le]),
    smoothInv_eq (by rwa [norm_smul, Real.norm_of_nonneg hT.le]), smul_inv₀, smul_inv₀,
    smul_inv_smul₀ hT'.ne', smul_inv_smul₀ hT.ne']

/-- The path in the space of the parameters of the integrand which belongs to a contour and to a
cell. The first component is the value of the exponential function with the frequency `n`,
multiplied by the derivative of the contour and by `1 / (2 π i)`. -/
def contourPath (n i : ℕ) (k : Fin d → ℝ) (θ : ℝ) : ℂ × ℂ × ℝ × (Fin d → ℝ) :=
  ((2 * π * Complex.I)⁻¹ * (deriv (circleMap (contourCentre n) (contourRadius d n i)) θ *
      Complex.exp (n * circleMap (contourCentre n) (contourRadius d n i) θ * Complex.I)),
    circleMap (contourCentre n) (contourRadius d n i) θ, contourScale d n, k)

private theorem contDiff_contourPath (n i : ℕ) (k : Fin d → ℝ) :
    ContDiff ℝ ∞ (contourPath n i k) := by
  have circle (c : ℂ) (R : ℝ) : ContDiff ℝ ∞ (circleMap c R) := contDiff_circleMap c R
  have deriv : ContDiff ℝ ∞ fun θ ↦
      deriv (circleMap (contourCentre n) (contourRadius d n i)) θ := by
    simp only [deriv_circleMap]
    exact (circle _ _).mul contDiff_const
  refine ContDiff.prodMk (contDiff_const.mul (deriv.mul ?_))
    ((circle _ _).prodMk contDiff_const)
  exact ((contDiff_const.mul (circle _ _)).mul contDiff_const).cexp

private theorem norm_circle (hi : i ≤ d) (θ : ℝ) :
    ‖circleMap (contourCentre n) (contourRadius d n i) θ - contourCentre n‖ =
      contourRadius d n i := by
  obtain ⟨h, hR, -, -, h3, -⟩ := exists_contourRadius_eq (n := n) hi
  rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by rw [hR]; positivity)]

private theorem norm_contourPath_le (hi : i ≤ d) {k : Fin d → ℝ}
    (hk : ∀ j, |k j| ≤ (contourScale d n : ℝ) ^ (d + 1)) (θ : ℝ) :
    ‖contourPath n i k θ‖ ≤ (contourScale d n : ℝ) ^ (d + 1) := by
  have T1 : (1 : ℝ) ≤ contourScale d n := one_le_contourScale
  have le : (contourScale d n : ℝ) ≤ (contourScale d n : ℝ) ^ (d + 1) :=
    le_self_pow₀ T1 (Nat.succ_ne_zero d)
  have n0 : (0 : ℝ) ≤ n := by positivity
  have d0 : (0 : ℝ) ≤ d := by positivity
  have big : 24 * (n + 1 : ℝ) ≤ contourScale d n := by
    rw [cast_contourScale]
    nlinarith [mul_nonneg d0 n0, mul_nonneg (mul_nonneg d0 n0) n0, mul_nonneg n0 n0]
  have mem := norm_circle (n := n) hi θ
  obtain ⟨h, hR, -, -, h3, h4⟩ := exists_contourRadius_eq (n := n) hi
  have R0 : 0 ≤ contourRadius d n i := by rw [hR]; positivity
  refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩⟩
  · refine le_trans ?_ le
    have e2 : Real.exp 2 ≤ 9 := by
      have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [this]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have six : ‖(2 * π * Complex.I : ℂ)⁻¹‖ ≤ 1 / 6 := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.pi_gt_three])
    have exp := norm_exp_le_of_mem_contour hi mem
    have der : ‖deriv (circleMap (contourCentre n) (contourRadius d n i)) θ‖ ≤ 7 * (n + 1) := by
      rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_nonneg R0,
        hR]
      linarith
    have all := mul_le_mul six (mul_le_mul der (exp.trans e2) (norm_nonneg _) (by positivity))
      (by positivity) (by norm_num)
    rw [← norm_mul, ← norm_mul] at all
    exact all.trans (by linarith)
  · refine le_trans ?_ le
    exact (norm_le_of_mem_contour hi mem).trans (by linarith)
  · simpa [contourPath] using le
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr hk

/-! ### The quotient of an exponential function -/

/-- The number of cells in every coordinate direction is twice this number plus one. -/
def cellScale (d n : ℕ) : ℕ := contourScale d n ^ (d + 1)

private theorem cast_cellScale : (cellScale d n : ℝ) = (contourScale d n : ℝ) ^ (d + 1) := by
  simp [cellScale]

/-- The index set for the cells which cover the cube `[-1, 1] ^ d` in the space of the
coefficients. -/
def contourCells (d n : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ ↦ Finset.range (2 * cellScale d n + 1)

/-- The centre of a cell, multiplied by the number `cellScale d n`. -/
def cellCentre (n : ℕ) (k : Fin d → ℕ) (j : Fin d) : ℝ := k j - cellScale d n

private theorem abs_cellCentre_le {k : Fin d → ℕ} (hk : k ∈ contourCells d n) (j : Fin d) :
    |cellCentre n k j| ≤ (contourScale d n : ℝ) ^ (d + 1) := by
  have mem := Finset.mem_range.mp (Fintype.mem_piFinset.mp hk j)
  have le : (k j : ℝ) ≤ 2 * cellScale d n := by exact_mod_cast Nat.lt_succ_iff.mp mem
  have nonneg : (0 : ℝ) ≤ k j := Nat.cast_nonneg _
  rw [← cast_cellScale, cellCentre, abs_le]
  constructor <;> linarith

/-- The number of the contour which is used in a cell. It has a positive distance from the roots of
the polynomials whose coefficients are in the cell. -/
def cellContour (n : ℕ) (k : Fin d → ℕ) : ℕ :=
  Classical.choose (exists_contour (fun j ↦ ((contourScale d n : ℝ) ^ (d + 1))⁻¹ *
    cellCentre n k j) n)

private theorem cellContour_le (n : ℕ) (k : Fin d → ℕ) : cellContour n k ≤ d :=
  (Classical.choose_spec (exists_contour (fun j ↦ ((contourScale d n : ℝ) ^ (d + 1))⁻¹ *
    cellCentre n k j) n)).1

/-- A smooth function of `l` and `t`. For `|l j| ≤ 1` and `|t| ≤ 3` it is a quotient of the
exponential function with the frequency `n` by the monic polynomial with the lower coefficients `l`
(`exp_sub_waveQuotient`). It is a sum of contour integrals, one for every cell in the space of the
coefficients. -/
def waveQuotient (n : ℕ) (l : Fin d → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ contourCells d n, ∫ θ in (0)..(2 * π),
    contourKernel l t (contourPath n (cellContour n k) (cellCentre n k) θ)

/-- **Polynomial growth of the quotients of exponential functions.** Let the lower coefficients `l`
of a family of monic polynomials be functions of temperate growth of a parameter, and let `η` be a
smooth function of the parameter and of the variable with compact support. Then the products of `η`
with the smooth quotients of the exponential functions form a sequence of polynomial growth in the
frequency. -/
theorem polynomialGrowth_waveQuotient {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : E → Fin d → ℝ} (hl : l.HasTemperateGrowth) {η : E × ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (supp : HasCompactSupport η) :
    PolynomialGrowth fun n q ↦ η q • waveQuotient n (l q.1) q.2 := by
  have temperate : HasTemperateGrowth fun x : (E × ℝ) × ℂ × ℂ × ℝ × (Fin d → ℝ) ↦
      η x.1 • contourKernel (l x.1.1) x.1.2 x.2 := by
    have first := hasTemperateGrowth_fst (HasTemperateGrowth.id'
      (E := (E × ℝ) × ℂ × ℂ × ℝ × (Fin d → ℝ)))
    refine HasTemperateGrowth.fun_smul ((supp.hasTemperateGrowth hη).comp first)
      (hasTemperateGrowth_contourKernel (hl.comp (hasTemperateGrowth_fst first))
        (hasTemperateGrowth_snd first) (hasTemperateGrowth_snd HasTemperateGrowth.id'))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 24 * (d + 1) := ⟨_, rfl⟩
  have scale (n e : ℕ) : (contourScale d n : ℝ) ^ e = K ^ e * (n + 1) ^ (2 * e) := by
    rw [cast_contourScale, mul_pow, hK, ← pow_mul]
  have three : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have growth := polynomialGrowth_sum_integral temperate supp.isCompact
    (fun x hx p ↦ by simp only [image_eq_zero_of_notMem_tsupport hx, zero_smul]) (contourCells d)
    (γ := fun n k ↦ contourPath n (cellContour n k) (cellCentre n k))
    (fun n k ↦ contDiff_contourPath _ _ _) 0 (2 * π)
    (C := 3 ^ d * K ^ ((d + 1) * (d + 1))) (m := 2 * ((d + 1) * (d + 1))) ?_ ?_
  · convert! growth using 3 with n q
    simp only [waveQuotient, Finset.smul_sum, intervalIntegral.integral_smul]
  · intro n
    have T1 : (1 : ℝ) ≤ contourScale d n := one_le_contourScale
    rw [mul_assoc, ← scale]
    simp only [contourCells, Fintype.card_piFinset, Finset.card_range, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [cast_cellScale]
    have one : (1 : ℝ) ≤ (contourScale d n : ℝ) ^ (d + 1) := one_le_pow₀ T1
    calc (2 * (contourScale d n : ℝ) ^ (d + 1) + 1) ^ d
        ≤ (3 * (contourScale d n : ℝ) ^ (d + 1)) ^ d := by
          refine pow_le_pow_left₀ (by positivity) (by linarith) d
      _ = 3 ^ d * (contourScale d n : ℝ) ^ ((d + 1) * d) := by rw [mul_pow, pow_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ T1 ?_) (by positivity)
          exact Nat.mul_le_mul_left _ (Nat.le_succ d)
  · intro n k hk θ _
    have T1 : (1 : ℝ) ≤ contourScale d n := one_le_contourScale
    rw [mul_assoc, ← scale]
    refine (norm_contourPath_le (cellContour_le n k) (abs_cellCentre_le hk) θ).trans ?_
    refine (pow_le_pow_right₀ T1 (Nat.le_mul_of_pos_left (d + 1) (Nat.succ_pos d))).trans ?_
    exact le_mul_of_one_le_left (by positivity) three

/-! ### Interpolation at `d` points -/

/-- The point with the number `i` for the interpolation of polynomials of degree less than `d`. -/
def divisionNode (d : ℕ) (i : Fin d) : ℝ := (i : ℕ) / (d + 1)

theorem abs_divisionNode_le (i : Fin d) : |divisionNode d i| ≤ 1 := by
  rw [divisionNode, abs_of_nonneg (by positivity), div_le_one (by positivity)]
  exact_mod_cast (i.2.trans (Nat.lt_succ_self d)).le

/-- The polynomial of degree less than `d` which is one at the point with the number `i` and zero at
the other points. -/
def nodeBasis (d : ℕ) (i : Fin d) : Polynomial ℝ := Lagrange.basis Finset.univ (divisionNode d) i

/-- The value at `t` of the polynomial which belongs to the point with the number `i`. -/
def nodeWeight (d : ℕ) (t : ℝ) (i : Fin d) : ℝ := (nodeBasis d i).eval t

private theorem injective_divisionNode : Injective (divisionNode d) := by
  intro i j h
  have pos : (0 : ℝ) < d + 1 := by positivity
  rw [divisionNode, divisionNode, div_left_inj₀ pos.ne'] at h
  exact Fin.ext (by exact_mod_cast h)

theorem natDegree_nodeBasis_lt (i : Fin d) : (nodeBasis d i).natDegree < d := by
  have pos : 0 < d := i.pos
  rw [nodeBasis, Lagrange.natDegree_basis (injective_divisionNode.injOn) (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  exact Nat.sub_lt pos one_pos

/-- The power `t ^ m` for `m < d` is determined by its values at the points. -/
theorem pow_eq_sum_nodeWeight {m : ℕ} (hm : m < d) (t : ℝ) :
    t ^ m = ∑ i, nodeWeight d t i * divisionNode d i ^ m := by
  have := Lagrange.eq_interpolate (s := Finset.univ) (v := divisionNode d)
    (f := (.X ^ m : Polynomial ℝ)) injective_divisionNode.injOn
    (by rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]; exact_mod_cast hm)
  have value := congrArg (Polynomial.eval t) this
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at value
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    at value
  rw [value]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The difference quotient of a monic polynomial. -/
private def complexSlope (l : Fin d → ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  ∑ i ∈ Finset.range d, z ^ i * (t : ℂ) ^ (d - 1 - i) +
    ∑ j, (l j : ℂ) * ∑ i ∈ Finset.range j, z ^ i * (t : ℂ) ^ ((j : ℕ) - 1 - i)

private theorem complexSlope_mul (l : Fin d → ℝ) (z : ℂ) (t : ℝ) :
    complexSlope l z t * (z - t) = complexMonic l z - complexMonic l t := by
  rw [complexSlope, add_mul, geom_sum₂_mul, Finset.sum_mul, complexMonic, complexMonic,
    add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, geom_sum₂_mul, mul_sub]

private theorem continuous_complexSlope (l : Fin d → ℝ) (t : ℝ) :
    Continuous fun z ↦ complexSlope l z t := by
  unfold complexSlope
  fun_prop

/-- The difference quotient is a polynomial of degree less than `d` in the second variable. -/
private theorem complexSlope_eq_sum (l : Fin d → ℝ) (z : ℂ) (t : ℝ) :
    complexSlope l z t = ∑ i, (nodeWeight d t i : ℂ) * complexSlope l z (divisionNode d i) := by
  have power {m : ℕ} (hm : m < d) : (t : ℂ) ^ m =
      ∑ i, (nodeWeight d t i : ℂ) * (divisionNode d i : ℂ) ^ m := by
    have := congrArg (fun x : ℝ ↦ (x : ℂ)) (pow_eq_sum_nodeWeight hm t)
    push_cast at this
    exact this
  have geometric {m : ℕ} (hm : m ≤ d) : ∑ i ∈ Finset.range m, z ^ i * (t : ℂ) ^ (m - 1 - i) =
      ∑ k, (nodeWeight d t k : ℂ) *
        ∑ i ∈ Finset.range m, z ^ i * (divisionNode d k : ℂ) ^ (m - 1 - i) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.mp hi
    rw [power (show m - 1 - i < d by lia), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [complexSlope, mul_add, Finset.sum_add_distrib]
  congr 1
  · exact geometric le_rfl
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := geometric j.2.le
    simp only [Finset.mul_sum] at this
    rw [← Finset.mul_sum, this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### The division of the exponential functions -/

private theorem continuous_contourPath_fst (n i : ℕ) (k : Fin d → ℝ) :
    Continuous fun θ ↦ (contourPath n i k θ).1 :=
  continuous_fst.comp (contDiff_contourPath n i k).continuous

private theorem continuous_contourPath_snd (n i : ℕ) (k : Fin d → ℝ) :
    Continuous fun θ ↦ (contourPath n i k θ).2.1 :=
  (continuous_fst.comp continuous_snd).comp (contDiff_contourPath n i k).continuous

/-- The points of the contours have a distance of at least `1 / contourScale d n` from the real
points of the interval `[-3, 3]`. -/
private theorem one_le_mul_norm_sub (hi : i ≤ d) {t : ℝ} (ht : |t| ≤ 3)
    (hz : ‖z - contourCentre n‖ = contourRadius d n i) : 1 ≤ contourScale d n * ‖z - t‖ := by
  obtain ⟨-, h⟩ := contour_dist_real (n := n) hi ht
  have n0 : (0 : ℝ) ≤ n := by positivity
  have d0 : (0 : ℝ) ≤ d := by positivity
  have le : contourRadius d n i - ‖(t : ℂ) - contourCentre n‖ ≤ ‖z - t‖ := by
    have := norm_sub_norm_le (z - contourCentre n) (t - contourCentre n)
    rwa [sub_sub_sub_cancel_right, hz] at this
  refine h.trans (mul_le_mul ?_ le ?_ (by positivity))
  · rw [cast_contourScale]
    nlinarith [mul_nonneg d0 n0, mul_nonneg (mul_nonneg d0 n0) n0, mul_nonneg n0 n0]
  · by_contra! neg
    have : 14 * (n + 1 : ℝ) * (contourRadius d n i - ‖(t : ℂ) - contourCentre n‖) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) neg.le
    linarith

/-- Cauchy's integral formula for the exponential function on the contours. -/
private theorem integral_contour_eq_exp (hi : i ≤ d) (k : Fin d → ℝ) {t : ℝ} (ht : |t| ≤ 3) :
    ∫ θ in (0)..(2 * π), (contourPath n i k θ).1 * ((contourPath n i k θ).2.1 - t)⁻¹ =
      Complex.exp (n * t * Complex.I) := by
  have diff : Differentiable ℂ fun z : ℂ ↦ Complex.exp (n * z * Complex.I) := by fun_prop
  have mem : (t : ℂ) ∈ Metric.ball (contourCentre n) (contourRadius d n i) := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (contour_dist_real hi ht).1
  have cauchy := (diff.diffContOnCl
    (s := Metric.ball (contourCentre n) (contourRadius d n i)))
      |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul mem
  rw [← cauchy, circleIntegral, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [contourPath, smul_eq_mul]
  ring

private theorem exp_sub_integral_eq (hi : i ≤ d) (k : Fin d → ℝ) {l : Fin d → ℝ}
    (ne : ∀ z, ‖z - contourCentre n‖ = contourRadius d n i → complexMonic l z ≠ 0) {t : ℝ}
    (ht : |t| ≤ 3) :
    Complex.exp (n * t * Complex.I) - complexMonic l t *
      ∫ θ in (0)..(2 * π), (contourPath n i k θ).1 *
        (complexMonic l (contourPath n i k θ).2.1)⁻¹ * ((contourPath n i k θ).2.1 - t)⁻¹ =
      ∫ θ in (0)..(2 * π), (contourPath n i k θ).1 *
        (complexMonic l (contourPath n i k θ).2.1)⁻¹ *
          complexSlope l (contourPath n i k θ).2.1 t := by
  have mem (θ : ℝ) : ‖(contourPath n i k θ).2.1 - contourCentre n‖ = contourRadius d n i :=
    norm_circle hi θ
  have cont : Continuous (complexMonic l) := by
    unfold complexMonic
    fun_prop
  have ca := continuous_contourPath_fst n i k
  have cz := continuous_contourPath_snd n i k
  have cp : Continuous fun θ ↦ (complexMonic l (contourPath n i k θ).2.1)⁻¹ :=
    (cont.comp cz).inv₀ fun θ ↦ ne _ (mem θ)
  have apart (θ : ℝ) : (contourPath n i k θ).2.1 - (t : ℂ) ≠ 0 := by
    intro zero
    have := one_le_mul_norm_sub hi ht (mem θ)
    rw [zero, norm_zero, mul_zero] at this
    linarith
  have ct : Continuous fun θ ↦ ((contourPath n i k θ).2.1 - (t : ℂ))⁻¹ :=
    (cz.sub continuous_const).inv₀ apart
  have sub := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
    ((ca.mul ct).intervalIntegrable 0 (2 * π))
    (((continuous_const (y := complexMonic l t)).mul ((ca.mul cp).mul ct)).intervalIntegrable
      0 (2 * π))
  simp only [Pi.mul_apply] at sub
  rw [← integral_contour_eq_exp hi k ht, ← intervalIntegral.integral_const_mul, ← sub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have slope := complexSlope_mul l (contourPath n i k θ).2.1 t
  have hp := ne _ (mem θ)
  have hs := apart θ
  generalize (contourPath n i k θ).1 = a at *
  generalize (contourPath n i k θ).2.1 = z at *
  field_simp
  linear_combination -a * slope

/-- The sum of the weights of the cells is one. -/
private theorem sum_contourCells {l : Fin d → ℝ} (hl : ∀ j, |l j| ≤ 1) :
    ∑ k ∈ contourCells d n,
      ∏ j, unitBump ((contourScale d n : ℝ) ^ (d + 1) * l j - cellCentre n k j) = 1 := by
  have factor (j : Fin d) : ∑ i ∈ Finset.range (2 * cellScale d n + 1),
      unitBump ((contourScale d n : ℝ) ^ (d + 1) * l j - ((i : ℝ) - cellScale d n)) = 1 := by
    have le : |(contourScale d n : ℝ) ^ (d + 1) * l j| ≤ cellScale d n := by
      rw [abs_mul, abs_of_nonneg (by positivity), cast_cellScale]
      exact mul_le_of_le_one_right (by positivity) (hl j)
    rw [← sum_unitBump le]
    exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring
  have := Finset.prod_univ_sum (fun _ : Fin d ↦ Finset.range (2 * cellScale d n + 1))
    fun j i ↦ unitBump ((contourScale d n : ℝ) ^ (d + 1) * l j - ((i : ℝ) - cellScale d n))
  simp only [factor, Finset.prod_const_one] at this
  exact this.symm

/-- **Division of the exponential functions.** For lower coefficients `l` in `[-1, 1]` the
difference of the exponential function with the frequency `n` and the product of the monic
polynomial with the smooth quotient is a polynomial of degree less than `d` on the interval
`[-3, 3]`: it is determined by its values at `d` points. -/
theorem exp_sub_waveQuotient {l : Fin d → ℝ} (hl : ∀ j, |l j| ≤ 1) (n : ℕ) {t : ℝ} (ht : |t| ≤ 3) :
    Complex.exp (n * t * Complex.I) - complexMonic l t * waveQuotient n l t =
      ∑ i, (nodeWeight d t i : ℂ) * (Complex.exp (n * divisionNode d i * Complex.I) -
        complexMonic l (divisionNode d i) * waveQuotient n l (divisionNode d i)) := by
  have T0 : (0 : ℝ) < contourScale d n := zero_lt_one.trans_le one_le_contourScale
  obtain ⟨w, hw⟩ : ∃ w : (Fin d → ℕ) → ℝ, w = fun k ↦
    ∏ j, unitBump ((contourScale d n : ℝ) ^ (d + 1) * l j - cellCentre n k j) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : (Fin d → ℕ) → ℝ → ℂ, J = fun k t ↦ ∫ θ in (0)..(2 * π),
      (contourPath n (cellContour n k) (cellCentre n k) θ).1 *
        (complexMonic l (contourPath n (cellContour n k) (cellCentre n k) θ).2.1)⁻¹ *
          complexSlope l (contourPath n (cellContour n k) (cellCentre n k) θ).2.1 t := ⟨_, rfl⟩
  -- on the contour of a cell with positive weight the polynomial is not small
  have large (k : Fin d → ℕ) (hk : w k ≠ 0) (z : ℂ)
      (hz : ‖z - contourCentre n‖ = contourRadius d n (cellContour n k)) :
      1 ≤ (contourScale d n : ℝ) ^ d * ‖complexMonic l z‖ := by
    have spec := (Classical.choose_spec (exists_contour (fun j ↦
      ((contourScale d n : ℝ) ^ (d + 1))⁻¹ * cellCentre n k j) n)).2 z hz
    refine one_le_scale_mul_norm (fun j ↦ ?_) (norm_le_of_mem_contour (cellContour_le n k) hz) spec
    have pos : (0 : ℝ) < (contourScale d n : ℝ) ^ (d + 1) := by positivity
    have ne : unitBump ((contourScale d n : ℝ) ^ (d + 1) * l j - cellCentre n k j) ≠ 0 := by
      rw [hw] at hk
      exact Finset.prod_ne_zero_iff.mp hk j (Finset.mem_univ j)
    have lt : |(contourScale d n : ℝ) ^ (d + 1) * l j - cellCentre n k j| ≤ 1 := by
      by_contra! gt
      exact ne (unitBump_eq_zero gt.le)
    have eq : l j - ((contourScale d n : ℝ) ^ (d + 1))⁻¹ * cellCentre n k j =
        ((contourScale d n : ℝ) ^ (d + 1))⁻¹ *
          ((contourScale d n : ℝ) ^ (d + 1) * l j - cellCentre n k j) := by
      field_simp
    rw [eq, abs_mul, abs_of_pos (inv_pos.mpr pos)]
    exact mul_le_of_le_one_right (inv_pos.mpr pos).le lt
  have ne (k : Fin d → ℕ) (hk : w k ≠ 0) (z : ℂ)
      (hz : ‖z - contourCentre n‖ = contourRadius d n (cellContour n k)) :
      complexMonic l z ≠ 0 := by
    intro zero
    have := large k hk z hz
    rw [zero, norm_zero, mul_zero] at this
    linarith
  -- the part which belongs to one cell
  have cell (k : Fin d → ℕ) {t : ℝ} (ht : |t| ≤ 3) :
      w k * Complex.exp (n * t * Complex.I) - complexMonic l t * ∫ θ in (0)..(2 * π),
        contourKernel l t (contourPath n (cellContour n k) (cellCentre n k) θ) = w k * J k t := by
    by_cases hk : w k = 0
    · have zero (θ : ℝ) : contourKernel l t (contourPath n (cellContour n k) (cellCentre n k) θ) =
          0 := by
        simp only [hw] at hk
        simp only [contourKernel, contourPath]
        rw [hk, zero_smul]
      simp [hk, zero]
    · have value (θ : ℝ) :
          contourKernel l t (contourPath n (cellContour n k) (cellCentre n k) θ) = w k *
            ((contourPath n (cellContour n k) (cellCentre n k) θ).1 *
              (complexMonic l (contourPath n (cellContour n k) (cellCentre n k) θ).2.1)⁻¹ *
                ((contourPath n (cellContour n k) (cellCentre n k) θ).2.1 - t)⁻¹) := by
        have mem := norm_circle (n := n) (cellContour_le n k) θ
        rw [hw, ← Complex.real_smul]
        exact contourKernel_eq T0 (large k hk _ mem)
          (one_le_mul_norm_sub (cellContour_le n k) ht mem)
      simp only [value]
      rw [intervalIntegral.integral_const_mul, hJ]
      have := exp_sub_integral_eq (cellContour_le n k) (cellCentre n k) (ne k hk) ht
      linear_combination (w k : ℂ) * this
  have total {t : ℝ} (ht : |t| ≤ 3) :
      Complex.exp (n * t * Complex.I) - complexMonic l t * waveQuotient n l t =
        ∑ k ∈ contourCells d n, w k * J k t := by
    have one : ∑ k ∈ contourCells d n, (w k : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, hw, sum_contourCells hl, Complex.ofReal_one]
    rw [← Finset.sum_congr rfl fun k _ ↦ cell k ht, Finset.sum_sub_distrib, ← Finset.sum_mul, one,
      one_mul, waveQuotient, Finset.mul_sum]
  -- every part is a polynomial
  have part (k : Fin d → ℕ) :
      (w k : ℂ) * J k t = ∑ i, (nodeWeight d t i : ℂ) * (w k * J k (divisionNode d i)) := by
    by_cases hk : w k = 0
    · simp [hk]
    · have cont : Continuous (complexMonic l) := by
        unfold complexMonic
        fun_prop
      have ca := continuous_contourPath_fst n (cellContour n k) (cellCentre n k)
      have cz := continuous_contourPath_snd n (cellContour n k) (cellCentre n k)
      have cp := (cont.comp cz).inv₀ fun θ ↦ ne k hk _ (norm_circle (cellContour_le n k) θ)
      have split : J k t = ∑ i, (nodeWeight d t i : ℂ) * J k (divisionNode d i) := by
        have sum := intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume) (a := 0)
          (b := 2 * π) (s := Finset.univ) (f := fun (i : Fin d) θ ↦ (nodeWeight d t i : ℂ) *
            ((contourPath n (cellContour n k) (cellCentre n k) θ).1 *
              (complexMonic l (contourPath n (cellContour n k) (cellCentre n k) θ).2.1)⁻¹ *
                complexSlope l (contourPath n (cellContour n k) (cellCentre n k) θ).2.1
                  (divisionNode d i)))
          fun i _ ↦ (continuous_const.mul ((ca.mul cp).mul
            ((continuous_complexSlope l (divisionNode d i)).comp cz))).intervalIntegrable _ _
        rw [hJ]
        simp only [← intervalIntegral.integral_const_mul]
        rw [← sum]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [complexSlope_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [split, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [total ht, Finset.sum_congr rfl fun k _ ↦ part k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [total ((abs_divisionNode_le i).trans (by norm_num)), Finset.mul_sum]

end Resolution
