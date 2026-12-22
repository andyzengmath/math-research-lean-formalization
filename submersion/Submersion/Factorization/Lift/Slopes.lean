module

public import Submersion.Factorization.Lift.Amplitude

/-!
# Uniform first derivative bounds for both amplitudes

First differentiate the squared Frobenius norms. Both derivatives needed
as inputs to the homogeneous profile cost at most a constant times speed.
Use the product identity to control the smaller amplitude.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Lift

variable {p q : ℕ} {δ ε x : ℝ} {F : Fin p → Fin q → ℝ → ℝ}

theorem energy_cost {r t : ℝ} (df : ∀ i j, HasDerivAt (F i j) (vel F i j x) x)
    (val : ∀ i j, |F i j x| ≤ r) (speed : ∀ i j, |vel F i j x| ≤ t) :
    |deriv (energy F) x| ≤ count p q * (2 * r * t) := by
  have de := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (df i j).fun_pow 2
  unfold energy
  rw [de.deriv]
  apply sum_bound
  intro i j
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have r0 := (abs_nonneg _).trans (val i j)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (val i j) (by norm_num))
    (speed i j) (abs_nonneg _) (by positivity)

theorem mag_deriv (c : RankOneCurve δ F) (hx : x ∈ Ioo 0 δ) :
    |deriv (mag F) x| ≤ count p q * mag (vel F) x := by
  have cost := energy_cost (df c hx) (entry_le F x) (entry_le (vel F) x)
  have e := (dh (mag_smooth c) hx).fun_pow 2
  have eq : HasDerivAt (energy F) (2 * mag F x * deriv (mag F) x) x := by
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at e
    exact e.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (mag_sq F y).symm)
  have eq2 := eq.deriv
  rw [eq2, abs_mul, abs_mul, abs_of_pos (mag_pos c hx), abs_of_pos (by norm_num : (0:ℝ) < 2)]
    at cost
  apply (mul_le_mul_iff_of_pos_left (mag_pos c hx)).mp
  linarith only [cost]

theorem speed_deriv (h : Tail F δ ε) (hx : x ∈ Ioo 0 ε) :
    |deriv (energy (vel F)) x| ≤ 2 * count p q * mag (vel F) x := by
  have cost := energy_cost (dv h.curve (h.sub hx)) (entry_le (vel F) x) (h.accel x (h.half hx))
  linarith only [cost]

variable [NeZero p] [NeZero q]

theorem target_deriv (h : Tail F δ ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Ioo 0 ε, |deriv (target F) x| ≤ M * mag (vel F) x := by
  obtain ⟨M, lo, b⟩ := profile_bound (scale p q)
  have cp := count_pos (p := p) (q := q)
  have mp : 0 ≤ M := zero_le_one.trans lo
  refine ⟨3 * M * count p q, by positivity, ?_⟩
  intro x hx
  have c := h.curve
  have g := h.sub hx
  have eq := (mix_deriv (scale p q) (dh (mag_smooth c) g)
    (dh (energy_smooth (vel_smooth c)) (on_tail c g)) (mag_pos c g)).deriv
  have bound := b _ (div_nonneg (energy_nonneg (vel F) x) (mag_pos c g).le)
  unfold target
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith only [mul_le_mul bound.1 (mag_deriv c g) (abs_nonneg _) mp,
    mul_le_mul bound.2 (speed_deriv h hx) (abs_nonneg _) mp]

theorem large_deriv (h : Tail F δ ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Ioo 0 ε, |deriv (large F) x| ≤ B := by
  obtain ⟨M, mp, b⟩ := target_deriv h
  have sp : 0 ≤ scale p q := zero_le_one.trans scale_one
  refine ⟨M * scale p q / 2, by positivity, ?_⟩
  intro x hx
  have g := h.sub hx
  have eq : deriv (large F) x = deriv (target F) x / (2 * large F x) :=
    ((dh (target_smooth h.curve) g).sqrt (target_pos h.curve g).ne').deriv
  have p := large_pos h.curve g
  rw [eq, abs_div, abs_of_pos (mul_pos (by norm_num) p), div_le_iff₀ (by positivity)]
  linarith only [b x hx, mul_le_mul_of_nonneg_left (speed_large h.curve g) mp]

theorem slopes (h : Tail F δ ε) : ∃ B : ℝ, ∀ x ∈ Ioo 0 ε,
    |deriv (large F) x| ≤ B ∧ |deriv (small F) x| ≤ B := by
  obtain ⟨B, bp, b⟩ := large_deriv h
  have sp : 0 ≤ scale p q := zero_le_one.trans scale_one
  have cp := count_pos (p := p) (q := q)
  refine ⟨B + count p q * scale p q, ?_⟩
  intro x hx
  have c := h.curve
  have g := h.sub hx
  refine ⟨(b x hx).trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  have prod := (dh (small_smooth c) g).fun_mul (dh (large_smooth c) g)
  have eq : deriv (mag F) x =
      deriv (small F) x * large F x + small F x * deriv (large F) x := by
    apply HasDerivAt.deriv
    apply prod.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds g] with y hy
    exact (amplitudes c hy).symm
  have step : |deriv (small F) x * large F x| ≤
      |deriv (mag F) x| + |small F x * deriv (large F) x| := by
    convert abs_sub (deriv (mag F) x) (small F x * deriv (large F) x) using 2
    rw [eq, add_sub_cancel_right]
  rw [abs_mul, abs_mul, abs_of_pos (small_pos c g), abs_of_pos (large_pos c g)] at step
  apply (mul_le_mul_iff_of_pos_right (large_pos c g)).mp
  linarith only [step, mag_deriv c g, mul_le_mul_of_nonneg_left (speed_large c g) cp.le,
    mul_le_mul_of_nonneg_left (b x hx) (small_pos c g).le,
    mul_le_mul_of_nonneg_right (small_le c g) bp]

end Submersion.Factorization.Lift
