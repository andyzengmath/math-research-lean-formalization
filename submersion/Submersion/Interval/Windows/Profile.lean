module

public import Submersion.Interval.Windows.Stack
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth two-term square partitions on disjoint intervals

The angle is constant near the center and off the half-radius ball.
All derivative estimates use the fixed radius of one collar.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Windows

open Assembly

def bump : ContDiffBump (0:ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩

def outside (t : ℝ) := Real.cos (Real.pi/2 * bump t)
def inside (t : ℝ) := Real.sin (Real.pi/2 * bump t)

theorem smooth_outside : ContDiff ℝ ∞ outside :=
  ((contDiff_const (c := Real.pi/2)).mul bump.contDiff).cos

theorem smooth_inside : ContDiff ℝ ∞ inside :=
  ((contDiff_const (c := Real.pi/2)).mul bump.contDiff).sin

def weight (f : ℝ → ℝ) (z R x : ℝ) := f ((x-z)/R)
abbrev away := weight outside
abbrev near := weight inside

variable {z R K W x : ℝ} {j M : ℕ}

theorem weights_sq (z R x : ℝ) : away z R x ^ 2 + near z R x ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

theorem weights_center (p : 0 < R) (z : ℝ) :
    ∀ᶠ x in 𝓝 z, away z R x = 0 ∧ near z R x = 1 := by
  filter_upwards [Metric.ball_mem_nhds z (show 0 < R/4 by positivity)] with x hx
  have e : bump ((x-z)/R) = 1 := by
    apply bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos p]
    change |x-z| / R ≤ 1/4
    rw [div_le_iff₀ p, ← Real.dist_eq]
    rw [Metric.mem_ball] at hx
    linarith
  simp [away, near, weight, inside, outside, e]

theorem weights_off (p : 0 < R) (far : R/2 ≤ dist x z) :
    away z R x = 1 ∧ near z R x = 0 := by
  have e : bump ((x-z)/R) = 0 := by
    apply bump.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos p, le_div_iff₀ p, ← Real.dist_eq]
    change 1/2 * R ≤ dist x z
    linarith
  simp [away, near, weight, inside, outside, e]

theorem weight_smooth {f : ℝ → ℝ} (s : ContDiff ℝ ∞ f) (z R : ℝ) :
    ContDiff ℝ ∞ (weight f z R) :=
  s.comp (f := fun t ↦ (t-z)/R) (by fun_prop)

def Profile (j : ℕ) (W : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ z R : ℝ, 0 < R → ∀ x, dist x z < R →
    ∀ i ≤ j, ‖iteratedDeriv i (weight f z R) x‖ * R^i ≤ W

theorem profile {f : ℝ → ℝ} (s : ContDiff ℝ ∞ f) (j : ℕ) :
    ∃ W : ℝ, 0 ≤ W ∧ Profile j W f := by
  have bound (i) : ∃ C : ℝ, ∀ t ∈ Icc (-1:ℝ) 1, ‖iteratedDeriv i f t‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn
      (s.continuous_iteratedDeriv (m := i) (by simp)).continuousOn
  choose C c using bound
  refine ⟨∑ i ∈ Finset.range (j+1), |C i|, by positivity, ?_⟩
  intro z R p x hx i hi
  have mem : (x-z)/R ∈ Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    rw [abs_div, abs_of_pos p, div_le_one p, ← Real.dist_eq]
    exact hx.le
  have d (x) : HasDerivAt (fun t ↦ (t-z)/R) R⁻¹ x := by
    simpa only [one_div] using (((hasDerivAt_id' x).sub_const z).div_const R)
  change ‖iteratedDeriv i (f ∘ fun t ↦ (t-z)/R) x‖ * R^i ≤ _
  rw [affine_jet isOpen_univ s.contDiffOn _ _ d i (mem_univ _), norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹ ^ i), inv_pow, mul_right_comm,
    inv_mul_cancel₀ (pow_ne_zero i p.ne'), one_mul]
  exact ((c i _ mem).trans (le_abs_self _)).trans (Finset.single_le_sum
    (f := fun i ↦ |C i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range_succ_iff.mpr hi))

structure Profiles (j : ℕ) (W : ℝ) : Prop where
  pos : 1 ≤ W
  prior : Profile j W outside
  fresh : Profile j W inside

theorem profiles (j : ℕ) : ∃ W, Profiles j W := by
  obtain ⟨A, _, a⟩ := profile smooth_outside j
  obtain ⟨B, _, b⟩ := profile smooth_inside j
  exact ⟨max 1 (max A B), le_max_left _ _,
    fun z R p x hx i hi ↦ (a z R p x hx i hi).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun z R p x hx i hi ↦ (b z R p x hx i hi).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

def cost (j : ℕ) (W K : ℝ) := 2^j*W*K

theorem Profiles.ge (h : Profiles j W) (k : 0 ≤ K) : K ≤ cost j W K := by
  exact le_mul_of_one_le_left k (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) h.pos)

theorem Control.weight {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℝ → V} (s : ContDiffAt ℝ ∞ F x) (h : Control j M K R F x)
    (k : 0 ≤ K) (w : 0 ≤ W) (p : 0 < R) (hx : dist x z < R) (le : j ≤ M)
    {f : ℝ → ℝ} (sc : ContDiff ℝ ∞ f) (b : Profile j W f) :
    Control j M (cost j W K) R (fun t ↦ Windows.weight f z R t • F t) x := by
  intro i hi
  have est (l) (hl : l ≤ i) : ‖iteratedDeriv l F x‖ * R^l ≤ K*R^M := by
    refine (mul_le_mul_of_nonneg_right (h l (hl.trans hi)) (pow_nonneg p.le _)).trans_eq ?_
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel ((hl.trans hi).trans le)]
  have e := weighted_smul (n := i) p
    ((weight_smooth sc z R).contDiffAt.of_le (by simp)) (s.of_le (by simp))
    (fun l hl ↦ b z R p x hx l (hl.trans hi)) est
  apply (mul_le_mul_iff_of_pos_right (pow_pos p i)).mp
  rw [mul_assoc (cost j W K), ← pow_add, Nat.sub_add_cancel (hi.trans le), cost, mul_assoc _ K]
  exact e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) w) (by positivity))

end Submersion.Interval.Windows
