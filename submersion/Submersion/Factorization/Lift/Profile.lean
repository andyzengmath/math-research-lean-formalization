module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Submersion.Factorization.Lift.Choice

/-!
# Smooth amplitudes from a homogeneous function of two variables

The profile is one on the low-speed region and 1 + t at high speed.
The two partial derivatives of h times the profile at e/h are bounded
uniformly for h > 0 and e ≥ 0.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Submersion.Factorization.Lift

def scale (p q : ℕ) := 100 * count p q + 2

def profile (a t : ℝ) := 1 + t * smoothTransition (t - (a - 1))

def mix (a : ℝ) (h e : ℝ → ℝ) (x : ℝ) := h x * profile a (e x / h x)

variable {a x t : ℝ} {h e : ℝ → ℝ} {p q : ℕ}

theorem scale_one [NeZero p] [NeZero q] : 1 ≤ scale p q := by
  unfold scale
  linarith [count_pos (p := p) (q := q)]

theorem profile_smooth (a : ℝ) : ContDiff ℝ ∞ (profile a) :=
  contDiff_const.add (contDiff_id.mul
    (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

theorem profile_low (h : t ≤ a - 1) : profile a t = 1 := by
  simp [profile, smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]

theorem profile_high (h : a ≤ t) : profile a t = 1 + t := by
  simp [profile, smoothTransition.one_of_one_le (show 1 ≤ t - (a - 1) by linarith)]

theorem profile_le (a : ℝ) (ht : 0 ≤ t) : profile a t ≤ 1 + t :=
  add_le_add_right (mul_le_of_le_one_right ht (smoothTransition.le_one _)) _

theorem profile_ge (a : ℝ) (ht : 0 ≤ t) : 1 ≤ profile a t :=
  le_add_of_nonneg_right (mul_nonneg ht (smoothTransition.nonneg _))

theorem speed_le (ha : 1 ≤ a) (ht : 0 ≤ t) : t ≤ a * profile a t := by
  rcases le_total t a with h | h
  · exact h.trans (le_mul_of_one_le_right (by linarith) (profile_ge a ht))
  rw [profile_high h]
  nlinarith

def horizontal (a t : ℝ) := profile a t - t * deriv (profile a) t

theorem profile_bound (a : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t ≥ 0, |horizontal a t| ≤ M ∧ |deriv (profile a) t| ≤ M := by
  have sp := profile_smooth a
  have dc := sp.continuous_deriv (by simp)
  have hc : Continuous (horizontal a) := sp.continuous.sub (continuous_id.mul dc)
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 a) (hc.abs.add dc.abs).continuousOn
  refine ⟨max 1 b, le_max_left _ _, ?_⟩
  intro t ht
  rcases le_or_gt t a with le | high
  · have f := (hb t ⟨ht, le⟩).trans (le_max_right 1 b)
    simp only [Pi.add_apply] at f
    rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at f
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans f,
      (le_add_of_nonneg_left (abs_nonneg _)).trans f⟩
  have d : deriv (profile a) t = 1 := by
    apply HasDerivAt.deriv
    apply ((hasDerivAt_id' t).const_add 1).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds high] with z hz
    exact profile_high (le_of_lt hz)
  simp [horizontal, profile_high high.le, d]

theorem mix_smooth {s : Set ℝ} (a : ℝ) (sh : ContDiffOn ℝ ∞ h s)
    (se : ContDiffOn ℝ ∞ e s) (pos : ∀ x ∈ s, 0 < h x) : ContDiffOn ℝ ∞ (mix a h e) s :=
  sh.mul ((profile_smooth a).comp_contDiffOn (se.fun_div sh fun _ hx ↦ (pos _ hx).ne'))

theorem mix_low (hp : 0 < h x) (le : e x ≤ (a - 1) * h x) : mix a h e x = h x := by
  rw [mix, profile_low ((div_le_iff₀ hp).mpr le), mul_one]

theorem mix_bounds (ha : 1 ≤ a) (hp : 0 < h x) (ep : 0 ≤ e x) :
    h x ≤ mix a h e x ∧ mix a h e x ≤ h x + e x ∧ e x ≤ a * mix a h e x := by
  have nn := div_nonneg ep hp.le
  have eq := mul_div_cancel₀ (e x) hp.ne'
  refine ⟨le_mul_of_one_le_right hp.le (profile_ge a nn), ?_, ?_⟩
  · unfold mix
    refine (mul_le_mul_of_nonneg_left (profile_le a nn) hp.le).trans ?_
    rw [mul_add, mul_one, eq]
  · unfold mix
    have b := mul_le_mul_of_nonneg_left (speed_le ha nn) hp.le
    rwa [eq, mul_left_comm] at b

theorem mix_deriv (a : ℝ) {u v : ℝ} (dh : HasDerivAt h u x) (de : HasDerivAt e v x)
    (hp : 0 < h x) : HasDerivAt (mix a h e)
      (horizontal a (e x / h x) * u + deriv (profile a) (e x / h x) * v) x := by
  have df := ((profile_smooth a).differentiable (by simp) (e x / h x)).hasDerivAt
  have dg := df.comp x (de.fun_div dh hp.ne')
  convert dh.fun_mul dg using 1
  · rfl
  · simp only [horizontal, Function.comp_apply]
    field_simp
    ring

end Submersion.Factorization.Lift
