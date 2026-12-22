module

public import Submersion.Factorization.Weighted
public import Submersion.Factorization.Shells

/-!
# Closed supports and quantitative control of the square partition

The radius at index m is the outer scale for term m+1. It can be as small
as needed for the finite-order pair at that index.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function Real
open scoped ContDiff

namespace Submersion.Factorization

structure Radii where
  r : ℕ → ℝ
  pos : ∀ n, 0 < r n
  small : ∀ n, r n ≤ 1/2
  shrink : ∀ n, r (n+1) ≤ r n / 8

theorem Radii.subordinate (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) :
    ∃ R : Radii, ∀ n, R.r n ≤ b (n+1) := by
  let r (n : ℕ) : ℝ := Nat.rec (min (1/2) (b 1)) (fun k t ↦ min (t/8) (b (k+2))) n
  have step (n : ℕ) : r (n+1) = min (r n / 8) (b (n+2)) := rfl
  have pos (n : ℕ) : 0 < r n := by
    induction n with
    | zero => exact lt_min (by norm_num) (hb 1)
    | succ n ih =>
      rw [step]
      exact lt_min (by positivity) (hb _)
  have shrink (n) : r (n+1) ≤ r n / 8 := min_le_left _ (b (n+2))
  have small (n) : r n ≤ 1/2 := by
    induction n with
    | zero => exact min_le_left (1/2) (b 1)
    | succ n ih => linarith [shrink n]
  refine ⟨⟨r, pos, small, shrink⟩, ?_⟩
  rintro (_ | n)
  · exact min_le_right (1/2) (b 1)
  · exact min_le_right (r n / 8) (b (n+2))

namespace Gaps

variable (D : Gaps) (R : Radii)

def shells : Shells := ⟨D.distance, R.r, R.pos, R.shrink⟩

theorem lower (m : ℕ) : tsupport ((D.shells R).cutoff m) ⊆
    {x | 5 * R.r m / 8 ≤ D.distance x} := by
  refine closure_minimal ?_ (isClosed_le continuous_const D.continuous)
  intro x hx
  exact le_of_not_ge fun le ↦ hx (by rw [Shells.cutoff, (D.shells R).small le, sin_zero, mul_zero])

theorem outer (m : ℕ) : tsupport ((D.shells R).cutoff (m+1)) ⊆
    {x | D.distance x ≤ R.r m} := by
  refine closure_minimal ?_ (isClosed_le D.continuous continuous_const)
  intro x hx
  change D.distance x ≤ R.r m
  by_contra! gt
  have high : 3 * R.r m / 4 ≤ D.distance x := by linarith [R.pos m]
  exact hx (by rw [Shells.cutoff, (D.shells R).large high, cos_pi_div_two, zero_mul])

theorem outside {m : ℕ} {x : ℝ} (hx : x ∈ tsupport ((D.shells R).cutoff m)) : x ∉ D.zeros := by
  have le : 5 * R.r m / 8 ≤ D.distance x := D.lower R m hx
  intro h
  rw [D.zero h] at le
  linarith [R.pos m]

theorem smooth_cutoff (m : ℕ) (x : ℝ) (hx : x ∈ tsupport ((D.shells R).cutoff m)) :
    ContDiffAt ℝ ∞ ((D.shells R).cutoff m) x := by
  have sd := D.smooth (D.outside R hx)
  have a (n) : ContDiffAt ℝ ∞ ((D.shells R).angle n) x := by
    cases n with
    | zero => exact contDiffAt_const
    | succ n =>
      exact contDiffAt_const.mul (smoothTransition.contDiff.contDiffAt.comp x
        (((contDiffAt_const.mul sd).div_const _).sub contDiffAt_const))
  exact (a m).cos.mul (a (m+1)).sin

private theorem wave_bound (n : ℕ) (f : ℝ → ℝ) (sf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ∀ x ∉ D.zeros, ∀ j ≤ n,
      ‖iteratedDeriv j (fun y ↦ f ((D.shells R).angle (k+1) y)) x‖ * D.distance x ^ j ≤ C := by
  let wave (t : ℝ) := f (π / 2 * smoothTransition (t-5))
  have sw : ContDiff ℝ ∞ wave :=
    sf.comp (contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  obtain ⟨C, p, bound⟩ := D.scaled_bound n wave sw
  refine ⟨max C ‖f (π/2)‖, p.trans (le_max_left _ _), ?_⟩
  intro k x hx j hj
  by_cases h : 8 / R.r k * D.distance x ≤ 8
  · refine le_max_of_le_left ?_
    have eq : (fun y ↦ f ((D.shells R).angle (k+1) y)) =
        (fun y ↦ wave (8 / R.r k * D.distance y)) := by
      funext y
      simp only [wave, Shells.angle, shells, div_mul_eq_mul_div]
    rw [eq]
    exact bound j hj _ (div_nonneg (by norm_num) (R.pos k).le) x hx h
  · refine le_max_of_le_right ?_
    have hi : 3 * R.r k / 4 < D.distance x := by
      rw [div_mul_eq_mul_div, not_le, lt_div_iff₀ (R.pos k)] at h
      linarith [R.pos k]
    have eq : (fun y ↦ f ((D.shells R).angle (k+1) y)) =ᶠ[𝓝 x] (fun _ ↦ f (π/2)) := by
      filter_upwards [D.continuous.continuousAt.eventually (lt_mem_nhds hi)] with t ht
      rw [(D.shells R).large (le_of_lt ht)]
    rw [eq.iteratedDeriv_eq, iteratedDeriv_const]
    split
    · subst j
      simp
    · simp

theorem cutoff_bound (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m > 0, ∀ x ∈ tsupport ((D.shells R).cutoff m),
      ‖iteratedDeriv n ((D.shells R).cutoff m) x‖ * D.distance x ^ n ≤ A := by
  obtain ⟨B, _, hb⟩ := D.wave_bound R n cos contDiff_cos
  obtain ⟨C, _, hc⟩ := D.wave_bound R n sin contDiff_sin
  refine ⟨max (productBound n B C) 0, le_max_right _ _, ?_⟩
  rintro (_ | m) hm x hx
  · omega
  have off := D.outside R hx
  have a (k) : ContDiffAt ℝ ∞ ((D.shells R).angle (k+1)) x :=
    contDiffAt_const.mul (smoothTransition.contDiff.contDiffAt.comp x
      (((contDiffAt_const.mul (D.smooth off)).div_const _).sub contDiffAt_const))
  exact le_max_of_le_left (weighted_mul (D.nonneg x) (a m).cos (a (m+1)).sin
    (hb m x off) (hc (m+1) x off))

end Gaps

end Submersion.Factorization
