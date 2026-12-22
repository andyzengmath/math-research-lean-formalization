module

public import Submersion.Interval.Local.Prepared
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Pairing the real roots of a nonnegative prepared polynomial

At a real root the derivative vanishes, so the remaining product
still has that root. The residual polynomial stays nonnegative at
the root by continuity.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Bony

open Submersion.Interval Interval.Local

variable {k : ℕ} {a z : ℝ} {h : ℝ → ℝ}

theorem split_smooth (sp : Local.Split a k h) : ContDiff ℝ ∞ h := by
  induction sp <;> fun_prop

theorem right_positive (sp : Local.Split a k h) (p : 0 < a) : 0 < h (2*a) := by
  induction sp with
  | one => exact one_pos
  | linear z hz _ ih => exact mul_pos (by linarith [hz.2]) ih
  | quadratic z b _ hb _ ih =>
    exact mul_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hb.1)) ih

theorem extract (sp : Local.Split a k h) (zero : h z = 0) :
    ∃ l g, k = l+1 ∧ Local.Split a l g ∧ ∀ t, h t = (t-z)*g t := by
  induction sp with
  | one => exact (one_ne_zero zero).elim
  | linear y hy rest ih =>
    rcases mul_eq_zero.mp zero with e | e
    · rw [sub_eq_zero.mp e]
      exact ⟨_, _, rfl, rest, fun _ ↦ rfl⟩
    obtain ⟨l, g, rfl, u, eq⟩ := ih e
    refine ⟨_, _, rfl, .linear y hy u, fun t ↦ ?_⟩
    simp only [eq]
    ring
  | quadratic y b hy hb _ ih =>
    have p := add_pos_of_nonneg_of_pos (sq_nonneg (z-y)) (sq_pos_of_pos hb.1)
    obtain ⟨l, g, rfl, u, eq⟩ := ih ((mul_eq_zero.mp zero).resolve_left p.ne')
    refine ⟨_, _, rfl, .quadratic y b hy hb u, fun t ↦ ?_⟩
    simp only [eq]
    ring

theorem double_root (sp : Local.Split a k h) (hz : z ∈ box a)
    (nonneg : ∀ t ∈ box a, 0 ≤ (t-z)*h t) : h z = 0 := by
  have m : IsLocalMin (fun t ↦ (t-z)*h t) z := by
    filter_upwards [isOpen_Ioo.eventually_mem hz] with t ht
    simpa using nonneg t ht
  have d := ((hasDerivAt_id' z).sub_const z).mul
    (((split_smooth sp).differentiable (by simp) z).hasDerivAt)
  simpa using m.hasDerivAt_eq_zero d

theorem residual_nonneg (sp : Local.Split a k h) (z b : ℝ)
    (nonneg : ∀ t ∈ box a, 0 ≤ ((t-z)^2+b^2)*h t) :
    ∀ t ∈ box a, 0 ≤ h t := by
  have regular (t) (ht : t ∈ box a) (ne : t ≠ z) : 0 ≤ h t :=
    nonneg_of_mul_nonneg_right (nonneg t ht)
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (sq_nonneg _))
  intro t ht
  rcases eq_or_ne t z with rfl | ne
  · refine ge_of_tendsto
      ((split_smooth sp).continuous.continuousWithinAt (s := {t}ᶜ) (x := t)) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (isOpen_Ioo.mem_nhds ht)] with y ne hy
    exact regular y hy ne
  · exact regular _ ht ne

theorem peel (sp : Local.Split a k h) (p : 0 < k) (nonneg : ∀ t ∈ box a, 0 ≤ h t) :
    ∃ l g z b, k = l+2 ∧ Local.Split a l g ∧ z ∈ box a ∧ b ∈ Ico (0:ℝ) a ∧
      (∀ t, h t = ((t-z)^2+b^2)*g t) ∧ ∀ t ∈ box a, 0 ≤ g t := by
  cases sp with
  | one => omega
  | linear z hz rest =>
    obtain ⟨l, g, rfl, sp, e⟩ := extract rest (double_root rest hz nonneg)
    have q : (0:ℝ) < a := by linarith [hz.1, hz.2]
    refine ⟨l, g, z, 0, rfl, sp, hz, ⟨le_rfl, q⟩, ?_,
      residual_nonneg sp z 0 fun t ht ↦ ?_⟩
    · intro t
      simp only [e]
      ring
    · simpa only [e, zero_pow (by decide : 2 ≠ 0), add_zero, sq, mul_assoc] using nonneg t ht
  | quadratic z b hz hb rest =>
    exact ⟨_, _, z, b, rfl, rest, hz, ⟨hb.1.le, hb.2⟩, fun _ ↦ rfl,
      residual_nonneg rest z b nonneg⟩

end Submersion.Factorization.Bony
