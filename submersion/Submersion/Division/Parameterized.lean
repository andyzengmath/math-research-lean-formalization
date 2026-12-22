module

public import Submersion.Division.Quotient

/-!
# Parameterized flat division on a finite-dimensional base

A single nonnegative, base-only divisor has exactly the requested
zero set. Its quotient to every natural power is jointly smooth and
flat in all variables. The normed target can be infinite-dimensional.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Division

variable {E P V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set E} {f : E × P → V}

theorem base_divisor (hc : IsClosed C) (sf : ContDiff ℝ ∞ f) (flat : FlatAlong (over P C) f) :
    ∃ r : E → ℝ, ContDiff ℝ ∞ r ∧ FlatAlong C r ∧ (∀ x, 0 ≤ r x) ∧
      (∀ x ∉ C, 0 < r x) ∧ Dominates (over P C) (fun x ↦ r x.1) f := by
  rcases C.eq_empty_or_nonempty with h | ne
  · subst C
    exact ⟨fun _ ↦ 1, contDiff_const, fun _ h ↦ h.elim, fun _ ↦ zero_le_one,
      fun _ _ ↦ one_pos, fun _ h ↦ (show False from h).elim⟩
  obtain ⟨k, hk, tests⟩ := diagonal hc ne sf flat
  obtain ⟨r, sr, fr, nn, le⟩ := flat_sum (cutoffs C) hk
  exact ⟨r, sr, fr, nn, fun _ hx ↦ positive hc ne le hx,
    dominates_of_test hc ne flat hk tests le⟩

theorem all_powers (hc : IsClosed C) (sf : ContDiff ℝ ∞ f) (flat : FlatAlong (over P C) f) :
    ∃ r : E → ℝ, ContDiff ℝ ∞ r ∧ FlatAlong C r ∧ (∀ x, 0 ≤ r x) ∧
      (∀ x, r x = 0 ↔ x ∈ C) ∧ ∀ s : ℕ, ∃ g : E × P → V, ContDiff ℝ ∞ g ∧
        FlatAlong (over P C) g ∧ ∀ x z, f (x,z) = r x ^ s • g (x,z) := by
  obtain ⟨r, sr, fr, nn, pos, dom⟩ := base_divisor hc sf flat
  let R (x : E × P) := r x.1
  have sR : ContDiff ℝ ∞ R := sr.comp contDiff_fst
  have fR : FlatAlong (over P C) R := fr.comp_fst sr
  have nz (x) (hx : x ∉ over P C) : R x ≠ 0 := (pos _ hx).ne'
  refine ⟨r, sr, fr, nn, fun x ↦ ⟨fun h ↦ by_contra fun hx ↦ (pos x hx).ne' h,
    fr.zero⟩, fun s ↦ ⟨quotient R s f, smooth_quotient sR nz sf flat dom s,
      flat_quotient sR fR nz sf flat dom s, ?_⟩⟩
  intro x z
  by_cases h : x ∈ C
  · have eq : f (x,z) = 0 := flat.zero h
    simp [quotient, eq]
  exact (smul_inv_smul₀ (pow_ne_zero s (pos x h).ne') (f (x,z))).symm

/-- Parameterized flat division, including the all-dimensional extension of §8. -/
theorem parameterized (hc : IsClosed C) (sf : ContDiff ℝ ∞ f) (flat : FlatAlong (over P C) f) :
    ∃ (r : E → ℝ) (g : E × P → V), ContDiff ℝ ∞ r ∧ (∀ x, 0 ≤ r x) ∧
      (∀ x, r x = 0 ↔ x ∈ C) ∧ FlatAlong C r ∧ ContDiff ℝ ∞ g ∧
      FlatAlong (over P C) g ∧ ∀ x z, f (x,z) = r x • g (x,z) := by
  obtain ⟨r, sr, fr, nn, zero, div⟩ := all_powers hc sf flat
  obtain ⟨g, sg, fg, eq⟩ := div 1
  exact ⟨r, g, sr, nn, zero, fr, sg, fg, fun x z ↦ by simpa using eq x z⟩

end Submersion.Division
