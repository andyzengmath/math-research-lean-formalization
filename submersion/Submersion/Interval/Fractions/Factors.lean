module

public import Submersion.Interval.Fractions.Thick

/-!
# The quantitative rational interval theorem

The linear estimate fixes a threshold exponent before the imaginary part
is known. The two quadratic arguments cover all positive imaginary parts,
with common bounds obtained by taking maxima of both branches.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local

variable {a : ℝ} {b q r : ℕ}

theorem conjugate_pairs (ha : 0 < a) : Removal a b q r (Pairs a) := by
  intro m
  obtain ⟨u, mu, low⟩ := thin_pair (b := b) (q := q) (r := r) ha m
  obtain ⟨v, _, high⟩ := thick_pair (b := b) (q := q) (r := r) ha m (u+2)
  refine ⟨max u v, mu.trans (le_max_left _ _), ?_⟩
  intro D B pb
  obtain ⟨E, K, pk, l⟩ := low D B pb
  obtain ⟨F, J, _, t⟩ := high D B pb
  refine ⟨max E F, max K J, pk.trans (le_max_left _ _), ?_⟩
  rintro _ Z Y W ⟨z, β, hz, p, hβ, rfl⟩ regZ regY bz by' bw eq
  obtain ⟨c, ρ, h⟩ := radius ha hz p hβ
  rcases le_total β (ρ^(u+2)) with h' | h'
  · have le : u ≤ max u v := le_max_left _ _
    exact (l z c β ρ Z Y W h h' regZ regY (bz.lower le) (by'.lower le)
      (bw.lower le) eq).enlarge (le_max_left _ _) (le_max_left _ _)
  have le : v ≤ max u v := le_max_right _ _
  exact (t z c β ρ Z Y W h h' regZ regY (bz.lower le) (by'.lower le)
    (bw.lower le) eq).enlarge (le_max_right _ _) (le_max_right _ _)

/-- Rational factorization on [-a,a], with exact width, exact images at
rank drops and the square-root estimate in full Frobenius jet norms. -/
theorem rational_factors (ha : 0 < a) (b q r D m : ℕ) : RationalFactors a b q r D m :=
  of_removal ha (real_lines ha) (conjugate_pairs ha)

end Submersion.Interval.Fractions
