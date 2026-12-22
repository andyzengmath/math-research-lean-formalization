module

public import Submersion.Factorization.FiniteJets
public import Submersion.Factorization.Damping
public import Submersion.Factorization.Gluing

/-!
# The scalar theorem from finite-order pairs and local exact-norm approximation

Both analytic inputs concern individual finite derivative orders. The conclusion
is a single family of four functions, smooth through all zeros.
-/

@[expose] public section

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Submersion.Factorization

/-- The local density input from §2, restricted to compact sets disjoint
from the infinite-order zero set. It imposes no estimates at that set. -/
def ExactDensity (f : ℝ → ℝ) : Prop :=
  ∀ (K : Set ℝ), IsCompact K → (∀ x ∈ K, ¬ FlatAt f x) →
    ∀ (m : ℕ) (v : Fin 2 → ℝ → ℝ), (∀ i, ContDiff ℝ m (v i)) →
    (∀ x, f x = ∑ i, v i x ^ 2) → ∀ ε : ℝ, 0 < ε →
      ∃ h : Fin 2 → ℝ → ℝ, (∀ i x, x ∈ K → ContDiffAt ℝ ∞ (h i) x) ∧
        (∀ x ∈ K, f x = ∑ i, h i x ^ 2) ∧
        ∀ i x, x ∈ K → ∀ j ≤ m, ‖iteratedDeriv j (h i) x - iteratedDeriv j (v i) x‖ ≤ ε

theorem local_factors {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (pairs : FinitePairs f) (approx : ExactDensity f) : Nonempty (LocalFactors f 2) := by
  classical
  let D := Gaps.ofFunction sf cf
  choose b pos v smooth eq small using small_pairs sf cf pairs
  obtain ⟨R, fits⟩ := Radii.subordinate b pos
  let K (m : ℕ) := {x | 5 * R.r m / 8 ≤ D.distance x}
  let ε (m : ℕ) := (5 * R.r m / 8) ^ m / 2
  have lo (m) : 0 < 5 * R.r m / 8 := by have := R.pos m; positivity
  have away (m) : ∀ x ∈ K m, ¬ FlatAt f x := by
    intro x hx h
    exact ((lo m).trans_le hx).ne (D.zero h).symm
  have ep (m) : 0 < ε m := half_pos (pow_pos (lo m) m)
  choose h sh eh close using fun m ↦ approx (K m) (D.compact_level (lo m))
    (away m) m (v m) (smooth m) (eq m) (ε m) (ep m)
  choose A nn bound using D.cutoff_bound R
  have level (m x) (hx : x ∈ tsupport ((D.shells R).cutoff (m+1))) :
      D.distance x ≤ R.r m := D.outer R m hx
  refine ⟨⟨D.shells R, h, A, nn, ?_, ?_, D.smooth_cutoff R, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    apply D.pos
    intro h0
    exact hx (by simpa using (show FlatAt f x from h0) 0)
  · intro m x hx
    exact (eh m x (D.lower R m (subset_tsupport _ hx))).symm
  · exact fun m i x hx ↦ sh m i x (D.lower R m hx)
  · rintro (_ | m) hm x hx
    · omega
    exact ⟨D.nonneg x, (level m x hx).trans (R.small m)⟩
  · exact fun m hm x hx j _ ↦ bound j m hm x hx
  · rintro (_ | m) hm i x hx j hj
    · omega
    have upper := level m x hx
    have low : 5 * R.r (m+1) / 8 ≤ D.distance x := D.lower R (m+1) hx
    have hp := small (m+1) i x (upper.trans (fits m)) j hj
    have error := (norm_sub_norm_le _ _).trans (close (m+1) i x low j hj)
    have cost : ε (m+1) ≤ D.distance x ^ (m+1-j) / 2 :=
      div_le_div_of_nonneg_right ((pow_le_pow_left₀ (lo _).le low _).trans
        (pow_le_pow_of_le_one (D.nonneg x) (upper.trans ((R.small m).trans (by norm_num)))
          (Nat.sub_le _ _))) (by norm_num)
    change ‖iteratedDeriv j (h (m+1) i) x‖ ≤ D.distance x ^ (m+1-j)
    change ‖iteratedDeriv j (v (m+1) i) x‖ ≤ D.distance x ^ (m+1-j) / 2 at hp
    linarith only [hp, error, cost]

theorem compact_four {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (pairs : FinitePairs f) (approx : ExactDensity f) : SquaresOn univ f 4 := by
  obtain ⟨data⟩ := local_factors sf cf pairs approx
  exact data.assemble

/-- Theorem I conditional on Bony's finite-order pairs and the local density
lemma. The change of parameter and both infinite sums are proved in Lean. -/
theorem four_squares_of_density
    (finite : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      FinitePairs f)
    (density : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ExactDensity f) : FourSquares := by
  intro I _ op _ f sf nonneg
  exact four_of_compact (fun g s c p ↦ compact_four s c (finite g s c p) (density g s c p))
    op sf nonneg

end Submersion.Factorization
