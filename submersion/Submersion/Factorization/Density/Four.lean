module

public import Submersion.Factorization.Density.Terms
public import Submersion.Factorization.Damping

/-!
# Four smooth squares from two squares of each finite order

The finite-order theorem is the only input about existence of square
factors. Different pairs can be used at every order. The parity sums
are globally smooth and their squared lengths add to the input.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Density

variable {f : ℝ → ℝ}

theorem Pieces.terms (P : Pieces f) :
    ∃ U : ℕ → Two, (∀ n i, ContDiff ℝ ∞ (U n i)) ∧
      (∀ n x, energy (U n) x = P.cut n x ^ 2 * f x) ∧
      ∀ n i x j, j < n → ‖iteratedDeriv j (U n i) x‖ ≤ 4 * tol n := by
  choose U s eq close using P.term
  refine ⟨U, s, eq, ?_⟩
  rintro (_ | n) i x j hj
  · omega
  refine (norm_le_norm_sub_add _ _).trans
    ((add_le_add (close (n+1) i x j hj.le) (P.cut_estimate n i x j (by omega))).trans ?_)
  unfold tol
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem parity_smooth {U : ℕ → Two} (s : ∀ n i, ContDiff ℝ ∞ (U n i))
    (size : ∀ n i x j, j < n → ‖iteratedDeriv j (U n i) x‖ ≤ 4 * tol n)
    (p : ℕ) (i : Fin 2) : ContDiff ℝ ∞ (Shells.group U p i) := by
  let u (n : ℕ) (x : ℝ) := if n % 2 = p then U n i x else 0
  have su (n : ℕ) : ContDiff ℝ ∞ (u n) := by
    by_cases h : n % 2 = p
    · simpa [u, h] using s n i
    · simp only [u, h, ite_false]
      exact contDiff_const
  have sum : Summable (fun n ↦ 4 * tol n) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 4
  refine contDiff_tsum_of_eventually su (v := fun _ n ↦ 4 * tol n) (fun _ _ ↦ sum) ?_
  intro j _
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop j] with n hn
  intro x
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  by_cases h : n % 2 = p
  · simpa [u, h] using size n i x j hn
  · simp only [h, ite_false, iteratedDeriv_const, ite_self, norm_zero]
    exact mul_nonneg (by norm_num) (tol_pos _).le

theorem Pieces.recover (P : Pieces f) {U : ℕ → Two}
    (eq : ∀ n x, energy (U n) x = P.cut n x ^ 2 * f x) (x : ℝ) :
    energy (Shells.group U 0) x + energy (Shells.group U 1) x = f x := by
  by_cases hx : f x = 0
  · have zero (n i) : U n i x = 0 :=
      energy_zero ((eq n x).trans (by rw [hx, mul_zero])) i
    simp [energy, Shells.group, zero, hx]
  obtain ⟨n, total, off⟩ := P.adjacent x hx
  have index (k : ℕ) (hk : k = n ∨ k = n+1) :
      energy (Shells.group U (k % 2)) x = energy (U k) x := by
    have at_k (i) : Shells.group U (k % 2) i x = U k i x := by
      unfold Shells.group
      rw [tsum_eq_single k]
      · simp
      intro j hj
      split
      · next hjk =>
        exact energy_zero ((eq j x).trans (by rw [off j (by omega) (by omega),
          zero_pow (by decide), zero_mul])) i
      · rfl
    simp only [energy, at_k]
  have e : energy (Shells.group U (n % 2)) x + energy (Shells.group U ((n+1) % 2)) x =
      f x := by
    rw [index n (.inl rfl), index (n+1) (.inr rfl), eq, eq, ← add_mul, total, one_mul]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with even | odd
  · rwa [even, show (n+1) % 2 = 1 by omega] at e
  · rwa [odd, show (n+1) % 2 = 0 by omega, add_comm] at e

theorem compact_of_finite_pairs (s : ContDiff ℝ ∞ f) (c : HasCompactSupport f)
    (v : FinitePairs f) : SquaresOn univ f 4 := by
  obtain ⟨P⟩ := pieces s c v
  obtain ⟨U, su, eq, bound⟩ := P.terms
  let g : Fin 2 ⊕ Fin 2 → ℝ → ℝ := Sum.elim (Shells.group U 0) (Shells.group U 1)
  have hg (j) : ContDiff ℝ ∞ (g j) := by
    cases j with
    | inl i => exact parity_smooth su bound 0 i
    | inr i => exact parity_smooth su bound 1 i
  have val (x) : (∑ j, g j x ^ 2) = f x := by
    rw [Fintype.sum_sum_type]
    exact P.recover eq x
  let e : (Fin 2 ⊕ Fin 2) ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp)
  exact squares_of_identity isOpen_univ (fun i ↦ g (e.symm i))
    (fun _ ↦ (hg _).contDiffOn) (fun x _ ↦ (val x).symm.trans
      (e.symm.sum_comp (fun j ↦ g j x ^ 2)).symm)

/-- Theorem I assuming the external finite-order two-square theorem of Bony
for compactly supported nonnegative smooth functions on the real line. -/
theorem four_squares_of_finite_pairs
    (finite : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
      FinitePairs g) : FourSquares := by
  intro I _ op _ g sg nonneg
  exact four_of_compact (fun _ s c p ↦ compact_of_finite_pairs s c (finite _ s c p))
    op sg nonneg

end Submersion.Factorization.Density
