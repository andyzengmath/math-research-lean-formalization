module

public import Submersion.Factorization.Squares
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Linarith

/-!
# A square partition with two parity classes

Each nonzero point uses at most two consecutive shells. We prove the identity
for the actual infinite sums, including the outer shell and empty shells.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real

namespace Submersion.Factorization

/-- The radii start at index zero. `distance` can be the absolute value at an isolated
zero, or a regularized distance to the entire set of flat zeros. -/
structure Shells where
  distance : ℝ → ℝ
  radius : ℕ → ℝ
  pos : ∀ n, 0 < radius n
  shrink : ∀ n, radius (n + 1) ≤ radius n / 8

namespace Shells

variable (S : Shells)

def angle : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => π / 2 * smoothTransition (8 * S.distance x / S.radius n - 5)

def cutoff (n : ℕ) (x : ℝ) : ℝ := cos (S.angle n x) * sin (S.angle (n + 1) x)

theorem small {n : ℕ} {x : ℝ} (h : S.distance x ≤ 5 * S.radius n / 8) :
    S.angle (n + 1) x = 0 := by
  have le : 8 * S.distance x / S.radius n - 5 ≤ 0 :=
    sub_nonpos.mpr ((div_le_iff₀ (S.pos n)).mpr (by linarith))
  rw [angle, smoothTransition.zero_of_nonpos le, mul_zero]

theorem large {n : ℕ} {x : ℝ} (h : 3 * S.radius n / 4 ≤ S.distance x) :
    S.angle (n + 1) x = π / 2 := by
  have le : 1 ≤ 8 * S.distance x / S.radius n - 5 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (S.pos n)]
    linarith
  rw [angle, smoothTransition.one_of_one_le le, mul_one]

theorem step {n : ℕ} {x : ℝ} (h : S.angle n x ≠ 0) : S.angle (n + 1) x = π / 2 := by
  cases n with
  | zero => exact (h rfl).elim
  | succ n =>
    have low : 5 * S.radius n / 8 < S.distance x := lt_of_not_ge (fun le ↦ h (S.small le))
    apply S.large
    linarith [S.shrink n, S.pos n]

theorem tendsto_radius : Tendsto S.radius atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (by norm_num)).const_mul (S.radius 0)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n ↦ (S.pos n).le) fun n ↦ ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    linarith [S.shrink n]

/-- Disjointness within each parity, and the pointwise square partition. -/
theorem adjacent (x : ℝ) (hx : 0 < S.distance x) :
    ∃ n, S.cutoff n x ^ 2 + S.cutoff (n + 1) x ^ 2 = 1 ∧
      ∀ k, k ≠ n → k ≠ n + 1 → S.cutoff k x = 0 := by
  classical
  have hit : ∃ n, S.angle (n + 1) x ≠ 0 := by
    obtain ⟨n, hn⟩ := (S.tendsto_radius.eventually (gt_mem_nhds hx)).exists
    refine ⟨n, ?_⟩
    rw [S.large (by linarith [S.pos n])]
    positivity
  let n := Nat.find hit
  have hn : S.angle (n + 1) x ≠ 0 := Nat.find_spec hit
  have before {j : ℕ} (hj : j ≤ n) : S.angle j x = 0 := by
    cases j with
    | zero => rfl
    | succ i => exact not_ne_iff.mp (Nat.find_min hit (show i < n by omega))
  have after {j : ℕ} (hj : n + 1 < j) : S.angle j x = π / 2 := by
    induction j, hj using Nat.le_induction with
    | base => exact S.step hn
    | succ k _ ih => exact S.step (by rw [ih]; positivity)
  refine ⟨n, ?_, fun k hl hr ↦ ?_⟩
  · simp only [cutoff, before (le_refl n), after (Nat.lt_succ_self (n + 1)), cos_zero,
      sin_pi_div_two, one_mul, mul_one, sin_sq_add_cos_sq]
  · unfold cutoff
    rcases lt_or_ge k n with lt | ge
    · rw [before (Nat.succ_le_of_lt lt), sin_zero, mul_zero]
    · rw [after (by omega : n + 1 < k), cos_pi_div_two, zero_mul]

variable {ι : Type} [Fintype ι]

/-- Sum one parity of the weighted vectors. -/
def group (U : ℕ → ι → ℝ → ℝ) (p : ℕ) (i : ι) (x : ℝ) :=
  ∑' k : ℕ, if k % 2 = p then U k i x else 0

/-- Exact pointwise recovery uses no compatibility of factors on neighboring shells. -/
theorem energy (U : ℕ → ι → ℝ → ℝ) (x a : ℝ)
    (hx : a ≠ 0 → 0 < S.distance x)
    (norm : ∀ k, (∑ i, U k i x ^ 2) = S.cutoff k x ^ 2 * a) :
    (∑ i, group U 0 i x ^ 2) + (∑ i, group U 1 i x ^ 2) = a := by
  have zero (k : ℕ) (hk : S.cutoff k x ^ 2 * a = 0) (i : ι) : U k i x = 0 := by
    apply sq_eq_zero_iff.mp
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (U k j x))).mp
      ((norm k).trans hk) i (Finset.mem_univ i)
  by_cases ha : a = 0
  · have h (k : ℕ) (i : ι) : U k i x = 0 := zero k (by rw [ha, mul_zero]) i
    simp [group, h, ha]
  obtain ⟨n, total, off⟩ := S.adjacent x (hx ha)
  have at_index (k : ℕ) (hk : k = n ∨ k = n + 1) (i : ι) :
      group U (k % 2) i x = U k i x := by
    unfold group
    rw [tsum_eq_single k]
    · simp
    intro j hj
    split
    · next hjk =>
      exact zero j (by rw [off j (by omega) (by omega), zero_pow (by decide), zero_mul]) i
    · rfl
  have e : (∑ i, group U (n % 2) i x ^ 2) +
      (∑ i, group U ((n + 1) % 2) i x ^ 2) = a := by
    simp_rw [at_index n (.inl rfl), at_index (n + 1) (.inr rfl)]
    rw [norm, norm, ← add_mul, total, one_mul]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with even | odd
  · rwa [even, show (n + 1) % 2 = 1 by omega] at e
  · rwa [odd, show (n + 1) % 2 = 0 by omega, add_comm] at e

end Shells
end Submersion.Factorization
