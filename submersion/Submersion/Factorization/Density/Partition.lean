module

public import Submersion.Factorization.Density.Selection

/-!
# A square partition for decreasing zero sets

Shrinkage of the radii dominates the change in the regularized distance.
One transition is finished before the next one begins. This also gives a
difference formula for the product of the two waves.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function Real
open scoped ContDiff

namespace Submersion.Factorization.Density

namespace Pieces

variable {f : ℝ → ℝ} (P : Pieces f)

def angle : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | n+1 => phase (level P.s P.c n) (P.R.r n)

def cut (n : ℕ) (x : ℝ) := cos (P.angle n x) * sin (P.angle (n+1) x)

theorem smooth_angle (n : ℕ) : ContDiff ℝ ∞ (P.angle n) := by
  cases n with
  | zero => exact contDiff_const
  | succ n => exact phase_smooth _ (P.R.pos n)

theorem smooth_cut (n : ℕ) : ContDiff ℝ ∞ (P.cut n) :=
  (P.smooth_angle n).cos.mul (P.smooth_angle (n+1)).sin

theorem step {x : ℝ} {n : ℕ} (h : P.angle n x ≠ 0) : P.angle (n+1) x = π/2 := by
  cases n with
  | zero => exact (h rfl).elim
  | succ n =>
    have lo : 5 * P.R.r n / 8 < (level P.s P.c n).distance x :=
      lt_of_not_ge fun le ↦ h (low _ (P.R.pos n) le)
    apply high _ (P.R.pos (n+1))
    linarith [compare P.s P.c (Nat.le_succ n) x, P.R.shrink n, P.R.pos n]

theorem compact (n : ℕ) : IsCompact (tsupport (P.cut n)) := by
  let d := level P.s P.c n
  have pos := P.R.pos n
  apply (d.compact_level (show 0 < 5 * P.R.r n / 8 by positivity)
    ).of_isClosed_subset (isClosed_tsupport _)
  refine closure_minimal ?_ (isClosed_le continuous_const d.continuous)
  intro x hx
  exact le_of_not_ge fun le ↦ hx (by
    rw [cut, angle, low _ pos le, sin_zero, mul_zero])

theorem off {n : ℕ} {x : ℝ} (hx : x ∈ tsupport (P.cut n)) : ¬ Deep f (n+1) x := by
  intro h
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [near_zero (level P.s P.c n) (P.R.pos n) (x := x) h] with t ht
  rw [cut, angle, ht, sin_zero, mul_zero]
  rfl

theorem adjacent (x : ℝ) (hx : f x ≠ 0) :
    ∃ n, P.cut n x ^ 2 + P.cut (n+1) x ^ 2 = 1 ∧
      ∀ k, k ≠ n → k ≠ n+1 → P.cut k x = 0 := by
  classical
  have hit : ∃ n, P.angle (n+1) x ≠ 0 := by
    let d := level P.s P.c 0
    have pos : 0 < d.distance x := d.pos fun h ↦ hx (by simpa using h 0 (by omega))
    obtain ⟨n, hn⟩ := ((d.shells P.R).tendsto_radius.eventually
      (gt_mem_nhds (half_pos pos))).exists
    change P.R.r n < d.distance x / 2 at hn
    refine ⟨n, ?_⟩
    have big : 3 * P.R.r n / 4 ≤ (level P.s P.c n).distance x := by
      have a : d.distance x ≤ 2 * (level P.s P.c n).distance x :=
        compare P.s P.c (Nat.zero_le n) x
      linarith [P.R.pos n]
    rw [angle, high _ (P.R.pos n) big]
    positivity
  let n := Nat.find hit
  have hn : P.angle (n+1) x ≠ 0 := Nat.find_spec hit
  have before {j} (hj : j ≤ n) : P.angle j x = 0 := by
    cases j with
    | zero => rfl
    | succ i => exact not_ne_iff.mp (Nat.find_min hit (show i < n by omega))
  have after {j} (hj : n+1 < j) : P.angle j x = π/2 := by
    induction j, hj using Nat.le_induction with
    | base => exact P.step hn
    | succ k _ ih => exact P.step (by rw [ih]; positivity)
  refine ⟨n, ?_, fun k hl hr ↦ ?_⟩
  · simp only [cut, before (le_refl n), after (Nat.lt_succ_self (n+1)), cos_zero,
      sin_pi_div_two, one_mul, mul_one, sin_sq_add_cos_sq]
  · unfold cut
    rcases lt_or_ge k n with lt | ge
    · rw [before (Nat.succ_le_of_lt lt), sin_zero, mul_zero]
    · rw [after (by omega : n + 1 < k), cos_pi_div_two, zero_mul]

theorem difference (n : ℕ) (x : ℝ) :
    P.cut n x = cos (P.angle n x) - (1 - sin (P.angle (n+1) x)) := by
  unfold cut
  by_cases h : P.angle n x = 0
  · rw [h, cos_zero]
    ring
  · rw [P.step h, sin_pi_div_two, sub_self, sub_zero, mul_one]

theorem cut_estimate (n : ℕ) (i : Fin 2) (x : ℝ) (j : ℕ) (hj : j ≤ n) :
    ‖iteratedDeriv j (fun t ↦ P.cut (n+1) t * P.v (n+1) i t) x‖ ≤ tol n + tol (n+1) := by
  have eq (t) : P.cut (n+1) t * P.v (n+1) i t =
      cos (P.angle (n+1) t) * P.v (n+1) i t -
        (1 - sin (P.angle (n+2) t)) * P.v (n+1) i t := by rw [P.difference, sub_mul]
  have reg : ContDiffAt ℝ j (P.v (n+1) i) x :=
    (P.reg (n+1) i).contDiffAt.of_le (by exact_mod_cast (by omega : j ≤ n+2+(n+2)))
  simp_rw [eq]
  rw [iteratedDeriv_fun_sub
    (((P.smooth_angle (n+1)).cos.contDiffAt.of_le (by simp)).mul reg)
    ((contDiffAt_const.sub ((P.smooth_angle (n+2)).sin.contDiffAt.of_le (by simp))).mul reg)]
  exact (norm_sub_le _ _).trans (add_le_add (P.outer n i x j hj) (P.inner _ i x j (by omega)))

end Pieces

end Submersion.Factorization.Density
