module

public import Submersion.Smooth
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Tactic.Linarith

/-!
# The separated centers of the four-generator model

The natural index n labels the center of order N = n + 2. The sums are
locally a single term or the zero function.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Submersion.PowerIdeal

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Ring := Smooth Space

def axis (t : ℝ) : Space := EuclideanSpace.single 0 t

theorem axis_apply (t : ℝ) (i : Fin 3) : axis t i = if i = 0 then t else 0 :=
  PiLp.single_apply _ _ _ _ _

theorem axis_norm (t : ℝ) : ‖axis t‖ = |t| := by
  rw [axis, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

def order (n : ℕ) : ℕ := n+2

def center (n : ℕ) := axis (10 * order n)

def centers : Set Space := Set.range center

theorem center_norm (n : ℕ) : ‖center n‖ = 10 * order n := by
  rw [center, axis_norm, abs_of_nonneg (by positivity)]

theorem separation {n m : ℕ} (h : n ≠ m) : 10 ≤ dist (center n) (center m) := by
  rw [dist_eq_norm]
  refine le_trans ?_ (PiLp.norm_apply_le _ (0 : Fin 3))
  simp only [PiLp.sub_apply, center, axis_apply, ite_true, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne h with l | l
  · have a : (order n:ℝ)+1 ≤ order m := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.add_lt_add_right l 2)
    linarith [neg_le_abs (10 * (order n:ℝ) - 10 * order m)]
  · have a : (order m:ℝ)+1 ≤ order n := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.add_lt_add_right l 2)
    linarith [le_abs_self (10 * (order n:ℝ) - 10 * order m)]

theorem separate {x : Space} {n m : ℕ} (near : dist x (center n) < 5) (h : m ≠ n) :
    5 ≤ dist x (center m) := by
  have l := (separation h).trans (dist_triangle _ x _)
  rw [dist_comm (center m)] at l
  linarith

theorem nearest {x : Space} {n : ℕ} (h : dist x (center n) < 5) :
    infDist x centers = dist x (center n) := by
  refine le_antisymm (infDist_le_dist_of_mem (mem_range_self _))
    ((le_infDist ⟨_, mem_range_self n⟩).mpr ?_)
  rintro _ ⟨m, rfl⟩
  by_cases e : m = n
  · rw [e]
  · exact h.le.trans (separate h e)

def Supported (f : ℕ → Space → ℝ) : Prop :=
  ∀ n x, 3 ≤ dist x (center n) → f n x = 0

variable {f : ℕ → Space → ℝ}

theorem Supported.single (s : Supported f) {n : ℕ} {x : Space} (hx : dist x (center n) < 5) :
    ∑' j, f j x = f n x :=
  tsum_eq_single n fun j hj ↦ s j x ((by norm_num : (3:ℝ) ≤ 5).trans (separate hx hj))

theorem Supported.outside (s : Supported f) {x : Space} (hx : ∀ n, 3 ≤ dist x (center n)) :
    ∑' j, f j x = 0 := by
  simp only [fun n ↦ s n x (hx n), tsum_zero]

theorem Supported.smooth (s : Supported f) (hf : ∀ n, ContDiff ℝ ∞ (f n)) :
    ContDiff ℝ ∞ (fun x ↦ ∑' n, f n x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : ∃ n, dist x (center n) < 4
  · obtain ⟨n, hn⟩ := h
    refine (hf n).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds x zero_lt_one] with y hy
    exact s.single ((dist_triangle y x _).trans_lt (by linarith [mem_ball.mp hy]))
  · push Not at h
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds x zero_lt_one] with y hy
    refine s.outside fun n ↦ ?_
    have d := mem_ball.mp hy
    rw [dist_comm] at d
    linarith [h n, dist_triangle x y (center n)]

end Submersion.PowerIdeal
