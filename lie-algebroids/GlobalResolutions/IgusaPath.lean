module

public import GlobalResolutions.OrderedVolume

@[expose] public section

/-!
# The Chen–Igusa path

The simplex dimension is `p = d + 1`. Index `j : Fin (d + 1)` represents
the paper's coordinate `j.val + 1`. Clipping every ramp at zero and its
prescribed height gives one formula on all the closed time intervals.
-/

open Set
open scoped NNReal

noncomputable section

namespace GlobalResolutions.Kernel

variable {d : ℕ} {t : ℝ} {z : Times d}

namespace Igusa

/-- Adjoin the last coordinate `z_p = 1`. -/
def heights (z : Times d) : Times (d + 1) := Fin.snoc z 1

def ramp (t : ℝ) (j : Fin (d + 1)) : ℝ :=
  (d : ℝ) + 1 - j.val - (d + 1) * t

def coordinate (w : ℝ × Times d) (j : Fin (d + 1)) : ℝ :=
  min (heights w.2 j) (max 0 (ramp w.1 j))

def tailMax (y : Times (d + 1)) (i : Fin (d + 1)) : ℝ :=
  (Finset.Ici i).sup' Finset.nonempty_Ici y

/-- Time traverses these intervals from the largest index to the smallest. -/
def interval (j : Fin (d + 1)) : Set ℝ :=
  Icc (((d : ℝ) - j.val) / (d + 1)) (((d : ℝ) + 1 - j.val) / (d + 1))

/-- The single moving coordinate on the `j`th interval, followed by tail maxima. -/
def segment (j : Fin (d + 1)) (w : ℝ × Times d) : Times (d + 1) :=
  tailMax fun k => if k < j then heights w.2 k
    else if k = j then min (ramp w.1 j) (heights w.2 j) else 0

private theorem heights_mem (hz : z ∈ cube d) (j : Fin (d + 1)) :
    heights z j ∈ Icc (0 : ℝ) 1 := by
  cases j using Fin.lastCases with
  | last => simp [heights]
  | cast i => simpa only [heights, Fin.snoc_castSucc] using hz i (mem_univ _)

private theorem lipschitz_coordinate (j : Fin (d + 1)) :
    LipschitzWith ((d : ℝ≥0) + 1) (fun w : ℝ × Times d => coordinate w j) := by
  have hh : LipschitzWith 1 (fun w : ℝ × Times d => heights w.2 j) := by
    cases j using Fin.lastCases with
    | last =>
      simp only [heights, Fin.snoc_last]
      exact LipschitzWith.const' _
    | cast i =>
      simp only [heights, Fin.snoc_castSucc]
      exact LipschitzWith.mk_one fun x y =>
        (dist_le_pi_dist x.2 y.2 i).trans (le_max_right _ _)
  have hr : LipschitzWith ((d : ℝ≥0) + 1) (fun w : ℝ × Times d => ramp w.1 j) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    unfold ramp
    rw [dist_sub_left, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) + 1), ← Real.dist_eq,
      NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  simpa only [coordinate, max_eq_right (show (1 : ℝ≥0) ≤ d + 1 by simp)] using
    hh.min (hr.const_max 0)

end Igusa

open Igusa

/-- The path `θ_p(t,z)` in ordered simplex coordinates, for `p = d + 1`. -/
def theta (w : ℝ × Times d) : Times (d + 1) := tailMax (coordinate w)

/-- The clipped formula agrees with each closed segment, including both knots. -/
theorem theta_on_interval (j : Fin (d + 1)) (ht : t ∈ interval j) (hz : z ∈ cube d) :
    theta (t, z) = segment j (t, z) := by
  have hp : 0 < (d : ℝ) + 1 := by positivity
  have hlo := (div_le_iff₀ hp).mp ht.1
  have hhi := (le_div_iff₀ hp).mp ht.2
  apply congrArg tailMax
  funext k
  have hk := heights_mem hz k
  rcases lt_trichotomy k j with h | rfl | h
  · have hkj : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show k.val + 1 ≤ j.val from h)
    have h1 : 1 ≤ ramp t k := by unfold ramp; linarith
    simp only [coordinate, ite_eq_left h]
    exact min_eq_left (hk.2.trans (h1.trans (le_max_right _ _)))
  · have h0 : 0 ≤ ramp t k := by unfold ramp; linarith
    simp [coordinate, max_eq_right h0, min_comm]
  · have hjk : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast (show j.val + 1 ≤ k.val from h)
    have h0 : ramp t k ≤ 0 := by unfold ramp; linarith
    simp [coordinate, h.not_gt, h.ne', max_eq_left h0, min_eq_right hk.1]

theorem theta_mem_ordered (_ht : t ∈ Icc (0 : ℝ) 1) (hz : z ∈ cube d) :
    theta (t, z) ∈ ordered (d + 1) := by
  constructor
  · intro i _
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (s := Finset.Ici i)
      Finset.nonempty_Ici (coordinate (t, z))
    rw [theta, tailMax, hj]
    have h := heights_mem hz j
    exact ⟨le_min h.1 (le_max_left _ _), (min_le_left _ _).trans h.2⟩
  · exact fun _ _ hij =>
      Finset.sup'_mono _ (Finset.Ici_subset_Ici.mpr hij) Finset.nonempty_Ici

theorem theta_start (hz : z ∈ cube d) : theta (0, z) = 1 := by
  funext i
  apply le_antisymm
  · exact ((theta_mem_ordered (left_mem_Icc.mpr zero_le_one) hz).1 i (mem_univ _)).2
  · refine Finset.le_sup'_of_le _ (Finset.mem_Ici.mpr (Fin.le_last i)) ?_
    simp [coordinate, heights, ramp]

theorem theta_end (hz : z ∈ cube d) : theta (1, z) = 0 := by
  funext i
  refine Finset.sup'_eq_of_forall Finset.nonempty_Ici (coordinate (1, z)) fun j _ => ?_
  have h : ramp 1 j ≤ 0 := by unfold ramp; simp
  simp [coordinate, max_eq_left h, min_eq_right (heights_mem hz j).1]

theorem theta_one (ht : t ∈ Icc (0 : ℝ) 1) (z : Times 0) : theta (t, z) 0 = 1 - t := by
  unfold theta tailMax
  refine Finset.sup'_eq_of_forall Finset.nonempty_Ici (coordinate (t, z)) fun j _ => ?_
  have hj : j = 0 := Fin.eq_zero j
  subst j
  simp [coordinate, heights, ramp, Fin.snoc_zero, max_eq_right (sub_nonneg.mpr ht.2),
    min_eq_right (sub_le_self (1 : ℝ) ht.1)]

/-- The same Lipschitz constant works on all segments and across their knots. -/
theorem lipschitz_theta (d : ℕ) : LipschitzWith ((d : ℝ≥0) + 1) (theta (d := d)) := by
  have h (i : Fin (d + 1)) :
      LipschitzWith ((d : ℝ≥0) + 1) (fun w : ℝ × Times d => theta w i) := by
    refine LipschitzWith.of_le_add_mul _ fun x y => ?_
    refine Finset.sup'_le Finset.nonempty_Ici (coordinate x) fun j hj => ?_
    exact ((lipschitz_coordinate j).le_add_mul x y).trans
      (add_le_add (Finset.le_sup' (coordinate y) hj) le_rfl)
  exact fun x y => edist_pi_le_iff.mpr fun i => h i x y

theorem measurable_theta (d : ℕ) : Measurable (theta (d := d)) :=
  (lipschitz_theta d).continuous.measurable

end GlobalResolutions.Kernel
