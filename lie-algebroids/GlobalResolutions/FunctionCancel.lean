module

public import GlobalResolutions.FunctionListMerge
public import GlobalResolutions.FunctionListDifferential

@[expose] public section

/-!
# Cancellation at a marked letter

At each interior wall the value of the function is multiplied on the
side fixed by the original word. At an exterior wall its value at the
vertex factors out of the integral.
-/

open MeasureTheory
open GlobalResolutions.Kernel.Twist GlobalResolutions.Kernel.TimeShuffle

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FunctionWord

variable {d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace A] {P : Set E} {x : E}
    (l r : List (Letter E A d)) (t : ℤ) (g : Forms E A (d + 1))
    (hw : regular P (l ++ r)) (hx : x ∈ P)

include hw hx

theorem upper_preceding (hdeg : l = [] → ord (degrees r) = r.length + d) :
    (-1 : ℝ) ^ raisedCost (degrees l) t (degrees r) •
        wall (l ++ r) l.length l.length (g 0) x +
      preceding suspended l r t g x =
    if l.length = 0 then
      -((-1 : ℝ) ^ (t + t * ((d : ℤ) + 1)) • (g 0 (x, 0) ![] * suspended r x))
    else 0 := by
  have hn : (-1 : ℝ) ≠ 0 := by simp
  cases l using List.reverseRecOn with
  | nil =>
    have hc := raisedCost_nil_left (degrees r) t (d := d)
      (by simpa only [degrees, List.length_map] using hdeg rfl)
    rw [List.nil_append] at hw
    rw [List.nil_append, List.length_nil, ite_eq_left rfl, preceding, dite_eq_left rfl, add_zero,
      wall_first r hw hx (g 0), show degrees ([] : List (Letter E A d)) = [] from rfl, hc,
      suspended, mul_smul_comm, smul_smul, ← neg_smul]
    congr 1
    simp only [zpow_add₀ hn, zpow_one]
    ring
  | append_singleton u a _ =>
    have hc : (-1 : ℝ) ^ raisedCost (degrees (u ++ [a])) t (degrees r) =
        (-1 : ℝ) ^ (cost (degrees (u ++ mergeLeft a t g :: r)) + 1) := by
      simpa only [degrees, List.map_append, List.map_cons, List.map_nil, mergeLeft] using
        raisedCost_merge_left (degrees u) (degrees r) t (a.1, a.2.1.val)
    rw [ite_eq_right (by simp), preceding, dite_eq_right (by simp), List.dropLast_concat,
      List.getLast_append_singleton, suspended, raw_mergeLeft, hc, zpow_add₀ hn, zpow_one,
      mul_neg_one, neg_smul, List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton, neg_add_cancel]

theorem lower_following :
    (-1 : ℝ) ^ raisedCost (degrees l) t (degrees r) •
        wall (l ++ r) l.length (l.length + 1) (g 0) x +
      (-1 : ℝ) ^ t • following suspended l r t g x =
    if r.length = 0 then -(suspended l x * g 0 (x, 1) ![]) else 0 := by
  have hn : (-1 : ℝ) ≠ 0 := by simp
  cases r with
  | nil =>
    rw [List.append_nil] at hw
    rw [List.append_nil, List.length_nil, ite_eq_left rfl, following, smul_zero, add_zero,
      wall_last l hw hx (g 0), show degrees ([] : List (Letter E A d)) = [] from rfl,
      raisedCost_nil_right, zpow_add₀ hn, zpow_one, mul_neg_one, neg_smul, suspended,
      smul_mul_assoc]
    rfl
  | cons a v =>
    have hc : (-1 : ℝ) ^ raisedCost (degrees l) t (degrees (a :: v)) =
        (-1 : ℝ) ^ (cost (degrees (l ++ mergeRight a t g :: v)) + 1 + t +
          t * (a.2.1.val : ℤ)) := by
      simpa only [degrees, List.map_append, List.map_cons, mergeRight] using
        raisedCost_merge_right (degrees l) (degrees v) t (a.1, a.2.1.val)
    rw [ite_eq_right (by simp), following, suspended, raw_mergeRight, smul_smul, smul_smul, hc]
    apply neg_eq_iff_add_eq_zero.mp
    rw [← neg_smul]
    congr 1
    simp only [zpow_add₀ hn, zpow_one]
    ring

end GlobalResolutions.Kernel.Bar.FunctionWord
