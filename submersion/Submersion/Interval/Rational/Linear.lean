module

public import Submersion.Interval.Rational.Projection
public import Submersion.Interval.Rational.Extraction
public import Submersion.Interval.Local.LinearDivision

/-!
# Removing one real root, with a loss of one derivative

Two controlled divided differences give the new off-diagonal blocks.
The range condition is built into the projection at this particular
root, so the argument iterates through repeated factors.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local.Rational

variable {p d m : ℕ} {a z B : ℝ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Z : ℝ → Mat d p} {Y : ℝ → Rows H p} {W : Rows H d}

def projectionCost (m : ℕ) : ℝ := 2 + 2^m*2*2

theorem projection_bounds {P : Mat p p} (h : ‖P‖ ≤ 1)
    (ha : a ∈ Ioo (0:ℝ) (1/4)) (hz : z ∈ box a) (m : ℕ) :
    Bound (box (2*a)) m (fun t ↦ first P (t-z)) (projectionCost m) ∧
    Bound (box (2*a)) m (fun t ↦ second P (t-z)) (projectionCost m) := by
  have i : ‖eye p - P‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith only [h, eye_norm p])
  have b : ‖P‖ ≤ 2 := h.trans (by norm_num)
  have e := linear_bound ha hz m
  exact ⟨(constant_bound _ b).add (e.smul (constant_bound _ i)),
    (constant_bound _ i).add (e.smul (constant_bound _ b))⟩

def linearCost (p m : ℕ) (B : ℝ) :=
  let K := projectionCost (m+1)
  max K (max (productCost (m+1) p B K) (productCost (m+1) p K B))

theorem linear_nonneg (p m : ℕ) (B : ℝ) : 0 ≤ linearCost p m B := by
  unfold linearCost projectionCost
  positivity

theorem extract_linear (ha : a ∈ Ioo (0:ℝ) (1/4)) (hz : z ∈ box a)
    (bz : Bound (box (2*a)) (m+1) Z B) (by' : Bound (box (2*a)) (m+1) Y B)
    (zero : Compatible 0 (Z z) (Y z) W) :
    ∃ D E U R, Extraction (box (2*a)) m (linearCost p m B)
      (fun t ↦ t-z) Z Y D E U R := by
  obtain ⟨P, h⟩ := choose_projection (Y z)
  obtain ⟨bf, bs⟩ := projection_bounds h.bound ha hz (m+1)
  have center : z ∈ box (2*a) := box_mono (by linarith [ha.1]) hz
  have u := bz.mix_bound bf
  have r := bs.mix_bound by'
  have le : projectionCost (m+1) ≤ linearCost p m B := le_max_left _ _
  refine ⟨_, _, _, _, (bf.lower (Nat.le_succ _)).weaken le, (bs.lower (Nat.le_succ _)).weaken le,
    (u.divided_bound center).weaken ((le_max_left _ _).trans (le_max_right _ _)),
    (r.divided_bound center).weaken ((le_max_right _ _).trans (le_max_right _ _)),
    fun t _ ↦ ?_, ?_, ?_⟩
  · refine ⟨(h.pivot _).de, (h.pivot _).ed, ?_⟩
    intro e
    obtain rfl := sub_eq_zero.mp e
    exact (h.pivot _).root e
  · intro t ht
    rw [← sub_eq_smul u.on center ht]
    simp only [sub_self, first, zero_smul, add_zero, h.annihilates zero, sub_zero]
  · intro t ht
    rw [← sub_eq_smul r.on center ht]
    simp only [sub_self, second, zero_smul, add_zero, sub_mix, eye_mix, h.reproduces, sub_zero]

end Submersion.Interval.Local.Rational
