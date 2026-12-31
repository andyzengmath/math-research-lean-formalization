module

public import GlobalResolutions.FunctionDeletion
public import GlobalResolutions.FunctionSegment
public import GlobalResolutions.FunctionJoins
public import GlobalResolutions.FunctionSuspended

@[expose] public section

/-!
# The signed derivative inside a word

The inversion correction counts all earlier times and all earlier
form arguments. Both traces use the same shortened word.
-/

open MeasureTheory
open GlobalResolutions.Kernel.Twist GlobalResolutions.Kernel.TimeShuffle

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FunctionWord

variable {d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace A] {P : Set E} {x : E}
    (l r : List (Letter E A d)) (t : ℤ) (g : Forms E A (d + 1))

theorem suspended_derived (hg : SmoothForms P g) (hw : regular P (l ++ r)) (hx : x ∈ P) :
    suspended (l ++ derived t g :: r) x =
      (-1 : ℝ) ^ raisedCost (degrees l) t (degrees r) •
        (wall (l ++ r) l.length l.length (g 0) x -
          wall (l ++ r) l.length (l.length + 1) (g 0) x) := by
  obtain ⟨n, i, v, hi, hv, ha, hr, _⟩ := index_slot l r (derived t g)
  have hretain (j : Fin n) : SmoothForms P (v (i.succAbove j)).2.2 :=
    hw (v (i.succAbove j)) (by rw [← hr]; exact List.mem_ofFn.mpr ⟨j, rfl⟩)
  have h := rawFin_marked v i g hg hretain hx (by rw [ha]; rfl) (by rw [ha]; rfl)
  have hprefix : ord (degrees l) = ∑ k ∈ Finset.Iio i, (v k).2.1.val := by
    have hl : l = (List.ofFn v).take i.val := by rw [hi, hv, List.take_left]
    rw [hl, degrees, List.map_take, List.map_ofFn]
    exact ord_take_ofFn (fun j => (v j).1) (fun j => (v j).2.1.val) i
  simp only [← raw_ofFn, hv, ← wall_ofFn, hi, hr, ← hprefix] at h
  rw [suspended, h, smul_smul, raisedCost, zpow_add₀ (by simp : (-1 : ℝ) ≠ 0), zpow_natCast]
  simp only [degrees, derived, List.map_append, List.map_cons, List.length_map, Fin.val_one]

end GlobalResolutions.Kernel.Bar.FunctionWord
