module

public import GlobalResolutions.PauseRamps
public import GlobalResolutions.StokesFaces
import GlobalResolutions.IgusaTail

@[expose] public section

/-!
# The clipped path on a lower height face

The zero coordinate leaves the retained tail maxima intact. At the
missing position the next tail maximum repeats, as on the simplex
face omitting the corresponding interior vertex.
-/

namespace GlobalResolutions.Kernel.Pause

open Igusa

variable {m : ℕ} {x : Times (m + 2)} {y : Times (m + 1)}

private theorem tail_retain (j : Fin (m + 1)) (h₀ : x j.castSucc = 0)
    (hl : 0 ≤ y (Fin.last m)) (hr : ∀ k, x (j.castSucc.succAbove k) = y k)
    (k : Fin (m + 1)) :
    tailMax x (j.castSucc.succAbove k) = tailMax y k := by
  have hm := j.castSucc.strictMono_succAbove
  apply le_antisymm
  · refine Finset.sup'_le Finset.nonempty_Ici _ fun a ha => ?_
    rcases j.castSucc.eq_self_or_eq_succAbove a with h | ⟨b, h⟩ <;> subst a
    · rw [h₀]
      exact Finset.le_sup'_of_le _ (Finset.mem_Ici.mpr (Fin.le_last k)) hl
    · rw [hr]
      exact Finset.le_sup' y (Finset.mem_Ici.mpr (hm.le_iff_le.mp (Finset.mem_Ici.mp ha)))
  · refine Finset.sup'_le Finset.nonempty_Ici _ fun b hb => ?_
    exact Finset.le_sup'_of_le _
      (Finset.mem_Ici.mpr (hm.monotone (Finset.mem_Ici.mp hb))) (hr b).ge

private theorem tail_face (j : Fin (m + 1)) (h₀ : x j.castSucc = 0)
    (hl : 0 ≤ y (Fin.last m)) (hr : ∀ k, x (j.castSucc.succAbove k) = y k) :
    tailMax x = (Bar.Face.omitVertex j.castSucc.succ).map (tailMax y) := by
  rw [← Stokes.insert_lower, Fin.eq_insertNth_iff]
  constructor
  · have hj : tailMax x j.succ = tailMax y j := by
      simpa only [Fin.succAbove_castSucc_self] using tail_retain j h₀ hl hr j
    have hy : 0 ≤ tailMax y j :=
      Finset.le_sup'_of_le _ (Finset.mem_Ici.mpr (Fin.le_last j)) hl
    rw [← foldTail_max, foldTail_castSucc, foldTail_max, hj, h₀, max_eq_left hy]
    simp only [OrderedSlice.lower, Fin.val_castSucc, dite_eq_left j.isLt]
  · funext k
    rw [Fin.removeNth_apply]
    exact tail_retain j h₀ hl hr k

/-- A zero height deletes a time interval and duplicates a simplex coordinate. -/
theorem theta_zero_height (j : Fin (m + 1)) (t : ℝ) {z : Times m} (hz : z ∈ cube m) :
    theta (t, (j.insertNth 0 z : Times (m + 1))) =
      (Bar.Face.omitVertex j.castSucc.succ).map (theta (erase j t, z)) := by
  refine tail_face j (coordinate_zero j t z) ?_ (coordinate_retain j t hz)
  simp [coordinate, heights]

end GlobalResolutions.Kernel.Pause
