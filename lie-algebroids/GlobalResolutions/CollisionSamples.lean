module

public import GlobalResolutions.CollisionAxes
public import GlobalResolutions.IgusaTangents
public import GlobalResolutions.StokesFaces
public import GlobalResolutions.StokesMaps

@[expose] public section

/-!
# Shared samples on a collision face

The two adjacent positions sample the same time on the face.
Their restricted maps coincide, so Lean assigns them the same
`fderiv` at every point, including creases of the clipped path.
-/

open GlobalResolutions.Kernel.Stokes

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ}

theorem dup_coordinate (i : Fin n) (j : Fin (n + 1)) (t : Times n) :
    (Bar.Face.omitVertex i.castSucc.succ).map t j = t (foldSlot i j) := by
  rw [Fin.succ_castSucc, ← insert_upper]
  rcases i.succ.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
  · simp [OrderedSlice.upper]
  · simp

/-- Differentiate after duplicating the common time in the face parameters. -/
theorem dup_jet (p : ℝ × Times (m + 1) → Times (m + 2))
    (i : Fin n) (w : Times n × Times (m + 1)) (j : Fin (n + 1)) :
    affineSamples p
      (fun h : Fin (n + 1) => sampleTimeL (m + 1) h (timeFace (m + 1) i.castSucc.succ 0))
      (fun h => (sampleTimeL (m + 1) h).comp (timeTangent (m + 1) i.castSucc.succ)) w j =
      affineSamples p 0 (sampleTimeL (m + 1)) w (foldSlot i j) := by
  simp only [affineSamples, ContinuousLinearMap.comp_apply, ← map_add, ← timeFace_affine,
    Pi.zero_apply, zero_add]
  simp only [sampleTimeL_apply, sampleTime, timeFace, dup_coordinate]

end GlobalResolutions.Kernel.TimeShuffle.Raw
