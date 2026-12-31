module

public import GlobalResolutions.PauseHeightJet
public import GlobalResolutions.PauseStationary
public import GlobalResolutions.WordDifferential

@[expose] public section

/-!
# Integrating the lower height trace

Every active time supplies a speed factor. Their product equals
the Jacobian of the ordered time change, with positive sign.
-/

open Set Filter MeasureTheory GlobalResolutions.Kernel.Pause
open scoped Topology

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (f : ∀ k, Coefficient E A (m + 1) (q k))

/-- Removing the pause and changing all time variables gives the omitted-vertex
integral. The identity of integrals holds before any regularity assumptions. -/
theorem integral_lower_height (r : ℕ) (x : E) (j : Fin (m + 1)) :
    (∫ w, heightTop theta f r x j 0 w ∂measure (n + 1) m) =
      ∫ w, topValue (fun i => (Bar.Face.omitVertex j.castSucc.succ).pullForm (f i)) r x w
        ∂measure (n + 1) m := by
  have sub : active (n + 1) j ⊆ domain (n + 1) m := fun _ h => h.1
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (heightTop_inactive f r x j)]
  change (∫ w, heightTop theta f r x j 0 w
      ∂(volume.restrict (domain (n + 1) m)).restrict (active (n + 1) j)) = _
  rw [Measure.restrict_restrict_of_subset sub]
  exact (integral_congr_ae (heightTop_active j f r x)).trans (integral_collapse (n + 1) j _)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E} {f}
    (hf : ∀ k, Bar.SmoothForm P (f k)) (hx : x ∈ P) (r : ℕ) (j : Fin (m + 1))

include hf hx

theorem integrable_lower_height :
    Integrable (heightTop theta f r x j 0) (measure (n + 1) m) ∧
    Integrable (topValue (fun i => (Bar.Face.omitVertex j.castSucc.succ).pullForm (f i)) r x)
      (measure (n + 1) m) :=
  ⟨(integrable_heightTop hf hx r j (left_mem_Icc.mpr zero_le_one)).2,
    integrable_topValue (fun i => (hf i).pull (Bar.Face.omitVertex j.castSucc.succ)) hx r⟩

/-- The regularized lower traces converge to the pulled-back word on the smaller simplex. -/
theorem tendsto_lower_height [CompleteSpace A] :
    Tendsto (fun l => ∫ w, heightTop (smoothTheta l) f r x j 0 w ∂measure (n + 1) m)
      atTop (𝓝 (∫ w, topValue (fun i => (Bar.Face.omitVertex j.castSucc.succ).pullForm (f i))
        r x w ∂measure (n + 1) m)) := by
  rw [← integral_lower_height]
  exact tendsto_integral_heightTop hf hx r j (left_mem_Icc.mpr zero_le_one)

end GlobalResolutions.Kernel.TimeShuffle.Raw
