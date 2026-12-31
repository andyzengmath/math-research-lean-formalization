module

public import GlobalResolutions.PausePath
public import GlobalResolutions.PauseJacobian
public import GlobalResolutions.HeightSample
public import GlobalResolutions.PauseJetScale

@[expose] public section

/-!
# The lower height trace on the moving domain

Away from the exceptional heights the restricted path agrees on
a neighborhood with the path on the omitted face. The time change
pulls back the simultaneous differentiability set for the slots.
-/

open Set Filter MeasureTheory GlobalResolutions.Kernel.Pause
open scoped Topology

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N m : ℕ} (j : Fin (m + 1)) (i : Fin N) {w : Times N × Times m}

/-- The input for one slot after deleting the pause and pulling back the field. -/
theorem heightSample_lower (hz : w.2 ∈ cube m) :
    heightSample theta j 0 i w =
      (Bar.Face.omitVertex j.castSucc.succ).map (slotPath m i (collapse N j w)) :=
  theta_zero_height j (w.1 i) hz

private theorem heights_near (hz : ∀ k, w.2 k ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ v in 𝓝 w, v.2 ∈ cube m := by
  have hv : ∀ᶠ v in 𝓝 w, ∀ k, v.2 k ∈ Ioo (0 : ℝ) 1 := by
    refine eventually_all.mpr fun k => ?_
    have h : Continuous (fun v : Times N × Times m => v.2 k) :=
      (continuous_apply k).comp continuous_snd
    exact h.continuousAt (isOpen_Ioo.mem_nhds (hz k))
  exact hv.mono fun _ h k _ => Ioo_subset_Icc_self (h k)

/-- Differentiate the two restricted sample functions on their common source. -/
theorem fderiv_heightSample_lower (ht : ∀ k, w.1 k ∈ moving j)
    (hz : ∀ k, w.2 k ∈ Ioo (0 : ℝ) 1)
    (hd : DifferentiableAt ℝ (slotPath m i) (collapse N j w)) :
    fderiv ℝ (heightSample theta j 0 i) w =
      (Bar.Face.omitVertex j.castSucc.succ).linear.comp
        ((fderiv ℝ (slotPath m i) (collapse N j w)).comp (scale N m)) := by
  have dh := hd.hasFDerivAt.comp w (hasFDerivAt_collapse N j ht)
  have d := ((Bar.Face.omitVertex j.castSucc.succ).hasFDerivAt _).comp w dh
  apply HasFDerivAt.fderiv
  exact d.congr_of_eventuallyEq ((heights_near hz).mono fun _ hv => heightSample_lower j i hv)

variable {n : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ}

/-- Each independent time contributes one speed factor on the moving domain. -/
theorem heightTop_active (f : ∀ k, Coefficient E A (m + 1) (q k)) (r : ℕ) (x : E) :
    ∀ᵐ w ∂volume.restrict (active (n + 1) j),
      heightTop theta f r x j 0 w =
        speed m ^ (n + 1) • topValue
          (fun k => (Bar.Face.omitVertex j.castSucc.succ).pullForm (f k)) r x
          (collapse (n + 1) j w) := by
  have sub : active (n + 1) j ⊆ domain (n + 1) m := fun _ h => h.1
  filter_upwards [ae_restrict_mem (measurableSet_active (n + 1) j),
    ae_restrict_of_ae_restrict_of_subset sub (ae_heights (n + 1) m),
    (quasiMeasurePreserving_collapse (n + 1) j).ae (ae_slotPath (n + 1) m)]
    with w hw hz hd
  rw [heightTop_jet, topValue_jet]
  refine Eq.trans ?_ (jetTop_scaled_face f r x (Bar.Face.omitVertex j.castSucc.succ)
    (fun k => slotJet k (collapse (n + 1) j w)))
  apply congrArg (jetTop f r x direction)
  exact funext fun k => Prod.ext (heightSample_lower j k hw.1.2)
    (fderiv_heightSample_lower j k hw.2 hz (hd k).2.1)

end GlobalResolutions.Kernel.TimeShuffle.Raw
