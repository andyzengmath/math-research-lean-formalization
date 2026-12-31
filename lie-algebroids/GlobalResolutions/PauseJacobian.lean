module

public import GlobalResolutions.PauseImage
public import GlobalResolutions.PauseDerivative
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-!
# The ordered change of variables after removing a pause

The image misses only finitely many coordinate hyperplanes. The
Jacobian converts the active integral to the whole shorter domain.
-/

open Set MeasureTheory

namespace GlobalResolutions.Kernel.Pause

variable {m : ℕ} (N : ℕ) (j : Fin (m + 1))

private theorem volume_prod_haar (m : ℕ) :
    (volume : Measure (Times N × Times m)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- Null exceptions in the shorter word pull back to null exceptions
on the part of the original domain where all times move. -/
theorem quasiMeasurePreserving_collapse :
    QuasiMeasurePreserving (collapse N j) (volume.restrict (active N j)) (measure N m) := by
  have := volume_prod_haar N m
  have hd (w) (hw : w ∈ active N j) := (hasFDerivAt_collapse N j hw.2).hasFDerivWithinAt
    (s := active N j)
  have hcont : ContinuousOn (collapse N j) (active N j) :=
    fun w hw => (hd w hw).continuousWithinAt
  have hm := hcont.aemeasurable (μ := volume) (measurableSet_active N j)
  have hmap := map_withDensity_abs_det_fderiv_eq_addHaar volume
    (measurableSet_active N j).nullMeasurableSet (f' := fun _ => scale N m) hd (injOn_collapse N j)
  have hp := pow_pos (speed_pos m) N
  rw [det_scale, abs_of_pos hp, withDensity_const, Measure.map_smul _ hm,
    Measure.restrict_congr_set (image_collapse_ae N j)] at hmap
  refine ⟨hm, ?_⟩
  unfold GlobalResolutions.Kernel.measure
  rw [← hmap]
  exact Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr hp).ne'

/-- Change all ordered times at once, retaining the shared cube.
The determinant on the moving part is positive. -/
theorem integral_collapse {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (g : Times N × Times m → A) :
    (∫ w in active N j, speed m ^ N • g (collapse N j w)) = ∫ w, g w ∂measure N m := by
  have := volume_prod_haar N m
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_active N j) (f' := fun _ => scale N m)
    (fun _ hw => (hasFDerivAt_collapse N j hw.2).hasFDerivWithinAt)
    (injOn_collapse N j) g
  rw [Measure.restrict_congr_set (image_collapse_ae N j), det_scale,
    abs_of_pos (pow_pos (speed_pos m) N)] at h
  exact h.symm

end GlobalResolutions.Kernel.Pause
