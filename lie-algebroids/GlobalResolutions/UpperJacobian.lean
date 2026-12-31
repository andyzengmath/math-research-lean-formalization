module

public import GlobalResolutions.UpperChart
public import GlobalResolutions.UpperProduct
import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-!
# Volume on the parametrized piece

First rescale the times. The determinant is positive. Regroup the
coordinates only after computing the change of measure, so this
argument never uses the sign of the coordinate permutation.
-/

open Set MeasureTheory

namespace GlobalResolutions.Kernel.Upper

variable (l r a b : ℕ) {c : ℝ}

private theorem volume_haar :
    (volume : Measure ((Times l × Times a) × (Times r × Times b))).IsAddHaarMeasure := by
  have single (N d : ℕ) : (volume : Measure (Times N × Times d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hl := single l a
  have hr := single r b
  rw [Measure.volume_eq_prod]
  infer_instance

/-- Push forward the weighted product measure under the two time rescalings. -/
theorem map_rescale (hc : c ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (weight l r c) •
      Measure.map (rescale l r a b c) ((measure l a).prod (measure r b)) =
      volume.restrict (rescale l r a b c '' (domain l a ×ˢ domain r b)) := by
  have := volume_haar l r a b
  have hs := ((measurable_ordered l).prod (measurable_cube a)).prod
    ((measurable_ordered r).prod (measurable_cube b))
  have hm := map_withDensity_abs_det_fderiv_eq_addHaar volume
    (s := domain l a ×ˢ domain r b) hs.nullMeasurableSet
    (f' := fun _ => dilation l r a b c)
    (fun w _ => (hasFDerivAt_rescale l r a b c w).hasFDerivWithinAt)
    (bijective_rescale l r a b hc).injective.injOn
  rw [det_dilation, abs_of_pos (weight_pos l r hc), withDensity_const,
    Measure.map_smul _ (measurable_rescale l r a b c).aemeasurable] at hm
  rw [prod_measure]
  exact hm

/-- The same factor applies to the full chart on any pair of ordered domains. -/
theorem map_chart_image (hc : c ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (weight l r c) •
      Measure.map (chart l r a b c) ((measure l a).prod (measure r b)) =
      volume.restrict (chart l r a b c '' (domain l a ×ˢ domain r b)) := by
  have he := (measurePreserving_join l r a b).restrict_image_emb
    (join l r a b).measurableEmbedding (rescale l r a b c '' (domain l a ×ˢ domain r b))
  have h := he.map_eq
  rw [← map_rescale l r a b hc, Measure.map_smul _ (join l r a b).measurable.aemeasurable,
    Measure.map_map (join l r a b).measurable (measurable_rescale l r a b c)] at h
  rw [chart, image_comp]
  exact h

end GlobalResolutions.Kernel.Upper
