module

public import GlobalResolutions.UpperJacobian
public import GlobalResolutions.UpperOrder

@[expose] public section

/-!
# Change of variables for one closed piece

The image is exact even at the seam and for the two empty-word
cuts. The weighted product measure gives the restricted volume.
-/

open Set MeasureTheory

namespace GlobalResolutions.Kernel.Upper

variable (l r a b : ℕ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)

include hc

theorem preimage_part :
    chart l r a b c ⁻¹' part (l + r) (a + b) l c = domain l a ×ˢ domain r b := by
  ext w
  rw [mem_preimage, chart_apply]
  exact mem_part_append hc _ _ _ _

theorem image_chart :
    chart l r a b c '' (domain l a ×ˢ domain r b) = part (l + r) (a + b) l c := by
  rw [← preimage_part l r a b hc, image_preimage_eq _ (bijective_chart l r a b hc).surjective]

/-- Volume on a closed piece is the pushforward of weighted product volume. -/
theorem map_chart :
    ENNReal.ofReal (weight l r c) •
      Measure.map (chart l r a b c) ((measure l a).prod (measure r b)) =
      volume.restrict (part (l + r) (a + b) l c) := by
  rw [map_chart_image l r a b hc, image_chart l r a b hc]

/-- Exceptional sets for the full height face pull back to null sets in either extreme
cut and in every intermediate product. -/
theorem quasiMeasurePreserving_chart :
    QuasiMeasurePreserving (chart l r a b c)
      ((measure l a).prod (measure r b)) (measure (l + r) (a + b)) := by
  refine ⟨(measurableEmbedding_chart l r a b hc).measurable.aemeasurable, ?_⟩
  have h : volume.restrict (part (l + r) (a + b) l c) ≤ measure (l + r) (a + b) :=
    Measure.restrict_mono (part_subset_domain _ _ _ _) le_rfl
  rw [← map_chart l r a b hc] at h
  exact (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr
    (weight_pos l r hc)).ne').trans h.absolutelyContinuous

variable {E : Type*} [NormedAddCommGroup E]

theorem integrableOn_part_iff (g : Times (l + r) × Times (a + b) → E) :
    IntegrableOn g (part (l + r) (a + b) l c) ↔
      Integrable (g ∘ chart l r a b c) ((measure l a).prod (measure r b)) := by
  rw [IntegrableOn, ← map_chart l r a b hc, integrable_smul_measure
    (ENNReal.ofReal_pos.mpr (weight_pos l r hc)).ne' ENNReal.ofReal_ne_top,
    (measurableEmbedding_chart l r a b hc).integrable_map_iff]

/-- No factorial is introduced by passing from the ordered piece to the product. -/
theorem integral_part [NormedSpace ℝ E] (g : Times (l + r) × Times (a + b) → E) :
    (∫ w in part (l + r) (a + b) l c, g w) =
      weight l r c • ∫ v, g (chart l r a b c v) ∂(measure l a).prod (measure r b) := by
  rw [← map_chart l r a b hc, integral_smul_measure,
    ENNReal.toReal_ofReal (weight_pos l r hc).le,
    (measurableEmbedding_chart l r a b hc).integral_map]

end GlobalResolutions.Kernel.Upper
