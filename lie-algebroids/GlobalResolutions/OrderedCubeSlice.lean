module

public import GlobalResolutions.OrderedSlice

@[expose] public section

/-!
# Integration in one ordered time with the shared cube fixed

Separating one time leaves the other times in their original order.
The admissible times form the closed interval between their neighbors.
Its length is at most one, so forgetting the time preserves integrability
of bounds on the remaining variables.
-/

open Set MeasureTheory

noncomputable section

namespace GlobalResolutions.Kernel.OrderedSlice

variable {n d : ℕ}

private theorem measurable_domain (n d : ℕ) : MeasurableSet (domain n d) :=
  (measurable_ordered n).prod (measurable_cube d)

private def splitTime (i : Fin (n + 1)) (d : ℕ) :
    Times (n + 1) × Times d ≃ᵐ ℝ × Times n × Times d :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).prodCongr
    (MeasurableEquiv.refl (Times d))).trans MeasurableEquiv.prodAssoc

variable (i : Fin (n + 1))

private theorem volume_preserving_splitTime (d : ℕ) :
    MeasurePreserving (splitTime i d) volume volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have h : MeasurePreserving (e.prodCongr (MeasurableEquiv.refl (Times d))) volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).prod
      (MeasurePreserving.id (volume : Measure (Times d)))
  exact h.trans volume_preserving_prodAssoc

/-- The marginal on the retained times and cube is bounded by their usual measure. -/
theorem measure_forget_time_le (d : ℕ) :
    (measure (n + 1) d).map (fun v => (i.removeNth v.1, v.2)) ≤ measure n d := by
  have hp : (measure (n + 1) d).map (splitTime i d) ≤
      (volume.restrict (Icc (0 : ℝ) 1)).prod (measure n d) := by
    have hs : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ domain n d) :=
      measurableSet_Icc.prod (measurable_domain n d)
    have he := (volume_preserving_splitTime i d).restrict_preimage hs
    change _ ≤ (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (domain n d))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← he.map_eq]
    refine Measure.map_mono (Measure.restrict_mono ?_ le_rfl) (splitTime i d).measurable
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    change t i ∈ Icc (0 : ℝ) 1 ∧ i.removeNth t ∈ ordered n ∧ z ∈ cube d
    exact ⟨ht.1 i (mem_univ _), ⟨fun j _ => ht.1 (i.succAbove j) (mem_univ _),
      fun _ _ hj => ht.2 (i.strictMono_succAbove.monotone hj)⟩, hz⟩
  change (measure (n + 1) d).map (Prod.snd ∘ splitTime i d) ≤ measure n d
  rw [← Measure.map_map measurable_snd (splitTime i d).measurable]
  refine (Measure.map_mono hp measurable_snd).trans ?_
  rw [Measure.map_snd_prod, Measure.restrict_apply_univ, Real.volume_Icc]
  simp

theorem quasiMeasurePreserving_forget_time (d : ℕ) :
    QuasiMeasurePreserving (fun v => (i.removeNth v.1, v.2)) (measure (n + 1) d) (measure n d) :=
  ⟨(measurable_snd.comp (splitTime i d).measurable).aemeasurable,
    (measure_forget_time_le i d).absolutelyContinuous⟩

variable {A : Type*} [NormedAddCommGroup A] {H : Times (n + 1) × Times d → A}

theorem integrable_forget_time {K : Times n × Times d → A} (hK : Integrable K (measure n d)) :
    Integrable (fun v => K (i.removeNth v.1, v.2)) (measure (n + 1) d) :=
  (hK.mono_measure (measure_forget_time_le i d)).comp_aemeasurable
    (quasiMeasurePreserving_forget_time i d).aemeasurable

/-- A bound on almost every retained tuple, uniform in the admissible marked time. -/
theorem integrable_of_bound_forget_time {K : Times n × Times d → ℝ}
    (hH : AEStronglyMeasurable H (measure (n + 1) d)) (hK : Integrable K (measure n d))
    (hb : ∀ᵐ w ∂measure n d, ∀ s ∈ Icc (lower i w.1) (upper i w.1),
      ‖H (i.insertNth s w.1, w.2)‖ ≤ K w) :
    Integrable H (measure (n + 1) d) := by
  refine (integrable_forget_time i hK).mono' hH ?_
  filter_upwards [(quasiMeasurePreserving_forget_time i d).ae hb,
    ae_restrict_mem (measurable_domain (n + 1) d)] with v hv h
  have hm : i.insertNth (v.1 i) (i.removeNth v.1) ∈ ordered (n + 1) := by
    rw [Fin.insertNth_self_removeNth]
    exact h.1
  have hs := ((insertNth_mem_ordered_iff i).mp hm).2
  simpa only [Fin.insertNth_self_removeNth] using hv (v.1 i) hs

private theorem integrable_split_indicator (h : Integrable H (measure (n + 1) d)) :
    Integrable ((domain (n + 1) d).indicator H ∘ (splitTime i d).symm)
      ((volume : Measure ℝ).prod (volume : Measure (Times n × Times d))) := by
  have he := MeasurePreserving.symm (splitTime i d) (volume_preserving_splitTime i d)
  exact he.integrable_comp_of_integrable ((integrable_indicator_iff
    (measurable_domain (n + 1) d)).2 h)

variable [NormedSpace ℝ A]

private theorem integral_split_indicator (H : Times (n + 1) × Times d → A)
    (w : Times n × Times d) :
    (∫ s : ℝ, ((domain (n + 1) d).indicator H ∘ (splitTime i d).symm) (s, w)) =
      (domain n d).indicator (fun u =>
        ∫ s in Icc (lower i u.1) (upper i u.1), H (i.insertNth s u.1, u.2)) w := by
  change (∫ s, (domain (n + 1) d).indicator H (i.insertNth s w.1, w.2)) = _
  have hm (s : ℝ) : (i.insertNth s w.1, w.2) ∈ domain (n + 1) d ↔
      w ∈ domain n d ∧ s ∈ Icc (lower i w.1) (upper i w.1) := by
    simp only [domain, mem_prod, insertNth_mem_ordered_iff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  by_cases hw : w ∈ domain n d
  · rw [indicator_of_mem hw, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s => by
      simp only [indicator, hm, hw, true_and]
  · simp [indicator, hm, hw]

/-- Apply this to the norm of H for integrability of the fiberwise norm integral. -/
theorem integrable_slices_cube (h : Integrable H (measure (n + 1) d)) :
    Integrable (fun w : Times n × Times d =>
      ∫ s in Icc (lower i w.1) (upper i w.1), H (i.insertNth s w.1, w.2)) (measure n d) := by
  refine (integrable_indicator_iff (measurable_domain n d)).1 ?_
  exact (integrable_split_indicator i h).integral_prod_right.congr
    (Filter.Eventually.of_forall (integral_split_indicator i H))

/-- Fubini in the marked time for a word with shared cube parameters. -/
theorem integral_slices_cube (h : Integrable H (measure (n + 1) d)) :
    (∫ v, H v ∂measure (n + 1) d) =
      ∫ w, ∫ s in Icc (lower i w.1) (upper i w.1), H (i.insertNth s w.1, w.2) ∂volume
        ∂measure n d := by
  have he := MeasurePreserving.symm (splitTime i d) (volume_preserving_splitTime i d)
  rw [← integral_indicator (measurable_domain (n + 1) d), ← he.integral_comp',
    ← integral_indicator (measurable_domain n d)]
  refine (integral_prod_symm _ (integrable_split_indicator i h)).trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall (integral_split_indicator i H))

end GlobalResolutions.Kernel.OrderedSlice
