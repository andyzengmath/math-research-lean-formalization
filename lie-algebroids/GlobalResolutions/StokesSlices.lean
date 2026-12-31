module

public import GlobalResolutions.OrderedCubeSlice

@[expose] public section

/-!
# Stokes traces for a single coordinate

Ordered times range between their neighbors. Each free height ranges
over the full unit interval. Both slice formulas retain the original
order of all other coordinates.
-/

open Set MeasureTheory

namespace GlobalResolutions.Kernel.Stokes

open OrderedSlice

variable {n N d : ℕ} {A : Type*} [NormedAddCommGroup A]

private theorem integrable_on_domain {H : Times N × Times d → A}
    (hH : ContinuousOn H (cube N ×ˢ cube d)) : Integrable H (measure N d) :=
  ContinuousOn.integrableOn_compact
    ((isCompact_ordered _).prod (isCompact_univ_pi fun _ => isCompact_Icc))
    (hH.mono fun _ h => ⟨h.1.1, h.2⟩)

variable [NormedSpace ℝ A]

/-- Fubini in a free height, with the full ordered time tuple retained. -/
private theorem integral_height_slices (j : Fin (d + 1)) {H : Times N × Times (d + 1) → A}
    (hH : Integrable H (measure N (d + 1))) :
    (∫ v, H v ∂measure N (d + 1)) =
      ∫ w, ∫ s in Icc (0 : ℝ) 1, H (w.1, j.insertNth s w.2) ∂volume ∂measure N d := by
  let split := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j
  let joinHeight : Times d × ℝ ≃ᵐ Times (d + 1) := MeasurableEquiv.prodComm.trans split.symm
  have hj : MeasurePreserving joinHeight volume volume := by
    have hc : MeasurePreserving (MeasurableEquiv.prodComm : Times d × ℝ ≃ᵐ ℝ × Times d)
        volume volume := Measure.measurePreserving_swap
    exact hc.trans (MeasurePreserving.symm split (volume_preserving_piFinSuccAbove _ j))
  let join := MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl (Times N)).prodCongr joinHeight)
  have hv : MeasurePreserving join volume volume := by
    have h : MeasurePreserving ((MeasurableEquiv.refl (Times N)).prodCongr joinHeight)
        volume volume :=
      (MeasurePreserving.id (volume : Measure (Times N))).prod hj
    exact volume_preserving_prodAssoc.trans h
  have hs : join ⁻¹' domain N (d + 1) = domain N d ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨⟨t, z⟩, s⟩
    change t ∈ ordered N ∧ j.insertNth s z ∈ cube (d + 1) ↔
      (t ∈ ordered N ∧ z ∈ cube d) ∧ s ∈ Icc (0 : ℝ) 1
    constructor
    · rintro ⟨ht, hz⟩
      exact ⟨⟨ht, fun i _ => by simpa using hz (j.succAbove i) (mem_univ _)⟩,
        by simpa using hz j (mem_univ _)⟩
    · exact fun h => ⟨h.1.1, insertNth_mem_cube j h.2 h.1.2⟩
  have hp : MeasurePreserving join ((measure N d).prod (volume.restrict (Icc (0 : ℝ) 1)))
      (measure N (d + 1)) := by
    rw [measure, Measure.prod_restrict, ← Measure.volume_eq_prod, ← hs]
    exact hv.restrict_preimage ((measurable_ordered _).prod (measurable_cube _))
  exact (hp.integral_comp' H).symm.trans (integral_prod _ (hp.integrable_comp_of_integrable hH))

variable [CompleteSpace A]

private theorem integral_interval_deriv {f g : ℝ → A} {a b : ℝ}
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (g s) (Icc 0 1) s)
    (hg : ContinuousOn g (Icc 0 1)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ s in Icc a b, g s) = f b - f a := by
  have hs := Icc_subset_Icc ha hb
  have hf : ContinuousOn f (Icc a b) :=
    fun s h => (hD s (hs h)).continuousWithinAt.mono hs
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf ?_
    (ContinuousOn.intervalIntegrable_of_Icc hab (hg.mono hs))
  intro s h
  exact (hD s (hs (Ioo_subset_Icc_self h))).hasDerivAt
    (Icc_mem_nhds (ha.trans_lt h.1) (h.2.trans_le hb))

/-- Integration of one time derivative gives its upper trace minus its lower trace.
The two traces agree when the neighboring times coincide. -/
theorem integral_time_deriv (i : Fin (n + 1)) {F G : Times (n + 1) × Times d → A}
    (hF : ContinuousOn F (cube (n + 1) ×ˢ cube d))
    (hG : ContinuousOn G (cube (n + 1) ×ˢ cube d))
    (hD : ∀ w ∈ cube n ×ˢ cube d, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u => F (i.insertNth u w.1, w.2))
        (G (i.insertNth s w.1, w.2)) (Icc 0 1) s) :
    (∫ v, G v ∂measure (n + 1) d) =
      (∫ w, F (i.insertNth (upper i w.1) w.1, w.2) ∂measure n d) -
        ∫ w, F (i.insertNth (lower i w.1) w.1, w.2) ∂measure n d := by
  have trace (a : Times n → ℝ) (ha : Continuous a) (hm : MapsTo a (cube n) (Icc 0 1)) :
      Integrable (fun w => F (i.insertNth (a w.1) w.1, w.2)) (measure n d) := by
    refine integrable_on_domain (hF.comp' ?_ ?_)
    · exact ((continuous_insertNth i (ha.comp continuous_fst) continuous_fst).prodMk
        continuous_snd).continuousOn
    · exact fun _ hw => ⟨insertNth_mem_cube i (hm hw.1) hw.1, hw.2⟩
  rw [integral_slices_cube i (integrable_on_domain hG), ← integral_sub
    (trace _ (continuous_upper i) (fun _ => upper_mem i))
    (trace _ (continuous_lower i) (fun _ => lower_mem i))]
  apply setIntegral_congr_fun ((measurable_ordered _).prod (measurable_cube _))
  intro w hw
  refine integral_interval_deriv (hD w ⟨hw.1.1, hw.2⟩) ?_
    (lower_mem i hw.1.1).1 (lower_le_upper i hw.1) (upper_mem i hw.1.1).2
  exact hG.comp' ((continuous_insertNth i continuous_id continuous_const).prodMk
    continuous_const).continuousOn (fun _ hs => ⟨insertNth_mem_cube i hs hw.1.1, hw.2⟩)

/-- Integration in a shared height gives the two opposite cube faces. -/
theorem integral_height_deriv (j : Fin (d + 1)) {F G : Times N × Times (d + 1) → A}
    (hF : ContinuousOn F (cube N ×ˢ cube (d + 1)))
    (hG : ContinuousOn G (cube N ×ˢ cube (d + 1)))
    (hD : ∀ w ∈ cube N ×ˢ cube d, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u => F (w.1, j.insertNth u w.2))
        (G (w.1, j.insertNth s w.2)) (Icc 0 1) s) :
    (∫ v, G v ∂measure N (d + 1)) =
      (∫ w, F (w.1, j.insertNth 1 w.2) ∂measure N d) -
        ∫ w, F (w.1, j.insertNth 0 w.2) ∂measure N d := by
  have trace (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      Integrable (fun w => F (w.1, j.insertNth s w.2)) (measure N d) := by
    refine integrable_on_domain (hF.comp' ?_ ?_)
    · exact (continuous_fst.prodMk (continuous_insertNth j continuous_const
        continuous_snd)).continuousOn
    · exact fun _ hw => ⟨hw.1, insertNth_mem_cube j hs hw.2⟩
  rw [integral_height_slices j (integrable_on_domain hG), ← integral_sub
    (trace 1 (right_mem_Icc.mpr zero_le_one)) (trace 0 (left_mem_Icc.mpr zero_le_one))]
  apply setIntegral_congr_fun ((measurable_ordered _).prod (measurable_cube _))
  intro w hw
  refine integral_interval_deriv (hD w ⟨hw.1.1, hw.2⟩) ?_ le_rfl zero_le_one le_rfl
  exact hG.comp' (continuous_const.prodMk (continuous_insertNth j continuous_id
    continuous_const)).continuousOn (fun _ hs => ⟨hw.1.1, insertNth_mem_cube j hs hw.2⟩)

end GlobalResolutions.Kernel.Stokes
