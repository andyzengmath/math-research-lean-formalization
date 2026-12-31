module

public import GlobalResolutions.IgusaTimeFibers
public import GlobalResolutions.MarkedJet

@[expose] public section

/-!
# Integrating the marked time with coefficients on both sides

The outer factors can depend on all retained times and shared heights.
An integrable product of their norms suffices, with no continuity
assumption on the factors.
-/

open MeasureTheory Set
open GlobalResolutions.Kernel.OrderedSlice

noncomputable section

namespace GlobalResolutions.Kernel.Bar.IgusaTime

variable {n d : ℕ} {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Insert the derivative evaluated on the actual time column of the path jet. -/
def weightedRate (i : Fin (n + 1)) (L R : Times n × Times d → A)
    (g : Form E A (d + 1) 0) (x : E) (w : Times (n + 1) × Times d) : A :=
  L (i.removeNth w.1, w.2) * rate g x w.2 (w.1 i) * R (i.removeNth w.1, w.2)

/-- Evaluate the function at a neighboring time or at a fixed endpoint. -/
def trace (a : Times n → ℝ) (L R : Times n × Times d → A)
    (g : Form E A (d + 1) 0) (x : E) (w : Times n × Times d) : A :=
  L w * value g x w.2 (a w.1) * R w

omit [NormedAlgebra ℝ A] in
private theorem integrable_between {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L R B : Ω → A} (hl : AEStronglyMeasurable L μ) (hr : AEStronglyMeasurable R μ)
    (hi : Integrable (fun w => ‖L w‖ * ‖R w‖) μ) (hb : AEStronglyMeasurable B μ)
    {C : ℝ} (hC : ∀ᵐ w ∂μ, ‖B w‖ ≤ C) : Integrable (fun w => L w * B w * R w) μ := by
  refine (hi.mul_const C).mono' ((hl.mul hb).mul hr) ?_
  filter_upwards [hC] with w hw
  calc
    _ ≤ ‖L w * B w‖ * ‖R w‖ := norm_mul_le _ _
    _ ≤ (‖L w‖ * ‖B w‖) * ‖R w‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = (‖L w‖ * ‖R w‖) * ‖B w‖ := mul_right_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {g : Form E A (d + 1) 0} {L R : Times n × Times d → A}
    (hg : SmoothForm P g) (hx : x ∈ P)
    (hl : AEStronglyMeasurable L (measure n d)) (hr : AEStronglyMeasurable R (measure n d))
    (hi : Integrable (fun w => ‖L w‖ * ‖R w‖) (measure n d))

include hg hx hl hr hi

theorem integrable_weightedRate (i : Fin (n + 1)) :
    Integrable (weightedRate i L R g x) (measure (n + 1) d) := by
  have hp := quasiMeasurePreserving_forget_time i d
  obtain ⟨hm, _, _, hb⟩ := bounds_of_compact_samples (isCompact_jetDomain d)
    (hg.exteriorDerivative.contDiffOn_jet (fun _ => (1, 0))) hx
    ((pathSamples d).measurable i) ((pathSamples d).mem i)
  exact integrable_between (hl.comp_quasiMeasurePreserving hp)
    (hr.comp_quasiMeasurePreserving hp) (integrable_forget_time i hi) hm hb

theorem integrable_trace {a : Times n → ℝ} (ha : Continuous a)
    (hm : MapsTo a (cube n) (Icc 0 1)) :
    Integrable (trace a L R g x) (measure n d) := by
  have hK : IsCompact (domain n d) :=
    (isCompact_ordered _).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have h : ContinuousOn (fun t => g (x, t) ![]) (ordered (d + 1)) :=
    fun _ ht => (((hg.contDiffWithinAt hx ht).differentiableWithinAt (by simp))
      |>.continuousAlternatingMap_apply_const ![]).continuousWithinAt
  have hc : ContinuousOn (fun w => value g x w.2 (a w.1)) (domain n d) :=
    h.comp ((lipschitz_theta d).continuous.comp
      ((ha.comp continuous_fst).prodMk continuous_snd)).continuousOn
      (fun _ hw => theta_mem_ordered (hm hw.1.1) hw.2)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  exact integrable_between hl hr hi (hc.aestronglyMeasurable hK.measurableSet)
    (ae_restrict_of_forall_mem hK.measurableSet hC)

/-- The two traces coincide when the neighboring times coincide. At the
first position the upper time is one, at the last the lower time is zero. -/
theorem integral_weightedRate [CompleteSpace A] (i : Fin (n + 1)) :
    (∫ w, weightedRate i L R g x w ∂measure (n + 1) d) =
      (∫ w, trace (upper i) L R g x w ∂measure n d) -
        ∫ w, trace (lower i) L R g x w ∂measure n d := by
  rw [integral_slices_cube i (integrable_weightedRate hg hx hl hr hi i),
    ← integral_sub (integrable_trace hg hx hl hr hi (continuous_upper i) (fun _ => upper_mem i))
      (integrable_trace hg hx hl hr hi (continuous_lower i) (fun _ => lower_mem i))]
  refine integral_congr_ae ((ae_integral_rate i hg hx).mono fun w hw => ?_)
  simpa only [trace, weightedRate, Fin.removeNth_insertNth, Fin.insertNth_apply_same] using
    hw (L w) (R w)

end GlobalResolutions.Kernel.Bar.IgusaTime
