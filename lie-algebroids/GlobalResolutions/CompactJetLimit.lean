module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Integrating stabilized samples on a compact domain

The approximating samples take values in one compact set. A continuous
test function on the product gives a common integrable bound. Eventual
equality almost everywhere suffices for the limiting sample.
-/

open Filter MeasureTheory
open scoped Topology

namespace GlobalResolutions.Kernel

variable {E J A : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    [TopologicalSpace J] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {K : Set E} {D : Set J} {f : ℕ → E → J} {g : E → J} {Φ : E × J → A}
    (hK : IsCompact K) (hD : IsCompact D) (hf : ∀ n, ContinuousOn (f n) K)
    (hin : ∀ n, Set.MapsTo (f n) K D) (hΦ : ContinuousOn Φ (K ×ˢ D))
    (he : ∀ᵐ x ∂μ.restrict K, ∀ᶠ n in atTop, f n x = g x)

include hK hD hf hin hΦ he

private theorem stable_samples :
    ((∀ n, IntegrableOn (fun x => Φ (x, f n x)) K μ) ∧
      IntegrableOn (fun x => Φ (x, g x)) K μ) ∧
    Tendsto (fun n => ∫ x in K, Φ (x, f n x) ∂μ) atTop
      (𝓝 (∫ x in K, Φ (x, g x) ∂μ)) := by
  have hi (n : ℕ) : IntegrableOn (fun x => Φ (x, f n x)) K μ :=
    (hΦ.comp' (continuousOn_id.prodMk (hf n))
      (fun _ hx => ⟨hx, hin n hx⟩)).integrableOn_compact hK
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => Φ (x, f n x)) (μ.restrict K) :=
    (hi n).1
  obtain ⟨C, hC⟩ := (hK.prod hD).exists_bound_of_continuousOn hΦ
  have hc : Integrable (fun _ => C) (μ.restrict K) := integrableOn_const hK.measure_ne_top
  have hb (n : ℕ) : ∀ᵐ x ∂μ.restrict K, ‖Φ (x, f n x)‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hC _ ⟨hx, hin n hx⟩
  have hl : ∀ᵐ x ∂μ.restrict K, Tendsto (fun n => Φ (x, f n x)) atTop (𝓝 (Φ (x, g x))) := by
    filter_upwards [he] with x hx
    exact tendsto_nhds_of_eventually_eq (hx.mono fun n hn => congrArg (fun u => Φ (x, u)) hn)
  refine ⟨⟨hi, hc.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl) ?_⟩,
    tendsto_integral_of_dominated_convergence (fun _ => C) hm hc hb hl⟩
  filter_upwards [he, ae_restrict_mem hK.measurableSet] with x hxe hx
  obtain ⟨n, hn⟩ := hxe.exists
  rw [← hn]
  exact hC _ ⟨hx, hin n hx⟩

/-- The test function is integrable along every approximant and along the limit. -/
theorem integrableOn_of_stable_samples :
    (∀ n, IntegrableOn (fun x => Φ (x, f n x)) K μ) ∧
      IntegrableOn (fun x => Φ (x, g x)) K μ :=
  (stable_samples hK hD hf hin hΦ he).1

/-- Almost everywhere stabilization of the samples gives convergence of the integrals. -/
theorem tendsto_integral_of_stable_samples [CompleteSpace A] :
    Tendsto (fun n => ∫ x in K, Φ (x, f n x) ∂μ) atTop
      (𝓝 (∫ x in K, Φ (x, g x) ∂μ)) :=
  (stable_samples hK hD hf hin hΦ he).2

end GlobalResolutions.Kernel
