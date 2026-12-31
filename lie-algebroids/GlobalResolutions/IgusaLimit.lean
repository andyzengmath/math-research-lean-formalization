module

public import GlobalResolutions.CompactJetLimit
public import GlobalResolutions.FormSamples
public import GlobalResolutions.IgusaTangents

@[expose] public section

/-!
# Integrating the tangential jets of smoothed paths

An affine substitution may repeat a time, fix a cube coordinate, or
lie entirely in a crease. The compact bound and the almost-everywhere
stabilization both use derivatives on the parameter space.
-/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace GlobalResolutions.Kernel

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {d : ℕ} (b : ι → ℝ × Times d) (L : ι → E →L[ℝ] (ℝ × Times d))
    (hz : ∀ x ∈ K, ∀ i, (b i + L i x).2 ∈ cube d)

include hz in
private theorem smoothTheta_compact_samples :
    ∃ D : Set (ι → TangentJet E d), IsCompact D ∧
      D ⊆ {u | ∀ i, (u i).1 ∈ ordered (d + 1)} ∧
      ∀ n, MapsTo (affineSamples (smoothTheta n) b L) K D := by
  obtain ⟨C, hC⟩ := smoothTheta_affine_bound (E := E) d
  let box (i : ι) : Set (TangentJet E d) :=
    ordered (d + 1) ×ˢ Metric.closedBall 0 ((C : ℝ) * ‖L i‖)
  have hbox (i : ι) : IsCompact (box i) :=
    (isCompact_ordered _).prod (isCompact_closedBall _ _)
  refine ⟨_, isCompact_pi_infinite hbox, fun _ hu i => (hu i).1, ?_⟩
  intro n x hx i
  refine ⟨smoothTheta_mem_ordered n _ (hz x hx i), ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hC n _ _ _

variable [MeasurableSpace E] [BorelSpace E] [Finite ι] {μ : Measure E} [μ.IsAddHaarMeasure]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {Φ : E × (ι → TangentJet E d) → A} (hK : IsCompact K)
    (hΦ : ContinuousOn Φ (K ×ˢ {u | ∀ i, (u i).1 ∈ ordered (d + 1)}))

include hz hK hΦ

/-- A function continuous on the allowed jets is integrable along each
smooth path family and along the clipped family. -/
theorem integrableOn_affineSamples :
    (∀ n, IntegrableOn (fun x => Φ (x, affineSamples (smoothTheta n) b L x)) K μ) ∧
      IntegrableOn (fun x => Φ (x, affineSamples theta b L x)) K μ := by
  obtain ⟨D, hD, hs, hin⟩ := smoothTheta_compact_samples b L hz
  exact integrableOn_of_stable_samples hK hD
    (fun n => (continuous_affineSamples n b L).continuousOn) hin
    (hΦ.mono (Set.prod_mono Subset.rfl hs))
    (ae_restrict_of_ae (smoothTheta_samples μ b L))

/-- The integral of any continuous function of the parameter and finitely
many first jets converges, with the jets computed after substitution. -/
theorem tendsto_integral_affineSamples [CompleteSpace A] :
    Tendsto (fun n => ∫ x in K, Φ (x, affineSamples (smoothTheta n) b L x) ∂μ)
      atTop (𝓝 (∫ x in K, Φ (x, affineSamples theta b L x) ∂μ)) := by
  obtain ⟨D, hD, hs, hin⟩ := smoothTheta_compact_samples b L hz
  exact tendsto_integral_of_stable_samples hK hD
    (fun n => (continuous_affineSamples n b L).continuousOn) hin
    (hΦ.mono (Set.prod_mono Subset.rfl hs))
    (ae_restrict_of_ae (smoothTheta_samples μ b L))

end GlobalResolutions.Kernel
