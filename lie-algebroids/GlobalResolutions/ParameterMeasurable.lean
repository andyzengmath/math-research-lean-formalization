module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Measurability of external derivatives

For each direction, choose difference quotients at points of `U` independently of the
integration variable. A finite basis then recovers the Fréchet derivative as a sum of
rank-one operators.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace GlobalResolutions.Kernel

variable {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω]
  {μ : Measure Ω} {U : Set E} {f : E → Ω → F}

private theorem aestronglyMeasurable_fderiv {x : E} (hU : U ∈ 𝓝 x)
    (hd : ∀ᵐ t ∂μ, DifferentiableAt ℝ (fun y => f y t) x)
    (hm : ∀ y ∈ U, AEStronglyMeasurable (f y) μ) :
    AEStronglyMeasurable (fun t => fderiv ℝ (fun y => f y t) x) μ := by
  let D := fun t => fderiv ℝ (fun y => f y t) x
  have hdir (v : E) : AEStronglyMeasurable (fun t => D t v) μ := by
    have h : Tendsto (fun r : ℝ => x + r⁻¹ • v) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (tendsto_const_nhds (x := v)))
    obtain ⟨c, hc, hcU⟩ := exists_seq_forall_of_frequently (h.eventually hU).frequently
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n t => c n • (f (x + (c n)⁻¹ • v) t - f x t)) ?_ ?_
    · exact fun n => ((hm _ (hcU n)).sub (hm _ (mem_of_mem_nhds hU))).const_smul (c n)
    · exact hd.mono fun t ht => ht.hasFDerivAt.lim v (c := c) (tendsto_norm_atTop_atTop.comp hc)
  let b := Module.finBasis ℝ E
  refine (Finset.aestronglyMeasurable_fun_sum (f := fun i t =>
      (b.coord i).toContinuousLinearMap.smulRight (D t (b i))) Finset.univ ?_).congr ?_
  · exact fun i _ => (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F
      (b.coord i).toContinuousLinearMap).continuous.comp_aestronglyMeasurable (hdir (b i))
  · filter_upwards with t
    ext y
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ← map_smul, ← map_sum]
    exact congrArg (D t) (b.sum_repr y)

/-- Measurability of each parameter slice on an open set passes to all external derivatives. -/
theorem aestronglyMeasurable_iteratedFDeriv (hU : IsOpen U)
    (hs : ∀ᵐ t ∂μ, ContDiffOn ℝ ∞ (fun x => f x t) U)
    (hm : ∀ x ∈ U, AEStronglyMeasurable (f x) μ) (x : E) (hx : x ∈ U) (m : ℕ) :
    AEStronglyMeasurable (fun t => iteratedFDeriv ℝ m (fun y => f y t) x) μ := by
  induction m generalizing x with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp_aestronglyMeasurable (hm x hx)
  | succ m ih =>
    have hd := aestronglyMeasurable_fderiv
      (f := fun y t => iteratedFDeriv ℝ m (fun z => f z t) y)
      (hU.mem_nhds hx) (hs.mono fun t ht =>
        (ht.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv (by simp)) ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).symm.continuous
      |>.comp_aestronglyMeasurable hd

end GlobalResolutions.Kernel
