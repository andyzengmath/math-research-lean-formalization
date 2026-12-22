module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

@[expose] public section

/-!
# Smooth coefficients with compact auxiliary variables

Fixing the auxiliary variables restricts each derivative to the parameter
directions. Joint continuity of these restrictions gives uniform bounds on
compact products, even when the coefficients are smooth only on a neighborhood.
-/

open Filter MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel

variable {I E V A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {U : Set E} {P : Set V} {W : Set (E × V)} {f : I → E × V → A}

/-- Fixing any auxiliary point gives a smooth coefficient on the parameter chart. -/
theorem factor_smooth (hf : ∀ i, ContDiffOn ℝ ∞ (f i) W) (hin : U ×ˢ P ⊆ W)
    (i : I) {z : V} (hz : z ∈ P) : ContDiffOn ℝ ∞ (fun y => f i (y, z)) U :=
  (hf i).comp (contDiffOn_id.prodMk (contDiffOn_const (c := z))) fun _ hy => hin ⟨hy, hz⟩

/-- At a fixed parameter, the auxiliary map only needs to land in the chart almost everywhere. -/
theorem factor_measurable (hf : ∀ i, ContDiffOn ℝ ∞ (f i) W) (hin : U ×ˢ P ⊆ W)
    (i : I) {x : E} (hx : x ∈ U) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z : Ω → V} (hz : AEStronglyMeasurable z μ) (hm : ∀ᵐ t ∂μ, z t ∈ P) :
    AEStronglyMeasurable (fun t => f i (x, z t)) μ := by
  classical
  by_cases hμ : μ = 0
  · simp [hμ]
  have := ae_neBot.2 hμ
  obtain ⟨t₀, ht₀⟩ := hm.exists
  let u (t : Ω) : P := if h : z t ∈ P then ⟨z t, h⟩ else ⟨z t₀, ht₀⟩
  have hu : (fun t => (u t : V)) =ᵐ[μ] z := hm.mono fun t ht => by simp [u, ht]
  have hu' : AEStronglyMeasurable u μ :=
    Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp (hz.congr hu.symm)
  have hc : Continuous (fun v : P => f i (x, v)) :=
    (hf i).continuousOn.comp_continuous (continuous_const.prodMk continuous_subtypeVal)
      fun v => hin ⟨hx, v.property⟩
  exact (hc.comp_aestronglyMeasurable hu').congr (hu.fun_comp fun v => f i (x, v))

/-- Each parameter derivative depends continuously on both variables. -/
theorem factor_derivative_continuous (hW : IsOpen W) {g : E × V → A}
    (hg : ContDiffOn ℝ ∞ g W) (j : ℕ) :
    ContinuousOn (fun p : E × V => iteratedFDeriv ℝ j (fun y => g (y, p.2)) p.1) W := by
  let L := ContinuousLinearMap.inl ℝ E V
  let r : ((E × V) [×j]→L[ℝ] A) →L[ℝ] (E [×j]→L[ℝ] A) :=
    ContinuousMultilinearMap.compContinuousLinearMapL fun _ => L
  have hc : ContinuousOn (iteratedFDeriv ℝ j g) W :=
    ContinuousOn.continuousOn_iteratedFDeriv hg hW (by simp)
  refine (r.continuous.comp_continuousOn hc).congr ?_
  rintro ⟨x, z⟩ hx
  let S := (fun p : E × V => p + (0, z)) ⁻¹' W
  have hS : IsOpen S := hW.preimage (continuous_id.add continuous_const)
  have hLS : IsOpen (L ⁻¹' S) := hS.preimage L.continuous
  have hLx : L x ∈ S := by simpa [S, L] using hx
  have hshift : ContDiffOn ℝ ∞ (fun p : E × V => g (p + (0, z))) S :=
    hg.comp (contDiffOn_id.add (contDiffOn_const (c := (0, z)))) (mapsTo_preimage _ _)
  have hd := L.iteratedFDerivWithin_comp_right hshift hS.uniqueDiffOn hLS.uniqueDiffOn
    hLx (i := j) (by simp)
  rw [iteratedFDerivWithin_of_isOpen j hLS hLx, iteratedFDerivWithin_of_isOpen j hS hLx,
    iteratedFDeriv_comp_add_right] at hd
  simpa [r, L, Function.comp_def] using hd

/-- One constant controls all coefficient derivatives up to order `m` on `K ×ˢ P`. -/
theorem factor_bounds [Finite I] (hW : IsOpen W) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) W)
    (hin : U ×ˢ P ⊆ W) (hP : IsCompact P) {K : Set E} (hKU : K ⊆ U) (hK : IsCompact K)
    (m : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ i x, x ∈ K → ∀ z ∈ P, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (fun y => f i (y, z)) x‖ ≤ R := by
  have hKW : K ×ˢ P ⊆ W := (prod_mono_left hKU).trans hin
  have hb (a : I × Fin (m + 1)) :
      ∃ R : ℝ, ∀ p ∈ K ×ˢ P, ‖iteratedFDeriv ℝ a.2 (fun y => f a.1 (y, p.2)) p.1‖ ≤ R :=
    (hK.prod hP).exists_bound_of_continuousOn
      ((factor_derivative_continuous hW (hf a.1) a.2).mono hKW)
  choose C hC using hb
  obtain ⟨R, hR⟩ := (finite_range C).bddAbove
  refine ⟨max 0 R, le_max_left _ _, ?_⟩
  intro i x hx z hz j hj
  let a : I × Fin (m + 1) := (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  exact (hC a (x, z) ⟨hx, hz⟩).trans ((hR (mem_range_self a)).trans (le_max_right _ _))

end GlobalResolutions.Kernel
