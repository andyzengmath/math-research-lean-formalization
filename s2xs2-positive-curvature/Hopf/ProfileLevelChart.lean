import Hopf.CheegerStraight

/-!
# Smooth coordinates on a regular level set
-/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

variable {X Y B : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- At a regular point the zero level has a chart with an ambient smooth forward
coordinate and a smooth parametrization of the level over its open target. -/
theorem level_chart {S : Set X} {a : X} (ha : a ∈ S)
    {G : X → Y} (hz : ∀ x, x ∈ S ↔ G x = 0)
    (hg : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ G x)
    (hs : Function.Surjective (fderiv ℝ G a))
    (hd : Module.finrank ℝ X = Module.finrank ℝ Y + Module.finrank ℝ B) :
    ∃ e : OpenPartialHomeomorph (↥S) B, (⟨a, ha⟩ : ↥S) ∈ e.source ∧
      (∀ y ∈ e.target, ContDiffAt ℝ ∞ (fun x ↦ (e.symm x).val) y) ∧
      (∀ z ∈ e.source, ∃ f : X → B, (∀ᶠ x in 𝓝 z.val, ContDiffAt ℝ ∞ f x) ∧
        ∀ q : ↥S, e q = f q.val) := by
  classical
  let K := LinearMap.ker (fderiv ℝ G a).toLinearMap
  have rank := (fderiv ℝ G a).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at rank
  have dim : Module.finrank ℝ K = Module.finrank ℝ B := by
    change Module.finrank ℝ Y + Module.finrank ℝ K = Module.finrank ℝ X at rank
    omega
  obtain ⟨l⟩ : Nonempty (K ≃ₗ[ℝ] B) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq dim
  let L : K ≃L[ℝ] B := l.toContinuousLinearEquiv
  obtain ⟨e, he, h0, hfst, hf, hi, _⟩ :=
    Cheeger.Parametric.straighten hg ((hz a).mp ha) hs (K := K) rfl
  obtain ⟨U, hU, hoU, haU⟩ := mem_nhds_iff.mp hf
  obtain ⟨V, hV, hoV, h0V⟩ := mem_nhds_iff.mp hi
  let d := e.restrOpen U hoU
  let c := (d.symm.restrOpen V hoV).symm
  have hac : a ∈ c.source := by
    refine ⟨⟨he, haU⟩, ?_⟩
    change e a ∈ V
    simpa only [h0] using h0V
  have hforward (x : X) (hx : x ∈ c.source) : ContDiffAt ℝ ∞ c x := hU hx.1.2
  have hback (v : Y × K) (hv : v ∈ c.target) : ContDiffAt ℝ ∞ c.symm v := hV hv.2
  let F (x : X) := L (c x).2
  let i (y : B) : Y × K := (0, L.symm y)
  have di : ContDiff ℝ ∞ i := contDiff_const.prodMk L.symm.contDiff
  have dF (x : X) (hx : x ∈ c.source) : ContDiffAt ℝ ∞ F x :=
    L.contDiff.contDiffAt.comp x (hforward x hx).snd
  have liftF (q : S) : i (F q) = c q := by
    exact Prod.ext ((hfst q).trans ((hz q).mp q.property)).symm (L.symm_apply_apply _)
  let T := i ⁻¹' c.target
  have hoT : IsOpen T := c.open_target.preimage di.continuous
  have hFT (q : S) (hq : q.val ∈ c.source) : F q ∈ T := by
    change i (F q) ∈ c.target
    rw [liftF]
    exact c.map_source hq
  have level (y : B) (hy : y ∈ T) : c.symm (i y) ∈ S := by
    apply (hz _).mpr
    rw [← hfst]
    exact congrArg Prod.fst (c.right_inv hy)
  let back (y : B) : S :=
    if h : y ∈ T then ⟨c.symm (i y), level y h⟩ else ⟨a, ha⟩
  have back_val (y : B) (hy : y ∈ T) : (back y).val = c.symm (i y) := by
    simp [back, hy]
  have dback (y : B) (hy : y ∈ T) : ContDiffAt ℝ ∞ (fun b ↦ (back b).val) y := by
    apply ((hback _ hy).comp y di.contDiffAt).congr_of_eventuallyEq
    exact (hoT.eventually_mem hy).mono fun b hb ↦ back_val b hb
  let chart : OpenPartialHomeomorph S B :=
    { toFun := fun q ↦ F q.val
      invFun := back
      source := Subtype.val ⁻¹' c.source
      target := T
      map_source' := hFT
      map_target' := fun y hy ↦ by
        change (back y).val ∈ c.source
        rw [back_val y hy]
        exact c.map_target hy
      left_inv' := fun q hq ↦ by
        apply Subtype.ext
        rw [back_val _ (hFT q hq), liftF, c.left_inv hq]
      right_inv' := fun y hy ↦ by
        change L (c (back y).val).2 = y
        rw [back_val y hy, c.right_inv hy]
        exact L.apply_symm_apply _
      open_source := c.open_source.preimage continuous_subtypeVal
      open_target := hoT
      continuousOn_toFun := fun q hq ↦
        ((dF _ hq).continuousAt.comp continuousAt_subtypeVal).continuousWithinAt
      continuousOn_invFun := fun y hy ↦
        (show ContinuousAt back y from
          tendsto_subtype_rng.mpr (dback y hy).continuousAt).continuousWithinAt }
  refine ⟨chart, hac, dback, fun q hq ↦ ⟨F, ?_, fun _ ↦ rfl⟩⟩
  exact (c.open_source.eventually_mem (x := q.val) hq).mono dF

end Hopf.Ambient.Reduction
