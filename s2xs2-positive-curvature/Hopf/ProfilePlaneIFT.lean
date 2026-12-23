import Hopf.CheegerStraight
import Hopf.CheegerAtlas

/-!
# An inverse function theorem for normalized plane coordinates
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Cheeger.Parametric Deformation

private theorem local_of_composite_chart {X P K : Type*}
    [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace K]
    {f : X → P} {H : P → K} {U : Set P} {a : X}
    (ho : IsOpen U) (hc : ∀ p ∈ U, ContinuousAt H p) (hi : Set.InjOn H U)
    (hu : ∀ᶠ b in 𝓝 a, f b ∈ U) (v : OpenPartialHomeomorph X K)
    (hv : (v : X → K) = H ∘ f) (ha : a ∈ v.source) :
    (∀ᶠ p : X × X in 𝓝 (a,a), f p.1 = f p.2 → p.1 = p.2) ∧
      ∀ᶠ b in 𝓝 a, 𝓝 (f b) ≤ Filter.map f (𝓝 b) := by
  have hn := v.open_source.eventually_mem ha
  constructor
  · filter_upwards [continuous_fst.continuousAt.eventually hn,
      continuous_snd.continuousAt.eventually hn] with p hp hq
    intro heq
    apply v.injOn hp hq
    rw [hv]
    exact congrArg H heq
  · filter_upwards [hn, hu.eventually_nhds] with b hb hbu
    have hu' := hbu.self_of_nhds
    intro S hS
    have ht : f ⁻¹' S ∩ f ⁻¹' U ∈ 𝓝 b := inter_mem hS hbu
    have hvb : v '' (f ⁻¹' S ∩ f ⁻¹' U) ∈ 𝓝 (H (f b)) := by
      change v '' _ ∈ 𝓝 ((H ∘ f) b)
      rw [← congrFun hv b]
      exact v.image_mem_nhds hb ht
    filter_upwards [ho.eventually_mem hu', (hc _ hu').eventually hvb] with p hp h
    obtain ⟨c, ⟨hcS, hcU⟩, heq⟩ := h
    have eq : f c = p := hi hcU hp ((congrFun hv c).symm.trans heq)
    exact eq ▸ hcS

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem plane_local {x : Frame ℝ} {L : Probe} (hL : calibrates L x)
    (hd : Module.finrank ℝ X = 8) (f : X → Plane) (a : X)
    (ha : f a = plane x) (hf : ContinuousAt f a)
    (hs : ContDiffAt ℝ ∞ (coordinates L ∘ f) a)
    (hi : Function.Injective (fderiv ℝ (coordinates L ∘ f) a)) :
    (∀ᶠ p : X × X in 𝓝 (a,a), f p.1 = f p.2 → p.1 = p.2) ∧
      ∀ᶠ b in 𝓝 a, 𝓝 (f b) ≤ Filter.map f (𝓝 b) := by
  obtain ⟨hk,e,⟨he,h0,heDiff,hiDiff,_⟩,slice_eq⟩ := plane_coordinates hL
  let K := sliceKernel L (frameSpace x)
  let H (P : Plane) : K := (e (coordinates L P)).2
  let U := domain L ∩ coordinates L ⁻¹' e.source
  have hopen : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun p hp ↦ ?_
    exact inter_mem ((domain_open L).mem_nhds hp.1)
      ((coordinates_continuous hp.1).preimage_mem_nhds (e.open_source.mem_nhds hp.2))
  have hUa : f a ∈ U := by
    rw [ha]
    refine ⟨center_domain hL, ?_⟩
    change coordinates L (plane x) ∈ e.source
    rwa [coordinates_center hL]
  have hU := hf.eventually (hopen.eventually_mem hUa)
  have hc : ∀ p ∈ U, ContinuousAt H p := fun p hp ↦
    ((e.continuousAt hp.2).comp (coordinates_continuous hp.1)).snd
  have hH : Set.InjOn H U := by
    intro P hP Q hQ heq
    apply coordinates_inj L hP.1 hQ.1
    apply e.injOn hP.2 hQ.2
    exact Prod.ext (((slice_eq _).mp (coordinates_mem hP.1)).trans
      ((slice_eq _).mp (coordinates_mem hQ.1)).symm) heq
  let g := H ∘ f
  let j (k : K) := e.symm (0,k)
  have eqA : (coordinates L ∘ f) a = columns x := by
    simp only [Function.comp_apply, ha, coordinates_center hL]
  have eg : ContDiffAt ℝ ∞ g a :=
    ((eqA ▸ heDiff.self_of_nhds).comp a hs).snd
  have g0 : g a = 0 := by
    change (e ((coordinates L ∘ f) a)).2 = 0
    rw [eqA,h0,Prod.snd_zero]
  have dj : DifferentiableAt ℝ j (g a) := by
    have d : DifferentiableAt ℝ e.symm (0, g a) := by
      rw [g0]
      exact hiDiff.self_of_nhds.differentiableAt (by simp)
    exact d.comp (g a) ((differentiableAt_const 0).prodMk differentiableAt_id)
  have recov : j ∘ g =ᶠ[𝓝 a] coordinates L ∘ f := by
    filter_upwards [hU] with b hb
    change e.symm (0, (e (coordinates L (f b))).2) = coordinates L (f b)
    rw [← (slice_eq _).mp (coordinates_mem hb.1), e.left_inv hb.2]
  have dg := eg.differentiableAt (by simp)
  have ig : Function.Injective (fderiv ℝ g a) := by
    intro u v huv
    apply hi
    rw [← recov.fderiv_eq, fderiv_comp a dj dg]
    exact congrArg (fderiv ℝ j (g a)) huv
  let V := ((fderiv ℝ g a).toLinearMap.linearEquivOfInjective ig
    (hd.trans hk.symm)).toContinuousLinearEquiv
  have d : HasFDerivAt g V.toContinuousLinearMap a := dg.hasFDerivAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  exact local_of_composite_chart hopen hc hH hU (eg.toOpenPartialHomeomorph g d hn)
    rfl (eg.mem_toOpenPartialHomeomorph_source d hn)

end Hopf.Ambient.Reduction
