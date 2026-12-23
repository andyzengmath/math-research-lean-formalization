import Hopf.CheegerFirst
import Hopf.CheegerInverse

/-!
# Smooth plane charts straightening the two zero sets

The same inverse function theorem in ambient column space straightens the
plane locus and each zero locus simultaneously. All coordinates here are
ordinary finite-dimensional smooth coordinates with fixed linear model spaces.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

open Deformation

variable {L : Probe} {z : Frame ℝ}

/-- An ambient change of coordinates on neighborhoods, based at the given frame.
The inclusion of the remaining tangent coordinates has derivative the identity. -/
def SmoothCoordinates {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Submodule ℝ Columns} (e : OpenPartialHomeomorph Columns (Y × K)) (a : Columns) : Prop :=
  a ∈ e.source ∧ e a = 0 ∧
  (∀ᶠ q in 𝓝 a, ContDiffAt ℝ ∞ e q) ∧
  (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ e.symm y) ∧
  ∀ v : K, fderiv ℝ e a v.val = (0,v)

theorem plane_coordinates (h : calibrates L z) :
    let K := sliceKernel L (frameSpace z)
    Module.finrank ℝ K = 8 ∧
    ∃ e : OpenPartialHomeomorph Columns ((E × Four) × K), SmoothCoordinates e (columns z) ∧
      ∀ q, q ∈ slice L ↔ (e q).1 = 0 := by
  obtain ⟨G,hg,hs,hk⟩ := regular_slice h
  have eq := (hg _).2.mpr ((mem_slice L _).mpr h)
  obtain ⟨e,he,h0,h₁,h₂,h₃,h₄⟩ :=
    straighten (Eventually.of_forall fun q ↦ (hg q).1) eq hs hk
  refine ⟨?_, e, ⟨he,h0,h₂,h₃,h₄⟩, fun q ↦ (hg q).2.symm.trans (by rw [h₁])⟩
  have r := (fderiv ℝ G (columns z)).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, hk] at r
  norm_num [Columns, Four, E, V6, V3, Module.finrank_prod] at r
  omega

/-- In the ambient coordinates, set the six sphere and four row equations to zero
to obtain the plane chart. On this slice, four more coordinates cut out the flat planes. -/
theorem flat_coordinates {t : ℝ} (ht : 0 < t) (h : calibrates L z) (hz : OnTorus z) :
    let K := sliceKernel L (torusSpace z)
    Module.finrank ℝ K = 4 ∧
    ∃ e : OpenPartialHomeomorph Columns (((E × Four) × Four) × K),
      SmoothCoordinates e (columns z) ∧
      (∀ q, q ∈ slice L ↔ (e q).1.1.1 = 0 ∧ (e q).1.2 = 0) ∧
      ∀ᶠ q in 𝓝 (columns z), q ∈ flatSlice t L ↔ (e q).1 = 0 := by
  obtain ⟨G,hg,hf,hs,hk⟩ := joint_level ht hz h
  have eq := hg.self_of_nhds.2.mpr ⟨z,rfl,h,(curvature_zero_iff ht _).mpr hz⟩
  obtain ⟨e,he,h0,h₁,h₂,h₃,h₄⟩ := straighten (hg.mono fun _ hh ↦ hh.1) eq hs hk
  refine ⟨(slice_dimensions ht hz h).2, e, ⟨he,h0,h₂,h₃,h₄⟩, ?_, ?_⟩
  · intro q
    rw [h₁, hf]
  · filter_upwards [hg] with q hh
    rw [h₁, hh.2]

theorem equator_level (L : Probe) (q : Columns) :
    equatorEquations L q = 0 ↔ q ∈ slice L ∧ heightSq q = 0 := by
  change ((sphereEquations q, rows L q - (1,0,0,1)), heights q) = ((0,0),0) ↔ _
  rw [Prod.mk.injEq, Prod.mk.injEq, sub_eq_zero, heights_zero]
  rfl

theorem equator_coordinates (h : calibrates L z) (hz : heightSq (columns z) = 0) :
    let K := sliceKernel L (equatorSpace z)
    Module.finrank ℝ K = 2 ∧
    ∃ e : OpenPartialHomeomorph Columns (((E × Four) × E) × K),
      SmoothCoordinates e (columns z) ∧
      (∀ q, q ∈ slice L ↔ (e q).1.1 = 0) ∧
      ∀ q, q ∈ slice L ∧ heightSq q = 0 ↔ (e q).1 = 0 := by
  have g := Eventually.of_forall (f := 𝓝 (columns z))
    (fun q ↦ (equatorEquations_smooth L).contDiffAt (x := q))
  have e0 := (equator_level L _).mpr ⟨(mem_slice _ _).mpr h, hz⟩
  obtain ⟨e,he,h0,h₁,h₂,h₃,h₄⟩ :=
    straighten g e0 (equator_submersion h hz) (equator_kernel h hz)
  refine ⟨equator_slice_dimension h hz, e, ⟨he,h0,h₂,h₃,h₄⟩, ?_, ?_⟩
  · intro q
    rw [h₁]
    change _ ↔ (sphereEquations q, rows L q - (1,0,0,1)) = (0,0)
    rw [Prod.mk.injEq, sub_eq_zero]
    rfl
  · intro q
    rw [h₁, equator_level]

end Hopf.Ambient.Cheeger.Parametric
