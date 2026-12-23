import Hopf.CheegerPlanes
import Hopf.CheegerSlice

/-!
# Equatorial planes in a normalized frame slice

The six height coordinates cut out equatorial frames. Their differentials,
together with the sphere equations and four probe rows, leave two free directions.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Cheeger.Parametric

open Deformation

/-- The base point and the entire plane lie in the two fixed equatorial hyperplanes. -/
def Equatorial (P : Plane) : Prop :=
  aligned eC P.p ∧ ∀ u ∈ P.W, aligned eC u

theorem equatorial_iff (z : Frame ℝ) :
    Equatorial (plane z) ↔ heightSq (columns z) = 0 := by
  rw [heightSq_zero]
  change (aligned eC z.p ∧ ∀ w ∈ (plane z).W, aligned eC w) ↔
    aligned eC z.p ∧ aligned eC z.u ∧ aligned eC z.v
  apply and_congr_right'
  constructor
  · intro h
    exact ⟨h _ (generators_mem z).1, h _ (generators_mem z).2⟩
  · rintro ⟨hu, hv⟩ w hw
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
    change aligned eC (add6 (scale6 a z.u) (scale6 b z.v))
    simp [aligned, add6, scale6, dot_add_right, dot_scale_right, hu.1, hu.2, hv.1, hv.2]

def equatorEquations (L : Probe) (q : Columns) : (E × Four) × E :=
  ((sphereEquations q, rows L q - (1, 0, 0, 1)), heights q)

theorem equatorEquations_smooth (L : Probe) : ContDiff ℝ ∞ (equatorEquations L) :=
  contDiff_iff_contDiffAt.mpr fun q ↦
    ((sphereEquations_smooth q).prodMk ((rows L).contDiff.contDiffAt.sub contDiffAt_const)).prodMk
      heights.toContinuousLinearMap.contDiff.contDiffAt

theorem equatorEquations_fderiv (L : Probe) (q : Columns) :
    fderiv ℝ (equatorEquations L) q =
      ((fderiv ℝ sphereEquations q).prod (rows L)).prod heights.toContinuousLinearMap := by
  exact (((sphereEquations_smooth q).differentiableAt (by simp)).hasFDerivAt.prodMk
    ((rows L).hasFDerivAt.sub_const (1, 0, 0, 1))).prodMk
      heights.toContinuousLinearMap.hasFDerivAt |>.fderiv

theorem equator_submersion {L : Probe} {z : Frame ℝ} (h : calibrates L z)
    (hz : heightSq (columns z) = 0) :
    Function.Surjective (fderiv ℝ (equatorEquations L) (columns z)) := by
  let S := fderiv ℝ sphereEquations (columns z)
  have vanishes (v : Columns) (hv : v ∈ frameSpace z) : S v = 0 :=
    LinearMap.mem_ker.mp ((frame_kernel z).symm ▸ hv)
  have hs : Function.Surjective (S.prod heights.toContinuousLinearMap) := by
    rintro ⟨x, y⟩
    obtain ⟨w, hw⟩ := sphereEquations_surjective z x
    let a := y - heights w
    refine ⟨w + liftHeights a, Prod.ext ?_ ?_⟩
    · change S (w + liftHeights a) = x
      rw [map_add, vanishes _ (lift_in_frame hz a), add_zero]
      exact hw
    · change heights (w + liftHeights a) = y
      simp [a, heights_lift]
  have full := slice_surjective h hs (fun b ↦ Prod.ext (vanishes _ (basisRate_mem z b))
    (heights_basisRate hz b))
  rw [equatorEquations_fderiv]
  rintro ⟨⟨x, a⟩, y⟩
  obtain ⟨w, hw⟩ := full ((x, y), a)
  exact ⟨w, congrArg (fun t : (E × E) × Four ↦ ((t.1.1, t.2), t.1.2)) hw⟩

theorem equator_kernel {L : Probe} {z : Frame ℝ} (_h : calibrates L z)
    (_hz : heightSq (columns z) = 0) :
    LinearMap.ker (fderiv ℝ (equatorEquations L) (columns z)).toLinearMap =
      equatorSpace z ⊓ LinearMap.ker (rows L).toLinearMap := by
  rw [equatorEquations_fderiv, equatorSpace, ← frame_kernel z]
  apply Submodule.ext
  intro w
  let S := fderiv ℝ sphereEquations (columns z)
  change ((S w, rows L w), heights w) = ((0, 0), 0) ↔
    (S w = 0 ∧ heights w = 0) ∧ rows L w = 0
  rw [Prod.mk.injEq, Prod.mk.injEq]
  tauto

theorem equator_slice_dimension {L : Probe} {z : Frame ℝ} (h : calibrates L z)
    (hz : heightSq (columns z) = 0) :
    Module.finrank ℝ ↥(equatorSpace z ⊓ LinearMap.ker (rows L).toLinearMap) = 2 := by
  have rank := (fderiv ℝ (equatorEquations L) (columns z)).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (equator_submersion h hz), finrank_top,
    equator_kernel h hz] at rank
  norm_num [Columns, Four, E, V6, V3, Module.finrank_prod] at rank
  omega

end Hopf.Ambient.Cheeger.Parametric
