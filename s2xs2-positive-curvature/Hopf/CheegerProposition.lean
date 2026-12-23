import Hopf.CheegerStraight

/-!
# Proposition 2.1 on the unoriented plane bundle

The charts use a choice of two covectors. Their domains cover the compact quotient.
Each point of the common-axis locus has a chart in which the in-plane coordinates
range over an eight-dimensional regular slice and flatness cuts out four coordinates.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

open Deformation

variable {t : ℝ} {z : Frame ℝ} {L : Probe}

def planeForm (t : ℝ) (L : Probe) (z : Frame ℝ) :
    LinearMap.BilinForm ℝ (sliceKernel L (frameSpace z)) :=
  (hessian t z).toBilinForm.domRestrict₁₂ _ _

theorem planeForm_kernel (ht : 0 < t) (hz : OnTorus z) (w : sliceKernel L (frameSpace z)) :
    w ∈ LinearMap.ker (planeForm t L z) ↔ w.val ∈ sliceKernel L (torusSpace z) := by
  have hs : LinearMap.IsSymm (planeForm t L z) :=
    ⟨fun u v ↦ hessian_symmetric ht.le z u.val v.val⟩
  have hn (u : sliceKernel L (frameSpace z)) : 0 ≤ planeForm t L z u u :=
    hessian_nonneg ht hz ⟨u.val, u.property.1⟩
  rw [← (planeForm t L z).apply_apply_same_eq_zero_iff hn hs]
  exact (hessian_kernel ht hz ⟨_, w.property.1⟩).trans (and_iff_left w.property.2).symm

theorem planeForm_rank (ht : 0 < t) (h : calibrates L z) (hz : OnTorus z) :
    Module.finrank ℝ (LinearMap.ker (planeForm t L z)) = 4 ∧
      Module.finrank ℝ (LinearMap.range (planeForm t L z)) = 4 := by
  have he : LinearMap.ker (planeForm t L z) =
      (sliceKernel L (torusSpace z)).comap (sliceKernel L (frameSpace z)).subtype :=
    Submodule.ext fun w ↦ planeForm_kernel ht hz w
  have inc : sliceKernel L (torusSpace z) ≤ sliceKernel L (frameSpace z) :=
    inf_le_inf_right _ (torus_codimension_four hz).1
  obtain ⟨hv,hf⟩ := slice_dimensions ht hz h
  have hk : Module.finrank ℝ (LinearMap.ker (planeForm t L z)) = 4 := by
    rw [he, (Submodule.comapSubtypeEquivOfLe inc).finrank_eq, hf]
  have d := (planeForm t L z).finrank_range_add_finrank_ker
  rw [hv, hk] at d
  exact ⟨hk, by omega⟩

/-- At each flat point the plane and zero locus have common smooth local coordinates.
The second derivative of twice sectional curvature realizes the indicated symmetric
form, whose radical consists of velocities of curves in the zero locus. -/
def FlatPoint (t : ℝ) (P : Plane) : Prop :=
  ∃ (z : Frame ℝ) (L : Probe), plane z = P ∧ calibrates L z ∧
    Module.finrank ℝ (sliceKernel L (frameSpace z)) = 8 ∧
    Module.finrank ℝ (sliceKernel L (torusSpace z)) = 4 ∧
    (∃ e : OpenPartialHomeomorph Columns (((E × Four) × Four) × sliceKernel L (torusSpace z)),
      SmoothCoordinates e (columns z) ∧
      (∀ q, q ∈ slice L ↔ (e q).1.1.1 = 0 ∧ (e q).1.2 = 0) ∧
      ∀ᶠ q in 𝓝 (columns z), q ∈ flatSlice t L ↔ (e q).1 = 0) ∧
    Module.finrank ℝ (LinearMap.ker (planeForm t L z)) = 4 ∧
    Module.finrank ℝ (LinearMap.range (planeForm t L z)) = 4 ∧
    (∀ w : sliceKernel L (frameSpace z), w ∈ LinearMap.ker (planeForm t L z) ↔
      ∃ y : ℝ → Plane, PlaneCurve y ∧ y 0 = P ∧ planeRate L y = w.val ∧ ∀ s, Flat (y s)) ∧
    ∀ x : ℝ → Plane, PlaneCurve x → x 0 = P →
      let f := curvature t ∘ x
      let w := planeRate L x
      deriv f 0 = 0 ∧ deriv (deriv f) 0 = hessian t z w w ∧
        (0 < deriv (deriv f) 0 ↔ w ∉ sliceKernel L (torusSpace z))

theorem flat_point (ht : 0 < t) {P : Plane} (hp : Flat P) : FlatPoint t P := by
  obtain ⟨z,rfl⟩ := plane_surjective P
  have hz := (flat_iff z).mp hp
  obtain ⟨L,h⟩ := exists_probe z
  obtain ⟨hk,hr⟩ := planeForm_rank ht h hz
  obtain ⟨hf,he⟩ := flat_coordinates ht h hz
  refine ⟨z,L,rfl,h,(plane_coordinates h).1,hf,he,hk,hr,?_,?_⟩
  · exact fun w ↦ (planeForm_kernel ht hz w).trans (zero_velocities h hz w.val)
  · intro x hx e
    have h₂ := curvature_second ht h hz hx e
    exact ⟨h₂.1, h₂.2, curvature_transverse ht h hz hx e⟩

/-- All positive parameters, including planes above the diagonal and antidiagonal. -/
theorem proposition21 (ht : 0 < t) :
    (∀ P : Plane, 0 ≤ curvature t P ∧ (curvature t P = 0 ↔ Flat P)) ∧
      ∀ P : Plane, Flat P → FlatPoint t P :=
  ⟨fun P ↦ ⟨plane_nonneg ht P, plane_zero_iff ht P⟩, fun _ ↦ flat_point ht⟩

end Hopf.Ambient.Cheeger.Parametric
