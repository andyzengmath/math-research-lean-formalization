import Hopf.CheegerTransition

/-!
# Evaluating either metric in any stereographic chart
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

open Normal (Space)

variable {p : E} {t r : ℝ}

theorem recenter_section {A : E → Form} (hA : MetricOnProduct A)
    (B : TangentBasis p) (hp : unitSphereProduct p) (x : Frame ℝ) (C : TangentBasis x.p)
    {z u v : Space} (h : localPoint B z = x.p)
    (hu : fderiv ℝ (localPoint B) z u = x.u) (hv : fderiv ℝ (localPoint B) z v = x.v) :
    localSection (chartForm A C) 0 (C.recover x.u) (C.recover x.v) =
      localSection (chartForm A B) z u v := by
  let T := localCoordinates C ∘ localPoint B
  have ht : T z = 0 := by
    rw [show T z = localCoordinates C (localPoint B z) from rfl, h,
      localCoordinates_center C x.hp]
  have hz : chartPatch x.p (localPoint B z) := by rw [h]; exact Deformation.center_patch x.hp
  have e : (fderiv ℝ (localPoint C) (T z)).comp (fderiv ℝ T z) = fderiv ℝ (localPoint B) z :=
    transition_fderiv B C hp x.hp hz
  rw [ht, localPoint_fderiv_zero] at e
  have d (w : Space) :
      fderiv ℝ T z w = C.recover (fderiv ℝ (localPoint B) z w) := by
    rw [← e, ContinuousLinearMap.comp_apply, C.left]
  have eq : localSection (chartForm A C) (T z) (fderiv ℝ T z u) (fderiv ℝ T z v) = _ :=
    section_transition B C hA hp x.hp hz u v
  rwa [ht, d, d v, hu, hv] at eq

/-- In any chart and at any coordinate, use the ordinary curvature commutator
of the pulled-back four-dimensional metric. -/
theorem family_local (ha : Admissible t r) (B : TangentBasis p) (hp : unitSphereProduct p)
    (x : Frame ℝ) {z u v : Space} (h : localPoint B z = x.p)
    (hu : fderiv ℝ (localPoint B) z u = x.u) (hv : fderiv ℝ (localPoint B) z v = x.v) :
    familySection t r (plane x) = localSection (chartForm (gForm t r) B) z u v := by
  obtain ⟨C⟩ := tangent_basis x.hp
  exact (family_in_center ha x C).trans (recenter_section (rotation_metric ha) B hp x C h hu hv)

theorem cheeger_local (ht : 0 ≤ t) (B : TangentBasis p) (hp : unitSphereProduct p)
    (x : Frame ℝ) {z u v : Space} (h : localPoint B z = x.p)
    (hu : fderiv ℝ (localPoint B) z u = x.u) (hv : fderiv ℝ (localPoint B) z v = x.v) :
    curvature t (plane x) = 2 * localSection (chartForm (metric t) B) z u v := by
  obtain ⟨C⟩ := tangent_basis x.hp
  rw [curvature_in_chart ht x C, recenter_section (cheeger_metric ht) B hp x C h hu hv]

/-- The chart realizes every tangent pair at each point of its domain. -/
theorem chart_generators (B : TangentBasis p) (hp : unitSphereProduct p) (x : Frame ℝ)
    (h : chartPatch p x.p) :
    ∃ z u v : Space, localPoint B z = x.p ∧
      fderiv ℝ (localPoint B) z u = x.u ∧ fderiv ℝ (localPoint B) z v = x.v := by
  let z := localCoordinates B x.p
  have he : localPoint B z = x.p := localPoint_localCoordinates B hp x.hp h
  have hr := localPoint_fderiv_range B hp z
  rw [he] at hr
  have a : x.u ∈ Set.range (fderiv ℝ (localPoint B) z) := hr.symm ▸ x.hu
  have b : x.v ∈ Set.range (fderiv ℝ (localPoint B) z) := hr.symm ▸ x.hv
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  exact ⟨z,u,v,he,hu,hv⟩

end Hopf.Ambient.Cheeger.Parametric
