import Hopf.ProfileAbsorb
import Hopf.ProfileDescent
import Hopf.ProfileExterior

/-!
# The reduced value as curvature of actual tangent planes
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Tube
open Cheeger.Parametric hiding curvature curvature_continuous

variable {b r d t : ℝ} {hb : Window directions b} {s : Motion}

theorem equatorial_curvature (ht : Admissible t 0) {P : Plane} (hp : Equatorial P) :
    curvature P t = 0 := by
  obtain ⟨x,rfl⟩ := plane_surjective P
  rw [curvature, family_section, equatorial_zero ht ((equatorial_iff _).mp hp), mul_zero]

section

attribute [local irreducible] curvature domainTube

theorem outside_tube (hb : Window directions b) (hr : 0 < r)
    (ho : IsOpen (domainTube hb r)) :
    ∃ a : ℝ, 0 < a ∧ ∀ P ∉ domainTube hb r, ∀ t : ℝ, |t| < a → a ≤ curvature P t := by
  have hc := plane_compact.of_isClosed_subset ho.isClosed_compl (Set.subset_univ _)
  exact outside (K := (domainTube hb r)ᶜ) (f := fun p : Plane × ℝ ↦ curvature p.1 p.2)
    hc (fun P _ ↦ curvature_continuous P)
    fun P hp ↦ curvature_positive P (fun hf ↦ hp (flat_inside hb hr hf))

end

def movingPlane (hb : Window directions b) (s : Motion) (z : Axes) (t : ℝ) : Plane :=
  project hb (z,s z t)

theorem at_minimum (hm : Minimizer (data directions_normal hb) r d s) (ht : |t| < d)
    (z : Axes) :
    reduced (family directions) s z t = curvature (movingPlane hb s z t) t :=
  project_curvature hb (hm.tube z ht (hm.root z t ht).1).2 t

theorem actual_growth (hm : Minimizer (data directions_normal hb) r d s) (ht : |t| < d)
    (z : Axes) {v : Four} (hv : ‖v‖ < r) :
    curvature (movingPlane hb s z t) t + r * ‖v - s z t‖^2 ≤
      curvature (project hb (z,v)) t := by
  rw [← at_minimum hm ht z]
  have hg := hm.growth z ht hv
  rw [project_curvature hb (hm.tube z ht hv).2] at hg
  exact hg

theorem actual_lower (hm : Minimizer (data directions_normal hb) r d s) (ht : |t| < d)
    (z : Axes) (hz : 4/63 * (t^4 * tiltSq z.val) ≤ reduced (family directions) s z t)
    {v : Four} (hv : ‖v‖ < r) :
    min r (4/63) * (‖v - s z t‖^2 + t^4 * tiltSq z.val) ≤
      curvature (project hb (z,v)) t := by
  have hg := fiber_lower hm ht z hz hv
  rw [project_curvature hb (hm.tube z ht hv).2] at hg
  exact hg

theorem actual_zero (hm : Minimizer (data directions_normal hb) r d s) (ht : |t| < d)
    (hne : t ≠ 0) (z : Axes)
    (hz : 4/63 * (t^4 * tiltSq z.val) ≤ reduced (family directions) s z t)
    {v : Four} (hv : ‖v‖ < r) :
    (curvature (project hb (z,v)) t = 0 ↔ v = 0 ∧ tiltSq z.val = 0) ∧
    (curvature (project hb (z,v)) t = 0 ↔ Equatorial (project hb (z,v))) := by
  have lb := actual_lower hm ht z hz hv
  have hr := hm.time.trans_le hm.size
  have htilt := tilt_nonneg z.val
  have nn : 0 ≤ min r (4/63) * (‖v - s z t‖^2 + t^4 * tiltSq z.val) := by positivity
  have h₁ (he : curvature (project hb (z,v)) t = 0) : v = 0 ∧ tiltSq z.val = 0 :=
    (lower_zero hm ht hne z v).mp (le_antisymm (lb.trans_eq he) nn)
  have h₂ (he : v = 0 ∧ tiltSq z.val = 0) : Equatorial (project hb (z,v)) := by
    rw [he.1, project_zero, anchorPlane, equatorial_iff, center_columns]
    exact anchor_height z.property he.2
  have h₃ := equatorial_curvature (time_valid hm z ht) (P := project hb (z,v))
  exact ⟨⟨h₁, h₃ ∘ h₂⟩,⟨h₂ ∘ h₁,h₃⟩⟩

end Hopf.Ambient.Reduction
