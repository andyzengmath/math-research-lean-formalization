import Hopf.CheegerFamily

/-!
# The curvature profile at zero time

The rotation family restricted to zero shear is jointly continuous at every
plane at zero time. Its value there is positive on every nonflat plane.
-/

noncomputable section

namespace Hopf.Ambient.Reduction

open Filter Cheeger
open Cheeger.Parametric hiding curvature curvature_continuous

attribute [local irreducible] familySection coordinates representative sectionValue sec

def curvature (P : Plane) (t : ℝ) : ℝ := 2 * familySection t 0 P

theorem curvature_continuous (P : Plane) :
    ContinuousAt (fun q : Plane × ℝ ↦ curvature q.1 q.2) (P, 0) := by
  obtain ⟨L, hL⟩ := domain_cover P
  have hf : ContinuousAt Prod.fst (P, (0 : ℝ)) := continuousAt_fst
  have hq := (coordinates_continuous hL).comp hf
  let chart (q : Plane × ℝ) := (q.2, (0 : ℝ), coordinates L q.1)
  have hc : ContinuousAt chart (P, 0) :=
    continuousAt_snd.prodMk (continuousAt_const.prodMk hq)
  have hs := family_smooth admissible_zero (coordinates_mem hL)
  unfold curvature
  apply continuousAt_const.mul
  apply (hs.continuousAt.comp (f := chart) (x := (P, 0)) hc).congr
  filter_upwards [hf.eventually ((domain_open L).eventually_mem hL)] with q hdom
  exact (family_coordinates q.2 0 hdom).symm

theorem curvature_positive (P : Plane) (h : ¬ Flat P) : 0 < curvature P 0 := by
  rw [curvature, familySection]
  apply mul_pos (by norm_num)
  apply lt_of_le_of_ne (background_nonneg (representative P))
  intro he
  apply h
  rw [← plane_rep P, flat_iff]
  exact (background_zero_iff_torus _).mp he.symm

end Hopf.Ambient.Reduction
