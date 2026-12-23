import Hopf.ArticleRecentered
import Hopf.ArticleValues

/-!
# Theorem I from the estimates on the recentered disk
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

attribute [local irreducible] familySection gForm sec

/-- A second assembly of the strict sign and the uniform minimum, on the
standard product charts, via the comparison on and off the moving disk. -/
theorem theoremI_recentered :
    ∃ ε c k : ℝ, 0 < ε ∧ 0 < c ∧ 0 < k ∧ ∀ t r : ℝ,
      0 < t → t < ε → 0 < |r| → |r| ≤ c*t^4 →
      StandardPositive (gForm t r ∘ readProduct) ∧
      IsLeast (sectionValues (gForm t r ∘ readProduct)) (minimum t r) ∧
      (8/9 - k*t)*r^2*t^3 ≤ minimum t r ∧ minimum t r ≤ (8/9)*r^2*t^3 := by
  obtain ⟨ε,c,k,hε,hc,hk,all⟩ := recentered_global
  refine ⟨ε,c,k,hε,hc,hk,?_⟩
  intro t r ht he hr hs
  obtain ⟨ha,hg,hfactor,lower⟩ := all t r ht he hs
  have pos : ∀ P : Plane, 0 < familySection t r P := fun P ↦
    (mul_pos (mul_pos hfactor (sq_pos_of_ne_zero (abs_pos.mp hr))) (pow_pos ht 3)).trans_le
      (lower P)
  obtain ⟨x,hx⟩ := sec_minimum hg
  have hmin : IsLeast (Set.range (familySection t r)) (familySection t r (plane x)) := by
    refine ⟨⟨plane x,rfl⟩,?_⟩
    rintro _ ⟨P,rfl⟩
    exact minimum_planes hx P
  rw [sectionValues_eq hg,minimum,hmin.csInf_eq]
  refine ⟨(positive_of_planes hg pos).standard,hmin,lower _,?_⟩
  rw [family_section]
  exact (hx axisFrame).trans_eq (axis_section ha r)

end Hopf.Ambient.Article
