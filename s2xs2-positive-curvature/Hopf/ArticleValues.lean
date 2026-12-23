import Hopf.ArticleStandard

/-!
# All curvature values in the standard product atlas
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

open Normal (Space)

/-- The ordinary sectional curvatures of all independent pairs, using only the
metric pulled back from the standard product of two unit two-spheres. -/
def sectionValues (G : ProductSphere → Form) : Set ℝ :=
  {a | ∃ (p : ProductSphere) (D : Coordinates) (z u v : Space),
    LinearIndependent ℝ ![u,v] ∧ localSection (standardPullback G p D) z u v = a}

private theorem pair_independent (x : Frame ℝ) {L : Space →L[ℝ] E} {u v : Space}
    (hu : L u = x.u) (hv : L v = x.v) : LinearIndependent ℝ ![u,v] := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c h i
  rw [Fin.sum_univ_two] at h
  change c 0 • u + c 1 • v = 0 at h
  have h' := congrArg L h
  rw [map_add,map_smul,map_smul,map_zero,hu,hv] at h'
  have hz := x.independent (c 0) (c 1) h'
  fin_cases i
  · exact hz.1
  · exact hz.2

attribute [local irreducible] familySection gForm localSection

/-- Equality of sets, so both inequalities and attainment transfer to the product atlas. -/
theorem sectionValues_eq {t r : ℝ} (ha : Admissible t r) :
    sectionValues (gForm t r ∘ readProduct) = Set.range (familySection t r) := by
  ext a
  constructor
  · rintro ⟨p,D,z,u,v,hi,rfl⟩
    obtain ⟨B,_,he⟩ := standardPullback_eq (gForm t r) p D
    obtain ⟨x,hx,hu,hv⟩ := chart_frame (readProduct_unit p) B z u v hi
    rw [he]
    exact ⟨plane x,family_local ha B (readProduct_unit p) x hx hu hv⟩
  · rintro ⟨P,rfl⟩
    obtain ⟨x,rfl⟩ := plane_surjective P
    obtain ⟨p,hp⟩ := readProduct_bijective.2 ⟨x.p,x.hp⟩
    have eq : readProduct p = x.p := congrArg Subtype.val hp
    obtain ⟨D⟩ := coordinates_exist
    obtain ⟨B,_,he⟩ := standardPullback_eq (gForm t r) p D
    obtain ⟨z,u,v,hx,hu,hv⟩ :=
      chart_generators B (readProduct_unit p) x (by rw [eq]; exact center_patch x.hp)
    refine ⟨p,D,z,u,v,pair_independent x hu hv,?_⟩
    rw [he]
    exact (family_local ha B (readProduct_unit p) x hx hu hv).symm

/-- An attained minimum of the standard chart values with the same constants. -/
theorem Sharp.standard {t r k : ℝ} (h : Sharp k t r) :
    StandardPositive (gForm t r ∘ readProduct) ∧
    IsLeast (sectionValues (gForm t r ∘ readProduct)) (minimum t r) ∧
    |minimum t r - (8/9)*r^2*t^3| ≤ k*r^2*t^4 := by
  rw [sectionValues_eq h.admissible]
  exact ⟨h.metric.standard,h.attained,h.estimate⟩

end Hopf.Ambient.Article
