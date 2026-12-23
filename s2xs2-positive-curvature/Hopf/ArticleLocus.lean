import Hopf.ArticleFirst
import Hopf.ArticleValues

/-!
# The full zero locus and the Hessian of sectional curvature
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

open Normal (Space)

attribute [local irreducible] gForm familySection

/-- The zero planes are the actual spans of the two longitude generators. -/
theorem equatorial_span (P : Plane) :
    Equatorial P ↔ aligned eC P.p ∧ P.W = Submodule.span ℝ {Eu P.p,Ev P.p} := by
  obtain ⟨x,rfl⟩ := plane_surjective P
  constructor
  · intro h
    have hp : aligned eC x.p := h.1
    let y := equatorFrame x.p x.hp hp.1 hp.2
    obtain ⟨a,b,c,d,hu,hv,hd⟩ :=
      angular_basis (by norm_num [dot,eC] : dot (eC : Vec) eC = 1) hp
        (h.2 _ (generators_mem x).1) (h.2 _ (generators_mem x).2)
    have he : plane x = plane y :=
      plane_eq_iff.mpr ⟨rfl,a,b,c,d,hd,hu,hv⟩
    exact ⟨hp,congrArg Plane.W he⟩
  · rintro ⟨hp,hw⟩
    let y := equatorFrame x.p x.hp hp.1 hp.2
    change (plane x).W = (plane y).W at hw
    have e : plane x = plane y := by
      apply plane_eq_of_mem (x := x) (P := plane y) rfl
      · exact hw ▸ (generators_mem x).1
      · exact hw ▸ (generators_mem x).2
    rw [e,equatorial_iff]
    exact angular_height x.p x.hp hp.1 hp.2

/-- Pointwise nonnegativity in every standard product chart and the precise
tangent plane condition whenever equality holds. -/
theorem FirstStage.standard {t : ℝ} (h : FirstStage t) :
    (∀ a ∈ sectionValues (gForm t 0 ∘ readProduct), 0 ≤ a) ∧
    (∀ P : Plane, familySection t 0 P = 0 ↔
      aligned eC P.p ∧ P.W = Submodule.span ℝ {Eu P.p,Ev P.p}) ∧ SixDirections t := by
  obtain ⟨ha,_,_,hp,_,hh⟩ := h
  rw [sectionValues_eq ha]
  refine ⟨?_,fun P ↦ (hp P).2.trans (equatorial_span P),hh⟩
  rintro _ ⟨P,rfl⟩
  exact (hp P).1

end Hopf.Ambient.Article
