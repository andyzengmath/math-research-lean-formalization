import Hopf.ArticleSphere
import Hopf.ArticleBasis

/-!
# The standard product of Mathlib's unit two-spheres
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

open Normal (Space)
open scoped Manifold

abbrev ProductSphere := ↥Sphere2 × ↥Sphere2

/-- The product manifold carries the two standard stereographic atlases. -/
theorem smooth_product : IsManifold ((𝓡 2).prod (𝓡 2)) ∞ ProductSphere := by
  infer_instance

def readProduct (p : ProductSphere) : E := (readPoint p.1, readPoint p.2)

theorem readProduct_unit (p : ProductSphere) : unitSphereProduct (readProduct p) :=
  ⟨readPoint_unit p.1,readPoint_unit p.2⟩

private theorem readPoint_onto {x : Vec} (hx : dot x x = 1) : ∃ p, readPoint p = x := by
  have hs : ‖triple.symm x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,← triple_pair,triple.apply_symm_apply,hx]
  have hn : ‖triple.symm x‖ = 1 := by nlinarith [norm_nonneg (triple.symm x)]
  exact ⟨⟨triple.symm x,mem_sphere_zero_iff_norm.mpr hn⟩,triple.apply_symm_apply x⟩

theorem readProduct_bijective :
    Function.Bijective (fun p : ProductSphere ↦
      (⟨readProduct p,readProduct_unit p⟩ : {x : E // unitSphereProduct x})) := by
  constructor
  · intro p q he
    have e : readProduct p = readProduct q := congrArg Subtype.val he
    exact Prod.ext (Subtype.ext (triple.injective (congrArg Prod.fst e)))
      (Subtype.ext (triple.injective (congrArg Prod.snd e)))
  · rintro ⟨⟨x,y⟩,hx,hy⟩
    obtain ⟨p,hp⟩ := readPoint_onto hx
    obtain ⟨q,hq⟩ := readPoint_onto hy
    exact ⟨(p,q),Subtype.ext (Prod.ext hp hq)⟩

/-- All choices of linear coordinates for the four-dimensional model are allowed. -/
abbrev Coordinates := Space ≃L[ℝ] (R2 × R2)

theorem coordinates_exist : Nonempty Coordinates := by
  let e : Space ≃ₗ[ℝ] (R2 × R2) := LinearEquiv.ofFinrankEq _ _ (by
    simp [Space,Surface.Param,R2,Module.finrank_prod])
  exact ⟨e.toContinuousLinearEquiv⟩

private theorem whole_target (p : Sphere2) : (chartAt R2 p).target = univ := by
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact stereographic'_target (n := 2) (-p)

theorem product_target (p : ProductSphere) :
    (chartAt (ModelProd R2 R2) p).target = univ := by
  rw [prodChartedSpace_chartAt,OpenPartialHomeomorph.prod_target,whole_target,whole_target]
  exact univ_prod_univ

def standardChart (p : ProductSphere) (D : Coordinates) (z : Space) : ProductSphere :=
  (chartAt (ModelProd R2 R2) p).symm (D z)

/-- The actual inverse product chart in ambient coordinates is one of the
four-dimensional charts used to calculate the curvature of the rotation metric. -/
theorem product_chart (p : ProductSphere) (D : Coordinates) :
    ∃ B : TangentBasis (readProduct p), readProduct ∘ standardChart p D = localPoint B := by
  let L := ((sphereFrame p.1).prodMap (sphereFrame p.2)).comp D.toContinuousLinearMap
  have hi : Function.Injective L := by
    intro x y he
    exact D.injective (Prod.ext (sphereFrame_injective p.1 (congrArg Prod.fst he))
      (sphereFrame_injective p.2 (congrArg Prod.snd he)))
  have ht (x : Space) : tangentAt (readProduct p) (L x) :=
    ⟨sphereFrame_tangent p.1 (D x).1,sphereFrame_tangent p.2 (D x).2⟩
  obtain ⟨B,hB⟩ := basis_of_frame (readProduct_unit p) L hi ht
  refine ⟨B,?_⟩
  funext z
  rw [localPoint,hB]
  exact Prod.ext (sphere_chart p.1 (D z).1) (sphere_chart p.2 (D z).2)

end Hopf.Ambient.Article
