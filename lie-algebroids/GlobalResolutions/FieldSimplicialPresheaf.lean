module

public import GlobalResolutions.FieldSimplicialSheaf
public import GlobalResolutions.SmoothSimplices
import GlobalResolutions.FieldSimplexGluing

/-!
# Full smooth integration as a simplicial presheaf

Let `Q` be a differential on the graded exterior algebra of the duals of finitely generated
projective modules `G i` over the smooth functions on a manifold `N`, as in Section 4 of the paper.
The simplices of full smooth integration form a simplicial sheaf on the category of the open subsets
of the spaces `ℝ^d` (`FieldSimplex.simplicialSheaf`, Lemma 4.1). Here we consider it as a presheaf
of simplicial sets over `N` in the sense of `SimplicialPresheaf`: a vertex over `U` is a smooth map
from `U` to `N`. So the theorems on representations up to homotopy of simplicial presheaves, for
example `SheafRep.isQuasiEquivalence_pullback`, can be applied to full smooth integration.

## Main definitions

* `FieldSimplex.simplicialPresheaf`: full smooth integration as a simplicial presheaf over `N`.
* `FieldSimplex.baseMap`: the base maps of the simplices, as a morphism to the simplicial presheaf
  of the smooth simplices of `N`.

## Main results

* `FieldSimplex.hasManifoldVertices`: its vertices are the smooth maps to `N`.
-/

@[expose] public section

open CategoryTheory Opposite Set
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions.Kernel.CE.FieldSimplex

open Bar Bar.TestOpen Kernel.Balanced Bar.MCFunctions

universe u v

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  (I : ModelWithCorners ℝ F H) (N : Type u) [TopologicalSpace N] [ChartedSpace H N]
  (G : ℕ → Type v) [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
  [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)] [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]
  (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)))

/-- Full smooth integration as a presheaf of simplicial sets over `N`, on the category of the open
subsets of the spaces `ℝ^d`. A vertex over `U` is given by a smooth map from `U` to `N`. -/
def simplicialPresheaf : SimplicialPresheaf.{max u v} I N where
  toFunctor := (simplicialSheaf I N G Q ⋙ sheafToPresheaf _ _).flip
  base {U} x t := (show FieldSimplex I N G Q U.domain 0 from x).base t center
  contMDiff_base {U} x := (show FieldSimplex I N G Q U.domain 0 from x).joint.contMDiff_center
  base_map {U U'} φ x t := by
    change (((simplicialSheaf I N G Q).obj (op ⦋0⦌)).obj.map φ.op
      (show FieldSimplex I N G Q U.domain 0 from x) :
        FieldSimplex I N G Q U'.domain 0).base t center = _
    rw [parameter_apply]
    change (show FieldSimplex I N G Q U.domain 0 from x).base ⟨φ.ambient t.val, _⟩ center = _
    congr 1
    exact Subtype.ext (ambient_apply φ t.property)

/-- A zero-dimensional simplex is determined by its base map. -/
private theorem ext_base {U : TestOpen} {a b : FieldSimplex I N G Q U.domain 0}
    (h : ∀ t, a.base t center = b.base t center) : a = b := by
  refine FieldSimplex.ext ?_ ?_
  · funext t s
    rw [Subsingleton.elim s center]
    exact h t
  · intro i l x t w
    have hw : w 0 = 0 := funext fun j => j.elim0
    have h₁ : (a.fields i).val x t w = 0 := ((a.fields i).val x t).map_coord_zero 0 hw
    have h₂ : (b.fields i).val x t w = 0 := ((b.fields i).val x t).map_coord_zero 0 hw
    unfold FiberForm.contract
    rw [h₁, h₂, map_zero, map_zero]

/-- The vertices of full smooth integration are the smooth maps to the base. -/
theorem hasManifoldVertices : (simplicialPresheaf I N G Q).HasManifoldVertices := by
  intro U y
  let vertex : FieldSimplex I N G Q U.domain 0 :=
    { base := fun t _ => y t
      joint := .of_vertex 0 y
      fields := familyFieldsEquiv (Joint.of_vertex 0 y) G fun _ => 0
      equations := equations_zero _ G _ Q rfl }
  exact ⟨vertex, rfl, fun x hx => ext_base I N G Q (a := x) (b := vertex) fun t => congrFun hx t⟩

/-- The base maps of full smooth integration, as a morphism to the simplicial presheaf of the smooth
simplices of `N`. Here `N` and the modules `G i` are in the same universe. -/
def baseMap (G : ℕ → Type u) [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)] [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G))) :
    simplicialPresheaf I N G Q ⟶ SimplicialPresheaf.smoothSimplices I N where
  toNatTrans :=
    { app := fun U =>
        { app := fun n => ↾fun a : FieldSimplex I N G Q (unop U).domain (unop n).len =>
            (⟨a.base, a.joint⟩ : SimplicialPresheaf.SmoothSimplex I N (unop U) (unop n).len)
          naturality := fun n m θ => by
            refine ConcreteCategory.hom_ext _ _ fun a => Subtype.ext ?_
            exact congrArg FieldSimplex.base (simplex_apply I N G Q θ.unop (unop U) a) }
      naturality := fun U V φ => by
        refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun a => Subtype.ext ?_
        exact congrArg FieldSimplex.base (parameter_apply I N G Q (unop n).len φ.unop a) }
  base_app _ := rfl

end GlobalResolutions.Kernel.CE.FieldSimplex
