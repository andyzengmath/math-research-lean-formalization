module

public import GlobalResolutions.SplitSimplexSheaf
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic

@[expose] public section

/-!
# The simplicial sheaf of split dg maps

A morphism in the simplex category acts through its monotone map
of vertices. The relative pullback includes all codegeneracies.
-/

open CategoryTheory Opposite Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.TestOpen
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions.Kernel.CE.SplitSimplex

universe u v

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    (I : ModelWithCorners ℝ F H) (N : Type u) [TopologicalSpace N] [ChartedSpace H N]
    (E : ℕ → Type v) [∀ i, AddCommGroup (E i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (E i)]
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ E))

/-- The map of sheaves associated to a weak map of simplices. -/
def pullbackHom {p q : ℕ} (τ : SimplexMap p q) :
    sheaf I N E Q p ⟶ sheaf I N E Q q :=
  ObjectProperty.homMk
    { app := fun _ => ↾fun a => a.pullback τ
      naturality := by
        intro U V f
        apply ConcreteCategory.hom_ext
        intro a
        exact (a.change_pullback f.unop.smooth τ).symm }

theorem pullbackHom_top (p : ℕ) :
    pullbackHom I N E Q (Face.top p) = 𝟙 (sheaf I N E Q p) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro a
  exact a.pullback_top

theorem pullbackHom_comp {p q r : ℕ} (τ : SimplexMap p q) (κ : SimplexMap q r) :
    pullbackHom I N E Q (τ.comp κ) = pullbackHom I N E Q τ ≫ pullbackHom I N E Q κ := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro a
  exact a.pullback_comp τ κ

/-- The split presentation of the simplicial sheaf in Lemma 4.1. -/
def simplicialSheaf : SimplicialObject (Sheaf testTopology (Type (max u v))) where
  obj n := sheaf I N E Q (unop n).len
  map f := pullbackHom I N E Q (SSet.stdSimplex.objEquiv.symm f.unop)
  map_id n := pullbackHom_top I N E Q (unop n).len
  map_comp f g := pullbackHom_comp I N E Q (SSet.stdSimplex.objEquiv.symm f.unop)
    (SSet.stdSimplex.objEquiv.symm g.unop)

theorem sections (p : ℕ) (U : TestOpen) :
    ((simplicialSheaf I N E Q).obj (op ⦋p⦌)).obj.obj (op U) =
      SplitSimplex I N E Q U.domain p := rfl

theorem parameter_apply (p : ℕ) {V U : TestOpen} (f : V ⟶ U)
    (a : SplitSimplex I N E Q U.domain p) :
    ((simplicialSheaf I N E Q).obj (op ⦋p⦌)).obj.map f.op a = a.change f.smooth := rfl

theorem simplex_apply {p q : ℕ} (α : ⦋q⦌ ⟶ ⦋p⦌) (U : TestOpen)
    (a : SplitSimplex I N E Q U.domain p) :
    (((simplicialSheaf I N E Q).map α.op).hom.app (op U)) a =
      a.pullback (SSet.stdSimplex.objEquiv.symm α) := rfl

theorem empty_sections (p : ℕ) (U : TestOpen) (he : U.domain = ∅) :
    ∃! _ : ((simplicialSheaf I N E Q).obj (op ⦋p⦌)).obj.obj (op U), True :=
  existsUnique_of_isEmpty (isSheaf I N E Q p) U he

end GlobalResolutions.Kernel.CE.SplitSimplex
