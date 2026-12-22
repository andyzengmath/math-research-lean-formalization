module

public import GlobalResolutions.ParameterAction
public import Mathlib.CategoryTheory.Enriched.Basic

@[expose] public section

/-!
# Enriched evaluation at a test object

The source mapping simplices are families `E × P(n) ⟶ F`. The target
mapping simplices are maps `X ⊗ Δ[n] ⟶ Y` of simplicial sets. The two
enrichments are specified explicitly, so they can be used for each choice
of the smooth-simplex functor `P` without adding global instances.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped Simplicial

noncomputable section

universe u v

namespace GlobalResolutions.Integration

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C]
variable (P : RealSimplex ⥤ C) {E F G : C} {m n : SimplexCategory}

theorem compose_parameter (α : m ⟶ n) (H : Family P E F n) (K : Family P F G n) :
    compose P ((integrate P E F).map α.op H) ((integrate P F G).map α.op K) =
      (integrate P E G).map α.op (compose P H K) := by
  rw [integrate_map, integrate_map, integrate_map]
  simp [compose, prod.comp_lift_assoc]

theorem compose_assoc {D : C} (H : Family P D E n) (K : Family P E F n) (L : Family P F G n) :
    compose P (compose P H K) L = compose P H (compose P K L) := by
  simp [compose, prod.comp_lift_assoc]

/-- Simplicial enrichment by families on the chosen parameter objects. -/
@[instance_reducible] def familyEnrichment : EnrichedCategory SSet.{v} C where
  Hom E F := integrate P E F
  id E := {
    app _ := ↾fun _ => prod.fst
    naturality := by
      intro n m α
      refine ConcreteCategory.hom_ext _ _ fun _ => ?_
      change prod.fst = prod.map (𝟙 E) ((parameter P).map α.unop) ≫ prod.fst
      rw [prod.map_fst, Category.comp_id] }
  comp _ _ _ := {
    app _ := ↾fun z => compose P z.1 z.2
    naturality := by
      intro n m α
      refine ConcreteCategory.hom_ext _ _ fun z => ?_
      exact compose_parameter P α.unop z.1 z.2 }
  id_comp E F := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun f => ?_
    change Family P E F n.unop at f
    change prod.lift prod.fst prod.snd ≫ f = f
    rw [prod.lift_fst_snd, Category.id_comp]
  comp_id _ _ := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun f => ?_
    exact prod.lift_fst f prod.snd
  assoc _ _ _ _ := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
    exact compose_assoc P z.1 z.2.1 z.2.2

/-- The simplicial mapping space with degree `n` equal to `Hom(X ⊗ Δ[n], Y)`. -/
def mapping (X Y : SSet.{v}) : SSet.{v} :=
  (SSet.stdSimplex ⋙ tensorLeft X).op ⋙ yoneda.obj Y

/-- The usual simplicial enrichment of simplicial sets, in the tensor presentation. -/
@[instance_reducible] def mappingEnrichment : EnrichedCategory SSet.{v} SSet.{v} where
  Hom := mapping
  id _ := {
    app _ := ↾fun _ => CartesianMonoidalCategory.fst _ _
    naturality := by
      intro n m α
      refine ConcreteCategory.hom_ext _ _ fun _ => ?_
      rfl }
  comp _ _ _ := {
    app _ := ↾fun z =>
      CartesianMonoidalCategory.lift z.1 (CartesianMonoidalCategory.snd _ _) ≫ z.2
    naturality := by
      intro n m α
      refine ConcreteCategory.hom_ext _ _ fun z => ?_
      rfl }
  id_comp _ _ := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun f => ?_
    rfl
  comp_id _ _ := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun f => ?_
    rfl
  assoc _ _ _ _ := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
    rfl

/-- Varying a family over all parameter simplices gives a map of mapping spaces. -/
def mapFamilies (U E F : C) :
    integrate P E F ⟶ mapping (integrate P U E) (integrate P U F) where
  app _ := ↾fun H => theta P U H
  naturality := by
    intro n m α
    refine ConcreteCategory.hom_ext _ _ fun H => ?_
    exact theta_parameter P U H α.unop

/-- The enriched integration functor evaluated at a test object. -/
def enriched (U : C) :
    @EnrichedFunctor SSet.{v} _ _ C (familyEnrichment P) SSet.{v} mappingEnrichment := by
  letI := familyEnrichment P
  letI := mappingEnrichment.{v}
  exact {
    obj := integrate P U
    map := mapFamilies P U
    map_id E := by
      refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun _ => ?_
      exact theta_id P U E n.unop
    map_comp _ _ _ := by
      refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
      exact theta_comp P U z.1 z.2 }

end GlobalResolutions.Integration
