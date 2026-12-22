module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

@[expose] public section

/-!
# Tensoring unbounded chain complexes over a field

In degree `n` the total tensor is the coproduct of `K.X i ⊗ A.X j` over
`i + j = n`. The sign on the differential of `A` is `(-1)^i`.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory HomologicalComplex

universe u

namespace GlobalResolutions.Relative

instance : ComplexShape.TensorSigns (.down ℤ) where
  ε' := MonoidHom.mk' (fun i => Int.negOnePow i.toAdd) (by simp [Int.negOnePow_add])
  rel_add p q r (hpq : q + 1 = p) := by dsimp; omega
  add_rel p q r (hpq : q + 1 = p) := by dsimp; omega
  ε'_succ := by rintro _ q rfl; simp [Int.negOnePow_succ]

variable {k : Type u} [Field k] {A B D : ChainComplex (ModuleCat.{u} k) ℤ}

/-- The total tensor functor in the order `A ↦ (K ↦ K ⊗ A)`. -/
def tensorBifunctor (k : Type u) [Field k] :
    ChainComplex (ModuleCat.{u} k) ℤ ⥤ ChainComplex (ModuleCat.{u} k) ℤ ⥤
      ChainComplex (ModuleCat.{u} k) ℤ :=
  ((curriedTensor (ModuleCat.{u} k)).map₂HomologicalComplex (.down ℤ) (.down ℤ) (.down ℤ)).flip

/-- Tensor on the right by the coefficient complex `A`. -/
def tensorBy (A : ChainComplex (ModuleCat.{u} k) ℤ) :
    ChainComplex (ModuleCat.{u} k) ℤ ⥤ ChainComplex (ModuleCat.{u} k) ℤ :=
  (tensorBifunctor k).obj A

instance (A : ChainComplex (ModuleCat.{u} k) ℤ) : (tensorBy A).Additive where
  map_add {K L f g} := by
    unfold tensorBy tensorBifunctor
    change mapBifunctorMap (f + g) (𝟙 A) (curriedTensor (ModuleCat.{u} k)) (.down ℤ) =
      mapBifunctorMap f (𝟙 A) _ _ + mapBifunctorMap g (𝟙 A) _ _
    apply HomologicalComplex.hom_ext
    intro n
    rw [add_f_apply]
    apply mapBifunctor.hom_ext
    intro i j hij
    simp only [add_f_apply, Preadditive.comp_add, ι_mapBifunctorMap, CategoryTheory.Functor.map_add,
      NatTrans.app_add, Preadditive.add_comp]

/-- Change coefficients along a chain map. -/
def tensorRestriction (q : A ⟶ B) : tensorBy A ⟶ tensorBy B :=
  (tensorBifunctor k).map q

theorem tensorRestriction_comp (q : A ⟶ B) (r : B ⟶ D) :
    tensorRestriction q ≫ tensorRestriction r = tensorRestriction (q ≫ r) :=
  ((tensorBifunctor k).map_comp q r).symm

/-- On each summand the map is tensoring the epimorphism `q.f j` on the
left by `K.X i`. Joint epimorphy of the inclusions handles infinite sums. -/
theorem tensorRestriction_epi (K : ChainComplex (ModuleCat.{u} k) ℤ) (q : A ⟶ B) [Epi q] :
    Epi ((tensorRestriction q).app K) := by
  let F := curriedTensor (ModuleCat.{u} k)
  change Epi (mapBifunctorMap (𝟙 K) q F (.down ℤ))
  refine epi_of_epi_f _ fun n => ?_
  constructor
  intro Z f g h
  apply mapBifunctor.hom_ext
  intro i j hij
  have h' := congrArg (fun a => ιMapBifunctor K A F (.down ℤ) i j n hij ≫ a) h
  simp only [ι_mapBifunctorMap_assoc, id_f, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at h'
  exact (cancel_epi ((F.obj (K.X i)).map (q.f j))).mp h'

/-- A contraction on the first factor induces a contraction on the total tensor. -/
theorem tensorBy_contractible (A : ChainComplex (ModuleCat.{u} k) ℤ)
    {K : ChainComplex (ModuleCat.{u} k) ℤ} (h : Homotopy (𝟙 K) 0) :
    Nonempty (Homotopy (𝟙 ((tensorBy A).obj K)) 0) := by
  have H := mapBifunctorMapHomotopy₁ h (𝟙 A) (curriedTensor (ModuleCat.{u} k)) (.down ℤ)
  change Homotopy ((tensorBy A).map (𝟙 K)) ((tensorBy A).map (0 : K ⟶ K)) at H
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero] at H
  exact ⟨H⟩

/-- The inverse right unitor as a natural transformation. -/
def tensorUnitInclusion (k : Type u) [Field k] :
    𝟭 (ChainComplex (ModuleCat.{u} k) ℤ) ⟶
      tensorBy (HomologicalComplex.tensorUnit (ModuleCat.{u} k) (.down ℤ)) where
  app K := (HomologicalComplex.rightUnitor K).inv
  naturality K L f := by
    apply HomologicalComplex.hom_ext
    intro n
    change f.f n ≫ (rightUnitor' L).inv n = (rightUnitor' K).inv n ≫
      (mapBifunctorMap f (𝟙 (HomologicalComplex.tensorUnit (ModuleCat.{u} k) (.down ℤ)))
        (curriedTensor (ModuleCat.{u} k)) (.down ℤ)).f n
    rw [rightUnitor'_inv, rightUnitor'_inv, Category.assoc, Category.assoc, ι_mapBifunctorMap]
    simp only [id_f, CategoryTheory.Functor.map_id, Category.id_comp, curriedTensor_map_app,
      whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

/-- Extend by a constant cycle, represented by a chain map from `k[0]`. -/
def tensorUnitMap (u : HomologicalComplex.tensorUnit (ModuleCat.{u} k) (.down ℤ) ⟶ A) :
    𝟭 (ChainComplex (ModuleCat.{u} k) ℤ) ⟶ tensorBy A :=
  tensorUnitInclusion k ≫ tensorRestriction u

theorem tensorUnitMap_comp (u : HomologicalComplex.tensorUnit (ModuleCat.{u} k) (.down ℤ) ⟶ A)
    (q : A ⟶ B) : tensorUnitMap u ≫ tensorRestriction q = tensorUnitMap (u ≫ q) := by
  rw [tensorUnitMap, tensorUnitMap, Category.assoc, tensorRestriction_comp]

end GlobalResolutions.Relative
