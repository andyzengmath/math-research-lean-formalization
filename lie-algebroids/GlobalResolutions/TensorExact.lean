module

public import GlobalResolutions.ChainTensor
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# Exactness of the total tensor in the coefficient complex

For a short exact sequence of complexes, choose a splitting in each coefficient
degree `j`. Tensor it with `X.X i` and sum over `i + j = n` to split the sequence
in total degree `n`. This works for unbounded complexes since maps out of the
coproduct are determined by their restrictions to the summands.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex

namespace GlobalResolutions.Relative

variable {k : Type} [Field k] (X : ChainComplex (ModuleCat.{0} k) ℤ)

instance : ((tensorBifunctor k).flip.obj X).Additive where
  map_add {A B f g} := by
    unfold tensorBifunctor
    change mapBifunctorMap (𝟙 X) (f + g) (curriedTensor (ModuleCat.{0} k)) (.down ℤ) =
      mapBifunctorMap (𝟙 X) f _ _ + mapBifunctorMap (𝟙 X) g _ _
    apply HomologicalComplex.hom_ext
    intro n
    rw [add_f_apply]
    apply mapBifunctor.hom_ext
    intro i j hij
    simp only [add_f_apply, Preadditive.comp_add, ι_mapBifunctorMap, CategoryTheory.Functor.map_add,
      Preadditive.add_comp]

/-- Assemble the summandwise retractions and sections in one total degree. -/
private def tensorDegreeSplitting
    {S : ShortComplex (ChainComplex (ModuleCat.{0} k) ℤ)} (hS : S.ShortExact) (n : ℤ) :
    ((S.map ((tensorBifunctor k).flip.obj X)).map (eval (ModuleCat.{0} k) _ n)).Splitting := by
  let F := curriedTensor (ModuleCat.{0} k)
  let σ (i j : ℤ) :=
    (hS.map_of_exact (eval (ModuleCat.{0} k) _ j)).splittingOfProjective.map (F.obj (X.X i))
  dsimp only [ShortComplex.map, eval, tensorBifunctor, CategoryTheory.Functor.flip,
    CategoryTheory.Functor.map₂HomologicalComplex]
  refine
    { r := mapBifunctorDesc fun i j h => (σ i j).r ≫ ιMapBifunctor X S.X₁ F (.down ℤ) i j n h
      s := mapBifunctorDesc fun i j h => (σ i j).s ≫ ιMapBifunctor X S.X₂ F (.down ℤ) i j n h
      f_r := ?_
      s_g := ?_
      id := ?_ }
  all_goals
    apply mapBifunctor.hom_ext
    intro i j h
    simp only [F, Preadditive.comp_add, ι_mapBifunctorDesc, ι_mapBifunctorDesc_assoc,
      Category.assoc, ι_mapBifunctorMap, ι_mapBifunctorMap_assoc, id_f, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp, Category.comp_id]
  · exact (σ i j).f_r_assoc _
  · exact (σ i j).s_g_assoc _
  · simpa only [Preadditive.add_comp, Category.assoc, Category.id_comp] using!
      ((σ i j).id =≫ ιMapBifunctor X S.X₂ F (.down ℤ) i j n h)

/-- Tensoring on the left by a fixed complex over a field preserves finite limits. -/
instance tensor_preservesFiniteLimits : PreservesFiniteLimits ((tensorBifunctor k).flip.obj X) := by
  apply (CategoryTheory.Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr
  intro S hS
  have h := shortExact_of_degreewise_shortExact (S.map ((tensorBifunctor k).flip.obj X))
    (fun n => (tensorDegreeSplitting X hS n).shortExact)
  exact ⟨h.exact, h.mono_f⟩

end GlobalResolutions.Relative
