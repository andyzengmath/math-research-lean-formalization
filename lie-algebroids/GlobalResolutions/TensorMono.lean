module

public import GlobalResolutions.TensorExact

@[expose] public section

/-!
# Monomorphisms in the first tensor factor
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex

namespace GlobalResolutions.Relative

variable {k : Type} [Field k] {X Y : ChainComplex (ModuleCat.{0} k) ℤ}

/-- Tensoring on the right by an unbounded complex preserves monomorphisms.
Split the inclusion in each degree and tensor each retraction with the
corresponding term of the coefficient complex. -/
theorem tensorBy_mono (A : ChainComplex (ModuleCat.{0} k) ℤ) (f : X ⟶ Y) [Mono f] :
    Mono ((tensorBy A).map f) := by
  let F := curriedTensor (ModuleCat.{0} k)
  have hS (i : ℤ) : (ShortComplex.cokernelSequence (f.f i)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact (f.f i))
      (inferInstance : Mono (f.f i)) inferInstance
  let σ (i j : ℤ) := (hS i).splittingOfProjective.map (F.flip.obj (A.X j))
  change Mono (mapBifunctorMap f (𝟙 A) F (.down ℤ))
  refine mono_of_mono_f _ fun n => SplitMono.mono ⟨mapBifunctorDesc
    (fun i j h => (σ i j).r ≫ ιMapBifunctor X A F (.down ℤ) i j n h), ?_⟩
  apply mapBifunctor.hom_ext
  intro i j h
  simp only [ι_mapBifunctorMap_assoc, id_f, CategoryTheory.Functor.map_id, Category.id_comp,
    ι_mapBifunctorDesc, Category.comp_id]
  exact (σ i j).f_r_assoc _

end GlobalResolutions.Relative
