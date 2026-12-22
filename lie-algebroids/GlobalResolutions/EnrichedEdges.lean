module

public import GlobalResolutions.EnrichedAction
public import GlobalResolutions.Resolutions

@[expose] public section

/-!
# Edges of enriched mapping spaces

A simplicial functor into the tensor presentation of simplicial sets acts
on ordinary arrows by restriction along the unique zero-simplex label.
The image of a mapping-space edge is the map of its homotopy cylinder.
-/

open CategoryTheory CategoryTheory.SimplicialCategory MonoidalCategory Opposite
open scoped Simplicial

noncomputable section

universe u v

namespace GlobalResolutions.Integration

attribute [local instance] mappingEnrichment

open CartesianMonoidalCategory

variable {R : Type u} [Category.{v} R] [SimplicialCategory R]
variable (G : @EnrichedFunctor SSet.{v} _ _ R _ SSet.{v} mappingEnrichment)
variable {A B D : R}

/-- Attach the unique simplex label in `Δ[0]`. -/
def zeroSection (X : SSet.{v}) : X ⟶ X ⊗ Δ[0] :=
  lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X)

@[simp] theorem zeroSection_fst (X : SSet.{v}) :
    zeroSection X ≫ fst X Δ[0] = 𝟙 _ := lift_fst _ _

@[simp] theorem fst_zeroSection (X : SSet.{v}) :
    fst X Δ[0] ≫ zeroSection X = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, zeroSection_fst, Category.comp_id, Category.id_comp]

/-- The image of a vertex as a map with parameter `Δ[0]`. -/
def vertexMap (f : A ⟶ B) : G.obj A ⊗ Δ[0] ⟶ G.obj B :=
  (G.map A B).app _ (homEquiv' A B f)

private theorem vertexMap_id (A : R) : vertexMap G (𝟙 A) = fst _ _ := by
  change (G.map A A).app _ ((eHomEquiv SSet (𝟙 A)).app _ PUnit.unit) = _
  rw [eHomEquiv_id]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id A) (op ⦋0⦌)) PUnit.unit

private theorem vertexMap_comp (f : A ⟶ B) (g : B ⟶ D) :
    vertexMap G (f ≫ g) = lift (vertexMap G f) (snd _ _) ≫ vertexMap G g := by
  change (G.map A D).app _ ((eHomEquiv SSet (f ≫ g)).app _ PUnit.unit) = _
  rw [eHomEquiv_comp]
  let z : (sHom A B ⊗ sHom B D) _⦋0⦌ := (homEquiv' A B f, homEquiv' B D g)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_comp A B D) (op ⦋0⦌)) z

private theorem vertexMap_factor (f : A ⟶ B) :
    vertexMap G f = fst _ _ ≫ zeroSection (G.obj A) ≫ vertexMap G f := by
  rw [← Category.assoc, fst_zeroSection, Category.id_comp]

/-- The ordinary functor underlying a simplicial-set valued enriched functor. -/
def underlying : R ⥤ SSet.{v} where
  obj := G.obj
  map f := zeroSection _ ≫ vertexMap G f
  map_id _ := by rw [vertexMap_id, zeroSection_fst]
  map_comp f g := by
    conv_lhs => rw [vertexMap_comp, vertexMap_factor G g, lift_fst_assoc]
    rw [Category.assoc]

theorem map_vertex (f : A ⟶ B) :
    (G.map A B).app _ (homEquiv' A B f) = fst _ _ ≫ (underlying G).map f :=
  vertexMap_factor G f

variable {f g : A ⟶ B}

theorem homotopy_h₀ (e : SSet.Edge (homEquiv' A B f) (homEquiv' A B g)) :
    SSet.ι₀ ≫ (G.map A B).app _ e.edge = (underlying G).map f := by
  have h := (e.map (G.map A B)).src_eq
  change G.obj A ◁ SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
    (G.map A B).app _ e.edge = vertexMap G f at h
  change SSet.ι₀ ≫ _ = zeroSection _ ≫ vertexMap G f
  rw [← h, SimplexCategory.δ_one_eq_const]
  rfl

theorem homotopy_h₁ (e : SSet.Edge (homEquiv' A B f) (homEquiv' A B g)) :
    SSet.ι₁ ≫ (G.map A B).app _ e.edge = (underlying G).map g := by
  have h := (e.map (G.map A B)).tgt_eq
  change G.obj A ◁ SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
    (G.map A B).app _ e.edge = vertexMap G g at h
  change SSet.ι₁ ≫ _ = zeroSection _ ≫ vertexMap G g
  rw [← h, SimplexCategory.δ_zero_eq_const]
  rfl

/-- A mapping-space edge acts on the full simplicial cylinder. -/
def homotopy (e : SSet.Edge (homEquiv' A B f) (homEquiv' A B g)) :
    SSet.Homotopy ((underlying G).map f) ((underlying G).map g) where
  h := (G.map A B).app _ e.edge
  h₀ := homotopy_h₀ G e
  h₁ := homotopy_h₁ G e
  rel := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
    exact False.elim z.1.2

@[simp] theorem homotopy_h (e : SSet.Edge (homEquiv' A B f) (homEquiv' A B g)) :
    (homotopy G e).h = (G.map A B).app _ e.edge := rfl

theorem homotopyToId_h₀ (f : A ⟶ B) (g : B ⟶ A)
    (e : SSet.Edge (homEquiv' A A (f ≫ g)) (homEquiv' A A (𝟙 A))) :
    SSet.ι₀ ≫ (G.map A A).app _ e.edge = (underlying G).map f ≫ (underlying G).map g :=
  (homotopy_h₀ G e).trans ((underlying G).map_comp f g)

theorem homotopyToId_h₁ (f : A ⟶ B) (g : B ⟶ A)
    (e : SSet.Edge (homEquiv' A A (f ≫ g)) (homEquiv' A A (𝟙 A))) :
    SSet.ι₁ ≫ (G.map A A).app _ e.edge = 𝟙 (G.obj A) :=
  (homotopy_h₁ G e).trans ((underlying G).map_id A)

/-- The same cylinder with endpoints expressed using ordinary composition and identity. -/
def homotopyToId (f : A ⟶ B) (g : B ⟶ A)
    (e : SSet.Edge (homEquiv' A A (f ≫ g)) (homEquiv' A A (𝟙 A))) :
    SSet.Homotopy ((underlying G).map f ≫ (underlying G).map g) (𝟙 _) where
  h := (G.map A A).app _ e.edge
  h₀ := homotopyToId_h₀ G f g e
  h₁ := homotopyToId_h₁ G f g e
  rel := (homotopy G e).rel

@[simp] theorem homotopyToId_h (f : A ⟶ B) (g : B ⟶ A)
    (e : SSet.Edge (homEquiv' A A (f ≫ g)) (homEquiv' A A (𝟙 A))) :
    (homotopyToId G f g e).h = (G.map A A).app _ e.edge := rfl

/-- Both independently chosen inverse edges give inverse simplicial homotopies. -/
theorem inverse_homotopies (hf : HasInverseEdges f) :
    ∃ g : B ⟶ A,
      Nonempty (SSet.Homotopy ((underlying G).map f ≫ (underlying G).map g) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy ((underlying G).map g ≫ (underlying G).map f) (𝟙 _)) := by
  obtain ⟨g, ⟨e⟩, ⟨e'⟩⟩ := hf
  exact ⟨g, ⟨homotopyToId G f g e⟩, ⟨homotopyToId G g f e'⟩⟩

end GlobalResolutions.Integration
