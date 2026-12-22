module

public import GlobalResolutions.EnrichedEdges
public import GlobalResolutions.MatrixComparison

@[expose] public section

/-!
# From comparison edges to plot-regular coefficients

Apply the abstract comparison result to an enriched integration functor
at points. The geometric input here is that parameter simplices act on
framed plots and that every endomorphism simplex fixes constant vertices.
These are conditions on evaluation, before taking cochains. The conclusion
uses the two independent edges supplied by the lifting theorem.
-/

open CategoryTheory CategoryTheory.SimplicialCategory MonoidalCategory HomologicalComplex
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Integration

open Raw

universe u v w

attribute [local instance] mappingEnrichment

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {R : Type w} [Ring R] [Coeff R] {D : Tests R}
    (G : @EnrichedFunctor SSet.{v} _ _ C _ SSet.{v} mappingEnrichment) (P : ∀ A, Plots D (G.obj A))

/-- Evaluation in the two simplicial degrees, with the label fixed on a test. -/
def evaluation {A B : C} {n m : ℕ} (e : (sHom A B) _⦋n⦌)
    (x : (G.obj A) _⦋m⦌) (τ : Δ[n] _⦋m⦌) : (G.obj B) _⦋m⦌ :=
  let Φ : G.obj A ⊗ Δ[n] ⟶ G.obj B := (G.map A B).app _ e
  Φ.app _ (x, τ)

/-- Integration respects the framed tests for every fixed simplex operator. -/
def RespectsPlots : Prop :=
  ∀ ⦃A B : C⦄ ⦃n m : ℕ⦄ (e : (sHom A B) _⦋n⦌) (τ : Δ[n] _⦋m⦌)
    ⦃i x a⦄, (P A).family i m x a → (P B).family i m (fun t => evaluation G e (x t) τ) a

/-- The constant-vertex subsimplicial set is fixed throughout every endomorphism family. -/
def FixedBase : Prop :=
  ∀ ⦃A : C⦄ ⦃n m : ℕ⦄ (e : (sHom A A) _⦋n⦌) (τ : Δ[n] _⦋m⦌)
    (x : (G.obj A) _⦋0⦌),
    let z := (G.obj A).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op x
    evaluation G e z τ = z

variable {G P} {A B : C}

/-- Operators of parameter degree zero give the ordinary comparison maps. -/
theorem RespectsPlots.map (h : RespectsPlots G P) (f : A ⟶ B) :
    (P A).Maps (P B) ((underlying G).map f) := by
  intro i n x a hx
  let τ : Δ[0] _⦋n⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)
  have he := h (homEquiv' A B f) τ hx
  unfold evaluation at he
  rw [map_vertex] at he
  exact he

theorem FixedBase.vertex (h : FixedBase G) (f : A ⟶ A) (x : (G.obj A) _⦋0⦌) :
    ((underlying G).map f).app _ x = x := by
  let τ : Δ[0] _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have he := h (homEquiv' A A f) τ x
  simp only [evaluation, SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id,
    types_id_apply, map_vertex] at he
  exact he

theorem FixedBase.degenerate (h : FixedBase G) (e : (sHom A A) _⦋1⦌)
    (x : (G.obj A) _⦋0⦌) (τ : Δ[1] _⦋1⦌) :
    evaluation G e ((G.obj A).σ 0 x) τ = (G.obj A).σ 0 x := by
  have hd : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
    ext i
    simp
  unfold SimplicialObject.σ
  rw [hd]
  exact h e τ x

theorem RespectsPlots.cylinder (h : RespectsPlots G P) (f : A ⟶ B) (g : B ⟶ A)
    (e : SSet.Edge (homEquiv' A A (f ≫ g)) (homEquiv' A A (𝟙 A))) :
    (P A).Cylinder (P A) (homotopyToId G f g e) := by
  intro i m x a hx τ
  exact h e.edge τ hx

theorem FixedBase.pointed (h : FixedBase G) (f : A ⟶ B) (g : B ⟶ A)
    (e : SSet.Edge (homEquiv' A A (f ≫ g)) (homEquiv' A A (𝟙 A))) :
    Pointed (homotopyToId G f g e) := by
  intro x
  rw [Prism.prismSimplex_eq]
  have fixed := h.vertex (f ≫ g) x
  rw [CategoryTheory.Functor.map_comp] at fixed
  exact (h.degenerate e.edge x (SSet.stdSimplex.objMk₁ (0 : Fin 1).succ.castSucc)).trans
    (congrArg ((G.obj A).σ 0) fixed.symm)

/-- The coefficient implication of Corollary 8.5 for the framed plot model.
The local extension input is supplied by coherent_resolutions. -/
theorem comparison_on_Homs (h : Coherent.LocalExtension C) (smooth : RespectsPlots G P)
    (fixed : FixedBase G) (f : A ⟶ B)
    {W V : TwistedPrism.Twisting (algebra (G.obj B) R)}
    (hW : (P B).Admissible W) (hV : (P B).Admissible V) :
    homotopyEquivalences _ _ (Plots.pullHom (smooth.map f) hW hV) := by
  obtain ⟨g, ⟨e⟩, ⟨d⟩⟩ := inverse_edges h f
  exact Plots.homotopyEquivalence (smooth.map f) (smooth.map g)
    (smooth.cylinder g f d) (smooth.cylinder f g e)
    (fixed.pointed g f d) (fixed.pointed f g e) hW hV

theorem comparison_on_objects (h : Coherent.LocalExtension C) (smooth : RespectsPlots G P)
    (fixed : FixedBase G) (f : A ⟶ B)
    {V : TwistedPrism.Twisting (algebra (G.obj A) R)} (hV : (P A).Admissible V) :
    let F := endpoint R ((underlying G).map f)
    ∃ W : TwistedPrism.Twisting (algebra (G.obj B) R), (P B).Admissible W ∧
      (P A).Admissible (F.pull W) ∧
      ∃ U M : Cochain (G.obj A) R, U ∈ (P A).morphisms ∧ M ∈ (P A).morphisms ∧
        U ∈ grade (G.obj A) R 0 ∧ TwistedPrism.Inverse (algebra (G.obj A) R) U M ∧
        (algebra (G.obj A) R).D (F.pull W) V 0 U = 0 ∧
        (algebra (G.obj A) R).D V (F.pull W) 0 M = 0 := by
  obtain ⟨g, ⟨e⟩, _⟩ := inverse_edges h f
  exact Plots.in_essential_image (smooth.map f) (smooth.map g)
    (smooth.cylinder f g e) (fixed.pointed f g e) hV

end GlobalResolutions.Integration
