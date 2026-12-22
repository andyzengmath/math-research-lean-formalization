module

public import GlobalResolutions.Barycentric
public import GlobalResolutions.Normalized
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts

@[expose] public section

/-!
# Parameterized evaluation on integrated simplices

The objectwise construction in Theorem 5.3 and the homotopies in Section 6.
For the geometric application, supply a category containing the NQ objects and
test objects, with binary products and a functor `P` realizing the shifted
tangent of each smooth simplex and each smooth parameter map. Families are
morphisms `E × P(n) ⟶ F`; a plot has source `U × P(m)`. Realizing the geometric
and polynomial families in this category and descent on the plot site are
separate inputs. The formulas here use only products, composition and the
real barycentric functor.
-/

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open scoped Simplicial

noncomputable section

universe u v

namespace GlobalResolutions.Integration

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C]
variable (P : RealSimplex ⥤ C) (U : C) {E F G : C} {l m n : SimplexCategory}

/-- `P` models the shifted tangent of a real simplex. -/
abbrev parameter := realSimplex ⋙ P

/-- A family of maps with parameter in a simplex. A plot has source object `U`. -/
abbrev Family (E F : C) (n : SimplexCategory) :=
  E ⨯ (parameter P).obj n ⟶ F

/-- The integration simplicial set on one test object: precompose in the simplex variable. -/
def integrate (E : C) : SSet.{v} :=
  (parameter P ⋙ prod.functor.obj U).op ⋙ yoneda.obj E

theorem integrate_map (α : l ⟶ m) (σ : Family P U E m) :
    (integrate P U E).map α.op σ = prod.map (𝟙 U) ((parameter P).map α) ≫ σ := rfl

/-- Evaluation uses the second projection and the image of the real barycentric map. -/
def evaluate (H : Family P E F n) (σ : Family P U E m) (τ : m ⟶ n) : Family P U F m :=
  prod.lift σ (prod.snd ≫ (parameter P).map τ) ≫ H

/-- Restriction in the integration degree. -/
theorem evaluate_simplex (H : Family P E F n) (σ : Family P U E m)
    (α : l ⟶ m) (τ : m ⟶ n) :
    (integrate P U F).map α.op (evaluate P U H σ τ) =
      evaluate P U H ((integrate P U E).map α.op σ) (α ≫ τ) := by
  rw [integrate_map, integrate_map, evaluate, evaluate,
    prod.comp_lift_assoc, prod.map_snd_assoc, CategoryTheory.Functor.map_comp]

/-- Restriction in the mapping degree. -/
theorem evaluate_parameter (H : Family P E F n) (σ : Family P U E l)
    (τ : l ⟶ m) (θ : m ⟶ n) :
    evaluate P U ((integrate P E F).map θ.op H) σ τ = evaluate P U H σ (τ ≫ θ) := by
  rw [integrate_map]
  simp [evaluate]

/-- Naturality under pullback along maps of test objects. -/
theorem evaluate_plot {V : C} (u : V ⟶ U) (H : Family P E F n)
    (σ : Family P U E m) (τ : m ⟶ n) :
    prod.map u (𝟙 _) ≫ evaluate P U H σ τ =
      evaluate P V H (prod.map u (𝟙 _) ≫ σ) τ := by
  simp [evaluate, prod.comp_lift_assoc]

/-- Composition substitutes the first family while retaining the common parameter. -/
def compose (H : Family P E F n) (K : Family P F G n) : Family P E G n :=
  prod.lift H prod.snd ≫ K

@[simp] theorem evaluate_id (σ : Family P U E m) (τ : m ⟶ n) :
    evaluate P U prod.fst σ τ = σ :=
  prod.lift_fst _ _

theorem evaluate_comp (H : Family P E F n) (K : Family P F G n)
    (σ : Family P U E m) (τ : m ⟶ n) :
    evaluate P U (compose P H K) σ τ = evaluate P U K (evaluate P U H σ τ) τ := by
  simp [evaluate, compose, prod.comp_lift_assoc]

/-- The simplicial action of a single parameter family at the test object `U`. -/
def theta (H : Family P E F n) :
    integrate P U E ⊗ SSet.stdSimplex.obj n ⟶ integrate P U F where
  app _ := ↾fun z => evaluate P U H z.1 (SSet.stdSimplex.objEquiv z.2)
  naturality := by
    intro m l α
    apply ConcreteCategory.hom_ext
    intro z
    exact (evaluate_simplex P U H z.1 α.unop (SSet.stdSimplex.objEquiv z.2)).symm

theorem theta_apply (H : Family P E F n) (σ : Family P U E m) (τ : m ⟶ n) :
    (theta P U H).app (op m) (σ, SSet.stdSimplex.objEquiv.symm τ) =
      prod.lift σ (prod.snd ≫ P.map (realSimplex.map τ)) ≫ H := rfl

theorem theta_parameter (H : Family P E F n) (α : m ⟶ n) :
    theta P U ((integrate P E F).map α.op H) =
      integrate P U E ◁ SSet.stdSimplex.map α ≫ theta P U H := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact evaluate_parameter P U H z.1 (SSet.stdSimplex.objEquiv z.2) α

theorem theta_id (E : C) (n : SimplexCategory) :
    theta P U (prod.fst : Family P E E n) = CartesianMonoidalCategory.fst _ _ := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact evaluate_id P U z.1 (SSet.stdSimplex.objEquiv z.2)

theorem theta_comp (H : Family P E F n) (K : Family P F G n) :
    theta P U (compose P H K) =
      CartesianMonoidalCategory.lift (theta P U H) (CartesianMonoidalCategory.snd _ _) ≫
        theta P U K := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact evaluate_comp P U H K z.1 (SSet.stdSimplex.objEquiv z.2)

/-- Restriction of integrated simplices along a map of test objects. -/
def restrict {V : C} (u : V ⟶ U) (E : C) : integrate P U E ⟶ integrate P V E where
  app _ := ↾fun σ => prod.map u (𝟙 _) ≫ σ
  naturality := by
    intro m l α
    refine ConcreteCategory.hom_ext _ _ fun σ => ?_
    change Family P U E m.unop at σ
    change prod.map u (𝟙 _) ≫ prod.map (𝟙 U) ((parameter P).map α.unop) ≫ σ =
      prod.map (𝟙 V) ((parameter P).map α.unop) ≫ prod.map u (𝟙 _) ≫ σ
    rw [prod.map_map_assoc, prod.map_map_assoc, Category.comp_id, Category.id_comp,
      Category.comp_id, Category.id_comp]

theorem theta_plot {V : C} (u : V ⟶ U) (H : Family P E F n) :
    theta P U H ≫ restrict P U u F = restrict P U u E ▷ _ ≫ theta P V H := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact evaluate_plot P U u H z.1 (SSet.stdSimplex.objEquiv z.2)

/-- Postcomposition by an ordinary map. -/
def induced (f : E ⟶ F) : integrate P U E ⟶ integrate P U F :=
  CategoryTheory.Functor.whiskerLeft (parameter P ⋙ prod.functor.obj U).op (yoneda.map f)

@[simp] theorem induced_id (E : C) : induced P U (𝟙 E) = 𝟙 _ := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ => ?_
  exact Category.comp_id σ

theorem induced_comp (f : E ⟶ F) (g : F ⟶ G) :
    induced P U (f ≫ g) = induced P U f ≫ induced P U g := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ => ?_
  exact (Category.assoc σ f g).symm

/-- The constant simplex on a vertex plot. -/
def constantVertex (x : Family P U E ⦋0⦌) (m : SimplexCategory) : Family P U E m :=
  (integrate P U E).map (SimplexCategory.const m ⦋0⦌ 0).op x

@[simp] theorem constantVertex_map (x : Family P U E ⦋0⦌) (τ : m ⟶ n) :
    (integrate P U E).map τ.op (constantVertex P U x n) = constantVertex P U x m := by
  exact ((integrate P U E).map_comp_apply (SimplexCategory.const n ⦋0⦌ 0).op τ.op x).symm

@[simp] theorem constantVertex_zero (x : Family P U E ⦋0⦌) :
    constantVertex P U x ⦋0⦌ = x := by
  have e : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by ext i; simp
  unfold constantVertex
  rw [e, op_id, CategoryTheory.Functor.map_id]
  rfl

theorem constantVertex_edge (x : Family P U E ⦋0⦌) :
    (integrate P U E).σ 0 x = constantVertex P U x ⦋1⦌ := by
  have e : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
    ext i
    simp
  unfold SimplicialObject.σ constantVertex
  rw [e]

/-- On a vertex, evaluation over the entire parameter simplex is constant.
For pointed maps over the same base, `vtx` is the fixed identification of vertices. -/
def FixesVertices (H : Family P E F n)
    (vtx : Family P U E ⦋0⦌ → Family P U F ⦋0⦌) : Prop :=
  ∀ x, evaluate P U H (constantVertex P U x n) (𝟙 n) = constantVertex P U (vtx x) n

theorem evaluate_fixed {H : Family P E F n}
    {vtx : Family P U E ⦋0⦌ → Family P U F ⦋0⦌}
    (h : FixesVertices P U H vtx) (x : Family P U E ⦋0⦌) (τ : m ⟶ n) :
    evaluate P U H (constantVertex P U x m) τ = constantVertex P U (vtx x) m := by
  have e := congrArg ((integrate P U F).map τ.op) (h x)
  rw [evaluate_simplex, Category.comp_id, constantVertex_map, constantVertex_map] at e
  exact e

/-- A vertex restriction of a family is induced by an ordinary map. -/
def AtVertex (H : Family P E F n) (t : Fin (n.len + 1)) (f : E ⟶ F) : Prop :=
  (integrate P E F).map (SimplexCategory.const ⦋0⦌ n t).op H = prod.fst ≫ f

theorem evaluate_const {H : Family P E F n} {t : Fin (n.len + 1)} {f : E ⟶ F}
    (hf : AtVertex P H t f) (σ : Family P U E m) :
    evaluate P U H σ (SimplexCategory.const m n t) = σ ≫ f := by
  have e := evaluate_parameter P U H σ (SimplexCategory.const m ⦋0⦌ 0)
    (SimplexCategory.const ⦋0⦌ n t)
  unfold AtVertex at hf
  rw [hf] at e
  exact e.symm.trans (prod.lift_fst_assoc _ _ _)

/-- A one-parameter family with specified endpoints gives an actual simplicial homotopy. -/
def edgeHomotopy {f g : E ⟶ F} (H : Family P E F ⦋1⦌)
    (hf : AtVertex P H 0 f) (hg : AtVertex P H 1 g) :
    SSet.Homotopy (induced P U f) (induced P U g) where
  h := theta P U H
  h₀ := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ => ?_
    exact evaluate_const P U hf σ
  h₁ := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ => ?_
    exact evaluate_const P U hg σ
  rel := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
    exact False.elim z.1.2

theorem edgeHomotopy_pointed {f g : E ⟶ F} (H : Family P E F ⦋1⦌)
    (hf : AtVertex P H 0 f) (hg : AtVertex P H 1 g)
    {vtx : Family P U E ⦋0⦌ → Family P U F ⦋0⦌}
    (h : FixesVertices P U H vtx) :
    Raw.Pointed (edgeHomotopy P U H hf hg) := by
  intro x
  rw [Prism.prismSimplex_eq]
  change Family P U E ⦋0⦌ at x
  have hv := evaluate_fixed P U h x (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  rw [constantVertex_zero, constantVertex_zero, evaluate_const P U hf] at hv
  let τ : ⦋1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv.{v} (SSet.stdSimplex.objMk₁
    (0 : Fin 1).succ.castSucc)
  change evaluate P U H ((integrate P U E).σ 0 x) τ = (integrate P U F).σ 0 (x ≫ f)
  rw [constantVertex_edge, constantVertex_edge, hv, evaluate_fixed P U h]

/-- Data before integration: a family over the real interval from a given
endomorphism to the identity, constant on all vertex plots over `U`. -/
structure PointedCylinderToId (f : E ⟶ E) where
  family : Family P E E ⦋1⦌
  start : AtVertex P family 0 f
  finish : AtVertex P family 1 (𝟙 E)
  fixed : FixesVertices P U family id

theorem pointed_composite {f : E ⟶ F} {g : F ⟶ E}
    (H : PointedCylinderToId P U (f ≫ g)) :
    ∃ h : SSet.Homotopy (induced P U f ≫ induced P U g) (𝟙 _), Raw.Pointed h := by
  rw [← induced_comp, ← induced_id P U E]
  exact ⟨edgeHomotopy P U H.family H.start H.finish,
    edgeHomotopy_pointed P U H.family H.start H.finish H.fixed⟩

/-- A pair of pointed inverse families induces chain homotopy equivalences
on normalized Hom complexes with fixed graded coefficients. -/
theorem normalized_equivalence {R : Type*} [Ring R] [Raw.Coeff R]
    (f : E ⟶ F) (g : F ⟶ E)
    (H : PointedCylinderToId P U (g ≫ f)) (K : PointedCylinderToId P U (f ≫ g))
    {W V : TwistedPrism.Twisting (Raw.algebra (integrate P U F) R)}
    (hW : W.r.StrictUnit) (hV : V.r.StrictUnit) :
    HomologicalComplex.homotopyEquivalences _ _ (Raw.pullHom (induced P U f) hW hV) := by
  obtain ⟨_, hH⟩ := pointed_composite P U H
  obtain ⟨_, hK⟩ := pointed_composite P U K
  exact Raw.normalized_homotopyEquivalence (induced P U f) (induced P U g) hH hK hW hV

end GlobalResolutions.Integration
