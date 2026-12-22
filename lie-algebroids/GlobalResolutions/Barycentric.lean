module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

/-!
# Smooth real simplex parameters

The barycentric map of a simplex operator is the restriction of a continuous
linear map. Its coordinate formula and its differential use the same fiber sums.
-/

open CategoryTheory Convexity
open scoped Simplicial ContDiff

noncomputable section

namespace GlobalResolutions.Integration

variable {l m n : SimplexCategory}

/-- The real simplex with vertices indexed by the given finite ordinal. -/
abbrev Points (n : SimplexCategory) := StdSimplex ℝ (Fin (n.len + 1))

/-- Ambient barycentric coordinates, allowing unrestricted real entries. -/
abbrev Coordinates (n : SimplexCategory) := Fin (n.len + 1) → ℝ

/-- The affine simplex map associated to a weakly increasing map of vertices. -/
def bary (τ : m ⟶ n) : Points m → Points n :=
  StdSimplex.map τ.toOrderHom

/-- The linear extension to all real coordinates. -/
def baryLinear (τ : m ⟶ n) : Coordinates m →L[ℝ] Coordinates n :=
  ⟨FunOnFinite.linearMap ℝ ℝ τ.toOrderHom,
    FunOnFinite.continuous_linearMap ℝ ℝ τ.toOrderHom⟩

theorem baryLinear_apply (τ : m ⟶ n) (v : Coordinates m) (j : Fin (n.len + 1)) :
    baryLinear τ v j = ∑ i with τ.toOrderHom i = j, v i :=
  FunOnFinite.linearMap_apply_apply ℝ ℝ τ.toOrderHom v j

theorem bary_restrict (τ : m ⟶ n) (t : Points m) :
    baryLinear τ t.weights = (bary τ t).weights := by
  change FunOnFinite.map τ.toOrderHom (Finsupp.equivFunOnFinite t.weights) = _
  rw [FunOnFinite.map, Equiv.symm_apply_apply]
  rfl

theorem bary_apply (τ : m ⟶ n) (t : Points m) (j : Fin (n.len + 1)) :
    (bary τ t).weights j = ∑ i with τ.toOrderHom i = j, t.weights i := by
  rw [← bary_restrict, baryLinear_apply]

@[simp] theorem baryLinear_id (m : SimplexCategory) :
    baryLinear (𝟙 m) = ContinuousLinearMap.id ℝ (Coordinates m) := by
  apply ContinuousLinearMap.ext
  intro x
  exact DFunLike.congr_fun (FunOnFinite.linearMap_id ℝ ℝ (Fin (m.len + 1))) x

theorem baryLinear_comp (α : l ⟶ m) (τ : m ⟶ n) :
    baryLinear (α ≫ τ) = (baryLinear τ).comp (baryLinear α) := by
  apply ContinuousLinearMap.ext
  intro x
  exact DFunLike.congr_fun (FunOnFinite.linearMap_comp ℝ ℝ α.toOrderHom τ.toOrderHom) x

theorem bary_smooth (τ : m ⟶ n) : ContDiff ℝ ∞ (baryLinear τ) :=
  (baryLinear τ).contDiff

theorem bary_hasFDerivAt (τ : m ⟶ n) (t : Coordinates m) :
    HasFDerivAt (baryLinear τ) (baryLinear τ) t :=
  (baryLinear τ).hasFDerivAt

@[simp] theorem bary_id (t : Points m) : bary (𝟙 m) t = t :=
  StdSimplex.map_id t

theorem bary_comp (α : l ⟶ m) (τ : m ⟶ n) (t : Points l) :
    bary (α ≫ τ) t = bary τ (bary α t) :=
  StdSimplex.map_comp t α.toOrderHom τ.toOrderHom

@[simp] theorem bary_vertex (τ : m ⟶ n) (i : Fin (m.len + 1)) :
    bary τ (.single i) = .single (τ.toOrderHom i) :=
  StdSimplex.map_single i τ.toOrderHom

@[simp] theorem bary_const (j : Fin (n.len + 1)) (t : Points m) :
    bary (SimplexCategory.const m n j) t = .single j :=
  StdSimplex.map_const t j

/-- Objects of the category of real standard simplices. -/
structure RealSimplex where
  shape : SimplexCategory

/-- A map of simplices smooth up to all faces, witnessed by an ambient extension. -/
@[ext] structure SmoothMap (X Y : RealSimplex) where
  toFun : Points X.shape → Points Y.shape
  smooth : ∃ F : Coordinates X.shape → Coordinates Y.shape, ContDiff ℝ ∞ F ∧
    ∀ t : Points X.shape, F t.weights = (toFun t).weights

instance : Category RealSimplex where
  Hom := SmoothMap
  id _ := ⟨id, id, contDiff_id, fun _ => rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, by
    obtain ⟨F, hF, hf⟩ := f.smooth
    obtain ⟨G, hG, hg⟩ := g.smooth
    exact ⟨G ∘ F, hG.comp hF, fun t => by simp only [Function.comp_apply, hf, hg]⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Every simplex operator acts by a smooth map of real simplices. -/
def realSimplex : SimplexCategory ⥤ RealSimplex where
  obj n := ⟨n⟩
  map τ := ⟨bary τ, baryLinear τ, bary_smooth τ, bary_restrict τ⟩
  map_id _ := SmoothMap.ext (funext fun t => bary_id t)
  map_comp α τ := SmoothMap.ext (funext fun t => bary_comp α τ t)

@[simp] theorem realSimplex_map (τ : m ⟶ n) :
    (realSimplex.map τ).toFun = bary τ := rfl

end GlobalResolutions.Integration
