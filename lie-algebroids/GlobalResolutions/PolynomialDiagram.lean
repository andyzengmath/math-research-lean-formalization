module

public import GlobalResolutions.FormRegrading
public import GlobalResolutions.PolynomialDeRham
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

@[expose] public section

/-!
# The simplicial complex of real polynomial forms

A simplex operator sums barycentric coordinates in each fiber and acts by
the same linear map on tangent vectors. Cochain degree p becomes chain
degree -p with the original exterior derivative.
-/

open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Poly

/-- The polynomial p-forms on a simplex indexed by a finite set. -/
abbrev Cell (ι : Type) [Fintype ι] (p : ℕ) := Form (Finset.univ : Finset ι) p

variable {ι κ : Type} [Fintype ι] [Fintype κ] {p : ℕ}

def pull (f : ι → κ) (p : ℕ) : Cell κ p →ₗ[ℝ] Cell ι p :=
  facePull f (fun _ _ => Finset.mem_univ _) p

/-- Pullback of an ambient representative by a map of vertices. -/
@[simp] theorem pull_trace (f : ι → κ) (α : Ambient κ p) :
    pull f p (trace Finset.univ p α) = trace Finset.univ p (Ambient.pullLinear f p α) := rfl

def cells : SimplicialObject (CochainComplex (ModuleCat.{0} ℝ) ℕ) where
  obj m := deRham (Finset.univ : Finset (Fin (m.unop.len + 1)))
  map f := deRhamPull f.unop.toOrderHom (fun _ _ => Finset.mem_univ _)
  map_id _ := deRhamPull_id _
  map_comp f g := deRhamPull_comp g.unop.toOrderHom f.unop.toOrderHom
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)

theorem cells_map_f {m n : SimplexCategory} (r : m ⟶ n) (p : ℕ) :
    (cells.map r.op).f p = ModuleCat.ofHom (pull r.toOrderHom p) := rfl

/-- The unbounded coefficient diagram for the constant-anchor construction. -/
def simplexForms : SimplicialObject (ChainComplex (ModuleCat.{0} ℝ) ℤ) :=
  cells ⋙ regrade

/-- The distinguished cycle is the constant polynomial one. -/
def unit (n : SimplexCategory) :
    HomologicalComplex.tensorUnit (ModuleCat.{0} ℝ) (.down ℤ) ⟶ simplexForms.obj (op n) :=
  formUnit (cells.obj (op n)) (constantOne _) (constantOne_closed _)

@[reassoc, simp] theorem unit_natural {m n : SimplexCategory} (r : m ⟶ n) :
    unit n ≫ simplexForms.map r.op = unit m :=
  formUnit_naturality (cells.map r.op) _ _ _ _
    (deRhamPull_constantOne r.toOrderHom (fun _ _ => Finset.mem_univ _))

end GlobalResolutions.Poly
