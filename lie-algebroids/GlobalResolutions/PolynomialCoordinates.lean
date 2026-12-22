module

public import GlobalResolutions.Barycentric
public import GlobalResolutions.PolynomialChart
public import GlobalResolutions.PolynomialDiagram
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

/-!
# Independent coordinates on each polynomial simplex

Eliminating the zeroth barycentric coordinate identifies the entire
cochain complex with polynomial alternating fields on real n-space.
The linear maps on barycentric coordinates agree with those used for
the real simplex parameters in enriched evaluation.
-/

open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Poly

variable {n p : ℕ}

theorem chartEquiv_faceD (α : Cell (Fin (n + 1)) p) :
    chartEquiv n (p + 1) (faceD Finset.univ p α) =
      Ambient.derivative (Fin n) p (chartEquiv n p α) := by
  obtain ⟨β, rfl⟩ := (chartEquiv n p).symm.surjective α
  rw [LinearEquiv.apply_symm_apply, chartEquiv_symm_apply, faceD_trace,
    Ambient.derivative_pull, ← chartEquiv_symm_apply, LinearEquiv.apply_symm_apply]

/-- Polynomial alternating fields on real n-space with the exterior derivative. -/
def coordinateForms (n : ℕ) : CochainComplex (ModuleCat.{0} ℝ) ℕ :=
  CochainComplex.of (fun p => ModuleCat.of ℝ (Ambient (Fin n) p))
    (fun p => ModuleCat.ofHom (Ambient.derivative (Fin n) p)) fun _ => by
      apply ConcreteCategory.hom_ext
      intro α
      exact Ambient.derivative_derivative α

/-- The quotient by vanishing on the affine simplex and its tangent
directions gives all polynomial forms in n independent coordinates. -/
def chartIso (n : ℕ) : cells.obj (op ⦋n⦌) ≅ coordinateForms n :=
  HomologicalComplex.Hom.isoOfComponents (fun p => (chartEquiv n p).toModuleIso) <| by
    intro i j hij
    change i + 1 = j at hij
    subst j
    have hc : (coordinateForms n).d i (i + 1) =
        ModuleCat.ofHom (Ambient.derivative (Fin n) i) :=
      CochainComplex.of_d (fun p => ModuleCat.of ℝ (Ambient (Fin n) p))
        (fun p => ModuleCat.ofHom (Ambient.derivative (Fin n) p)) i
    have hs : (cells.obj (op ⦋n⦌)).d i (i + 1) =
        ModuleCat.ofHom (faceD (Finset.univ : Finset (Fin (n + 1))) i) :=
      deRham_d _ _
    rw [hc, hs]
    apply ConcreteCategory.hom_ext
    intro α
    exact (chartEquiv_faceD (n := n) (p := i) α).symm

/-- A form above the dimension of the affine simplex vanishes. -/
theorem above_dimension (h : n < p) : Subsingleton (Cell (Fin (n + 1)) p) := by
  have vanish (α : Ambient (Fin n) p) : α = 0 := by
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    apply (α.val x).toAlternatingMap.map_linearDependent
    intro hv
    exact h.not_ge (by simpa [Module.finrank_pi] using hv.fintype_card_le_finrank)
  exact ⟨fun α β => (chartEquiv n p).injective ((vanish _).trans (vanish _).symm)⟩

/-- The pullback uses the parameter map of the enriched evaluation. -/
theorem real_simplex {m n : SimplexCategory} (r : m ⟶ n) (x : Integration.Points m) :
    bary r.toOrderHom x.weights = (Integration.bary r x).weights :=
  Integration.bary_restrict r x

end GlobalResolutions.Poly
