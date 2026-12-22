module

public import GlobalResolutions.PolynomialVertex
public import GlobalResolutions.PolynomialDiagram
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

@[expose] public section

/-!
# Constant extension and evaluation on polynomial chains

Each vertex gives a retraction of constant extension. For the point simplex
the retraction is injective in degree zero and its source vanishes in every
other degree.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Poly

/-- Evaluation at a vertex as a map to the ground field in degree zero. -/
def vertex (n : ℕ) (i : Fin (n + 1)) :
    simplexForms.obj (op ⦋n⦌) ⟶ HomologicalComplex.tensorUnit (ModuleCat.{0} ℝ) (.down ℤ) :=
  formEval (cells.obj (op ⦋n⦌)) (vertexEval i (Finset.mem_univ i))

@[reassoc, simp] theorem unit_vertex (n : ℕ) (i : Fin (n + 1)) :
    unit ⦋n⦌ ≫ vertex n i = 𝟙 _ :=
  formUnit_eval (cells.obj (op ⦋n⦌)) (constantOne _) (constantOne_closed _)
    (vertexEval i (Finset.mem_univ i)) (vertexEval_one i _)

private theorem formEval_mono_f_zero (C : CochainComplex (ModuleCat.{0} ℝ) ℕ)
    (ev : C.X 0 →ₗ[ℝ] ℝ) (hinj : Function.Injective ev) : Mono ((formEval C ev).f 0) := by
  rw [formEval_f_zero]
  have : Mono (ModuleCat.ofHom ev) := (ModuleCat.mono_iff_injective _).mpr hinj
  infer_instance

instance unit_zero_iso : IsIso (unit ⦋0⦌) := by
  have mono : Mono (vertex 0 0) := by
    refine mono_of_mono_f _ fun d => ?_
    rcases lt_trichotomy d 0 with hd | rfl | hd
    · obtain ⟨p, rfl⟩ : ∃ p : ℕ, d = -((p + 1 : ℕ) : ℤ) := ⟨(-d - 1).toNat, by omega⟩
      have hz : IsZero ((cells.obj (op ⦋0⦌)).X (p + 1)) :=
        ModuleCat.isZero_iff_subsingleton.mpr (form_univ_fin_one p)
      exact (hz.of_iso (regradeXIso (cells.obj (op ⦋0⦌)) (p + 1))).mono _
    · exact formEval_mono_f_zero (cells.obj (op ⦋0⦌)) (vertexEval (0 : Fin 1) (Finset.mem_univ _))
        (vertexEval_univ_injective 0)
    · exact (isZero_regrade_X (cells.obj (op ⦋0⦌)) d hd).mono _
  exact IsIso.of_mono_retraction' ⟨vertex 0 0, unit_vertex 0 0⟩

end GlobalResolutions.Poly
