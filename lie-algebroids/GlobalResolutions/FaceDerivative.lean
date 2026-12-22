module

public import GlobalResolutions.SimplexSupport
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section

/-!
# Exterior differentiation on affine faces

Each summand of the exterior derivative on tangent vectors differentiates
the value of the form on the remaining vectors along a line in the face.
-/

open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Poly

variable {ι : Type} [Fintype ι] {S : Finset ι} {p : ℕ}
  {η : (ι → ℝ) → (ι → ℝ) [⋀^Fin p]→L[ℝ] ℝ}

/-- Exterior differentiation preserves vanishing on a face. -/
theorem Vanishes.extDeriv (h : Vanishes S η) (hη : ContDiff ℝ ∞ η) :
    Vanishes S (extDeriv η) := by
  intro x hx v hv
  have hd := hη.differentiable (by simp) x
  rw [extDeriv_apply hd v]
  apply Finset.sum_eq_zero
  intro i _
  have hline : (fun s : ℝ => η (x + s • v i) (i.removeNth v)) = fun _ => 0 :=
    funext fun s => h _ (hx.add_smul (hv i) s) _ (fun j => hv (i.succAbove j))
  have heval := hd.continuousAlternatingMap_apply_const (i.removeNth v)
  rw [← heval.lineDeriv_eq_fderiv, lineDeriv, hline, deriv_const, smul_zero]

end GlobalResolutions.Poly
