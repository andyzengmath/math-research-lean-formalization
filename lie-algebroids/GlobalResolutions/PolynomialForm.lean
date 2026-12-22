module

public import GlobalResolutions.PolynomialMap
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

@[expose] public section

/-!
# Polynomial differential forms in ambient barycentric coordinates

A polynomial field of alternating maps is a finite sum of polynomial
coefficients times constant alternating maps. We use the real exterior
derivative, with the alternating sum starting at sign +1.
-/

open ContinuousAlternatingMap
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Poly

/-- Real alternating fields of degree p on the full coordinate space. -/
abbrev FieldForm (ι : Type) [Fintype ι] (p : ℕ) :=
  (ι → ℝ) → (ι → ℝ) [⋀^Fin p]→L[ℝ] ℝ

/-- Polynomiality is imposed before passing to the affine face. -/
def polynomialForms (ι : Type) [Fintype ι] (p : ℕ) : Submodule ℝ (FieldForm ι p) where
  carrier := {α | IsPoly α}
  zero_mem' := IsPoly.const 0
  add_mem' hα hη := IsPoly.add hα hη
  smul_mem' a _ hα := IsPoly.const_smul hα a

abbrev Ambient (ι : Type) [Fintype ι] (p : ℕ) := ↥(polynomialForms ι p)

namespace Ambient

variable {ι κ : Type} [Fintype ι] [Fintype κ] {p : ℕ}

theorem poly (α : Ambient ι p) : IsPoly α.val := α.property

theorem smooth (α : Ambient ι p) : ContDiff ℝ ∞ α.val := (poly α).smooth

/-- Multiplication by a barycentric coordinate. -/
def weight (i : ι) (α : Ambient ι p) : Ambient ι p :=
  ⟨fun x => x i • α.val x, (poly α).coord i⟩

/-- Pull back along a linear map of coordinate spaces. -/
def pull (L : (ι → ℝ) →L[ℝ] (κ → ℝ)) (α : Ambient κ p) : Ambient ι p :=
  ⟨fun x => (α.val (L x)).compContinuousLinearMap L,
    ((poly α).comp_linear L.toLinearMap).map (compContinuousLinearMapₗ L)⟩

theorem pull_apply (L : (ι → ℝ) →L[ℝ] (κ → ℝ)) (α : Ambient κ p)
    (x : ι → ℝ) (v : Fin p → ι → ℝ) :
    (pull L α).val x v = α.val (L x) (L ∘ v) := rfl

/-- Exterior differentiation preserves polynomial coefficients. -/
def derivative (ι : Type) [Fintype ι] (p : ℕ) : Ambient ι p →ₗ[ℝ] Ambient ι (p + 1) where
  toFun α := ⟨extDeriv α.val,
    (poly α).fderiv.map (alternatizeUncurryFinCLM ℝ (ι → ℝ) ℝ).toLinearMap⟩
  map_add' α η := by
    apply Subtype.ext
    funext x
    exact extDeriv_add ((smooth α).differentiable (by simp) x)
      ((smooth η).differentiable (by simp) x)
  map_smul' a α := by
    apply Subtype.ext
    funext x
    exact extDeriv_smul a α.val

theorem derivative_val (α : Ambient ι p) :
    (derivative ι p α).val = extDeriv α.val := rfl

@[simp] theorem derivative_derivative (α : Ambient ι p) :
    derivative ι (p + 1) (derivative ι p α) = 0 := by
  apply Subtype.ext
  exact extDeriv_extDeriv (smooth α) (by simp)

theorem derivative_pull (L : (ι → ℝ) →L[ℝ] (κ → ℝ)) (α : Ambient κ p) :
    derivative ι p (pull L α) = pull L (derivative κ p α) := by
  apply Subtype.ext
  funext x
  have h := extDeriv_pullback (x := x) ((smooth α).differentiable (by simp) (L x))
    (L.contDiff.contDiffAt (n := ∞)) (by simp)
  simp only [ContinuousLinearMap.fderiv] at h
  exact h

/-- The constant scalar one, viewed as a zero-form. -/
def one (ι : Type) [Fintype ι] : Ambient ι 0 :=
  let e := constOfIsEmpty ℝ (ι → ℝ) (Fin 0) (1 : ℝ)
  ⟨fun _ => e, IsPoly.const e⟩

@[simp] theorem one_apply (x : ι → ℝ) (v : Fin 0 → ι → ℝ) : (one ι).val x v = 1 := rfl

@[simp] theorem derivative_one (ι : Type) [Fintype ι] : derivative ι 0 (one ι) = 0 := by
  apply Subtype.ext
  funext x
  simp [derivative_val, extDeriv, one, ← alternatizeUncurryFinCLM_apply]

end Ambient

end GlobalResolutions.Poly
