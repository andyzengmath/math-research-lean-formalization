import Hopf.TubeIsometry
import Hopf.TubeDifferential

/-!
# Response and coefficient under normal coordinate changes
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Tube

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def response (f g : W → ℝ) : W :=
  -((hess f 0).inverse (fderiv ℝ g 0))

def coefficient (f g : W → ℝ) (c : ℝ) : ℝ :=
  c - 1 / 2 * fderiv ℝ g 0 ((hess f 0).inverse (fderiv ℝ g 0))

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {f : W → ℝ}

theorem response_isometry (e : V ≃ₗᵢ[ℝ] W) (hf : ContDiffAt ℝ ∞ f 0)
    (hp : PosHess f 0) (g : W → ℝ) :
    response (fun v ↦ f (e v)) (fun v ↦ g (e v)) = e.symm (response f g) := by
  unfold response
  rw [map_neg, neg_inj, (posHess_isometry e hf hp).invertible.inverse_apply_eq]
  ext v
  rw [hess_isometry e (by simpa using hf)]
  change fderiv ℝ (g ∘ e.toContinuousLinearEquiv) 0 v = _
  rw [e.toContinuousLinearEquiv.comp_right_fderiv]
  simp [hp.invertible.self_apply_inverse]

theorem coefficient_hessian (hp : PosHess f 0) (g : W → ℝ) (c : ℝ) :
    c - (1 / 2 : ℝ) * hess f 0 (response f g) (response f g) = coefficient f g c := by
  simp [response, coefficient, hp.invertible.self_apply_inverse]

theorem coefficient_isometry (e : V ≃ₗᵢ[ℝ] W) (hf : ContDiffAt ℝ ∞ f 0)
    (hp : PosHess f 0) (g : W → ℝ) (c : ℝ) :
    coefficient (fun v ↦ f (e v)) (fun v ↦ g (e v)) c = coefficient f g c := by
  rw [← coefficient_hessian (posHess_isometry e hf hp), ← coefficient_hessian hp,
    response_isometry e hf hp, hess_isometry e (by simpa using hf)]
  simp

end Hopf.Tube
