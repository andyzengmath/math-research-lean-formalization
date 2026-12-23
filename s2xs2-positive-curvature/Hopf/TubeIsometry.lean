import Hopf.TubeBasic

/-!
# Fiber derivatives under linear isometries
-/

open scoped ContDiff

namespace Hopf.Tube

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {f : W → ℝ} {r b : ℝ}

/-- The Hessian pulls back in both vector arguments under a linear isometry. -/
theorem hess_isometry (e : V ≃ₗᵢ[ℝ] W) {x : V} (hd : ContDiffAt ℝ ∞ f (e x))
    (u v : V) : hess (fun y ↦ f (e y)) x u v = hess f (e x) (e u) (e v) := by
  let E := e.toContinuousLinearEquiv
  let L : Dual W →L[ℝ] Dual V := ContinuousLinearMap.precomp ℝ E.toContinuousLinearMap
  have hgrad : fderiv ℝ (fun y ↦ f (e y)) = L ∘ fderiv ℝ f ∘ e := by
    funext y
    exact E.comp_right_fderiv
  have hD : HasFDerivAt (fderiv ℝ f) (hess f (e x)) (e x) :=
    ((hd.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  unfold hess
  rw [hgrad, (L.hasFDerivAt.comp x (hD.comp x E.hasFDerivAt)).fderiv]
  rfl

theorem strongBall_isometry (e : V ≃ₗᵢ[ℝ] W) (h : StrongBall r b f) :
    StrongBall r b (fun v ↦ f (e v)) := by
  intro x hx
  obtain ⟨hd, hb⟩ := h (e x) (by simpa using hx)
  refine ⟨hd.comp x e.contDiff.contDiffAt, fun v ↦ ?_⟩
  rw [hess_isometry e hd]
  simpa using hb (e v)

theorem rootIn_isometry (e : V ≃ₗᵢ[ℝ] W) {w : W} (h : RootIn r f w) :
    RootIn r (fun v ↦ f (e v)) (e.symm w) := by
  refine ⟨by simpa using h.1, ?_⟩
  change fderiv ℝ (f ∘ e.toContinuousLinearEquiv) (e.symm w) = 0
  rw [e.toContinuousLinearEquiv.comp_right_fderiv]
  simp [h.2]

theorem posHess_isometry (e : V ≃ₗᵢ[ℝ] W) (hd : ContDiffAt ℝ ∞ f 0) (h : PosHess f 0) :
    PosHess (fun v ↦ f (e v)) 0 := by
  intro v hv
  rw [hess_isometry e (by simpa using hd)]
  simpa using h (e v) (by simpa using hv)

end Hopf.Tube
