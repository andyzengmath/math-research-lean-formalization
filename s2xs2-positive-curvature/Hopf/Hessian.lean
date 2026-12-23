import Hopf.Connection
import Hopf.Analysis

/-!
# Second derivatives from restrictions to an angular plane

Compute four entries of the ambient Fréchet Hessian by differentiating the corresponding
scalar components on affine lines. The last entry also sees a quadratic term on one axis.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient

private theorem component_line (H : E → Form) (hH : ContDiff ℝ ∞ H) (p d i j : E) (x : ℝ) :
    deriv (fun s : ℝ ↦ H (p + s • d) i j) x = fderiv ℝ H (p + x • d) d i j := by
  have line : HasDerivAt (fun s : ℝ ↦ p + s • d) d x := by
    simpa using ((hasDerivAt_id x).smul_const d).const_add p
  have h := (hH.differentiable (by simp) (p + x • d)).hasFDerivAt.comp_hasDerivAt x line
  simpa [Function.comp_def] using
    ((h.clm_apply (hasDerivAt_const x i)).clm_apply (hasDerivAt_const x j)).deriv

private theorem component_slope (H : E → Form) (hH : ContDiff ℝ ∞ H) (w d i j : E) :
    deriv (fun s : ℝ ↦ fderiv ℝ H (s • w) d i j) 0 =
      fderiv ℝ (fderiv ℝ H) 0 w d i j := by
  have dh := (hH.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have line : HasDerivAt (fun s : ℝ ↦ s • w) w 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  have h := (dh ((0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt 0 line
  have hd := h.clm_apply (hasDerivAt_const (0 : ℝ) d)
  simpa [Function.comp_def] using
    ((hd.clm_apply (hasDerivAt_const (0 : ℝ) i)).clm_apply (hasDerivAt_const (0 : ℝ) j)).deriv

/-- Read a Hessian component by taking two scalar derivatives on the corresponding plane. -/
theorem mixed_entry (H : E → Form) (hH : ContDiff ℝ ∞ H) (w d i j : E) :
    fderiv ℝ (fderiv ℝ H) 0 w d i j =
      deriv (fun a : ℝ ↦ deriv (fun b : ℝ ↦ H (a • w + b • d) i j) 0) 0 := by
  simp only [component_line H hH, zero_smul, add_zero, component_slope H hH]

private theorem plane_entry (H K : E → Form) (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K)
    (w d i j : E) (h : ∀ a b : ℝ, K (a • w + b • d) i j = H (a • w + b • d) i j) :
    fderiv ℝ (fderiv ℝ K) 0 w d i j = fderiv ℝ (fderiv ℝ H) 0 w d i j := by
  have first (a : ℝ) : fderiv ℝ K (a • w) d i j = fderiv ℝ H (a • w) d i j := by
    have e := congrArg (fun f : ℝ → ℝ ↦ deriv f 0) (funext (h a))
    simpa only [component_line K hK, component_line H hH, zero_smul, add_zero] using e
  rw [← component_slope K hK, ← component_slope H hH, funext first]

theorem axis_entry (H : E → Form) (hH : ContDiff ℝ ∞ H) (w i j : E) :
    iteratedDeriv 2 (fun s : ℝ ↦ H (s • w) i j) 0 = fderiv ℝ (fderiv ℝ H) 0 w w i j := by
  have first (s : ℝ) : deriv (fun b : ℝ ↦ H (b • w) i j) s = fderiv ℝ H (s • w) w i j := by
    simpa using component_line H hH 0 w i j s
  rw [show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, funext first,
    component_slope H hH]

/-- Recover the four ambient Hessian entries from three components on the plane and one
component along the second axis. The quadratic discrepancy contributes twice its coefficient. -/
theorem relative_second (H K : E → Form) (u v : E) (hH : ContDiff ℝ ∞ H)
    (hK : ContDiff ℝ ∞ K)
    (hvu : ∀ a b : ℝ, K (a • u + b • v) v u = H (a • u + b • v) v u)
    (huv : ∀ a b : ℝ, K (a • u + b • v) u v = H (a • u + b • v) u v)
    (hvv : ∀ a b : ℝ, K (a • u + b • v) v v = H (a • u + b • v) v v)
    (F : ℝ → ℝ) (hF : ContDiffAt ℝ ∞ F 0)
    (huu : ∀ b : ℝ, K (b • v) u u = H (b • v) u u + b^2 * F b) :
    let D := fderiv ℝ (fderiv ℝ K) 0
    let D₀ := fderiv ℝ (fderiv ℝ H) 0
    D u v v u = D₀ u v v u ∧ D v u u v = D₀ v u u v ∧
    D u u v v = D₀ u u v v ∧ D v v u u = D₀ v v u u + 2 * F 0 := by
  refine ⟨plane_entry H K hH hK u v v u hvu, plane_entry H K hH hK v u u v ?_,
    plane_entry H K hH hK u u v v ?_, ?_⟩
  · intro a b
    simpa only [add_comm (a • v)] using huv b a
  · intro a b
    simpa only [zero_smul, add_zero, add_smul] using hvv (a + b) 0
  · rw [← axis_entry K hK, ← axis_entry H hH, funext huu]
    have hbase : ContDiffAt ℝ 2 (fun b : ℝ ↦ H (b • v) u u) 0 := by
      have hh := hH.of_le (show 2 ≤ ∞ by simp)
      fun_prop
    have hpow : ContDiffAt ℝ 2 (fun b : ℝ ↦ b^2) 0 := by fun_prop
    have hF₂ := hF.of_le (show 2 ≤ ∞ by simp)
    rw [iteratedDeriv_fun_add hbase (hpow.mul hF₂), iteratedDeriv_fun_mul hpow hF₂]
    simp [Finset.sum_range_succ]

end Hopf.Ambient
