import Hopf.FirstChange

/-!
# Slope derivative of the curvature numerator change

Vary both plane generators along affine lines. When the connection vanishes on the
original plane, only derivatives of the connection arguments survive in the pairing terms.
-/

noncomputable section

namespace Hopf.Ambient.Deformation

local instance slopeDerivativeGroup : NormedAddCommGroup MetricDerivative := inferInstance
local instance slopeDerivativeSpace : NormedSpace ℝ MetricDerivative := inferInstance

private theorem line_deriv (u a : E) :
    HasDerivAt (fun s : ℝ ↦ u + s • a) a 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add u

private theorem bilinear_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] E →L[ℝ] F) {x y : ℝ → E} {dx dy : E}
    (hx : HasDerivAt x dx 0) (hy : HasDerivAt y dy 0) :
    HasDerivAt (fun s ↦ T (x s) (y s)) (T dx (y 0) + T (x 0) dy) 0 :=
  (T.hasFDerivAt.comp_hasDerivAt 0 hx).clm_apply hy

private theorem hessianPart_deriv (H : MetricHessian) (u v a b : E)
    (hH : ∀ w d, Symmetric (H w d)) (hs : ∀ w d, H w d = H d w) :
    HasDerivAt (fun s : ℝ ↦ hessianPart H (u + s • a) (v + s • b))
      (2 * (lower (H u) v v a - lower (H v) u v a +
        (lower (H v) u u b - lower (H u) v u b))) 0 := by
  have entry (w x y z dw dx dy dz : E) :
      HasDerivAt (fun s : ℝ ↦ H (w + s • dw) (x + s • dx) (y + s • dy) (z + s • dz))
        (H dw x y z + H w dx y z + H w x dy z + H w x y dz) 0 := by
    have d := ((bilinear_deriv H (line_deriv w dw) (line_deriv x dx)).clm_apply
      (line_deriv y dy)).clm_apply (line_deriv z dz)
    simpa only [zero_smul, add_zero, add_apply] using d
  apply (((((entry u v v u a b b a).add (entry v u u v b a a b)).sub
    (entry u u v v a a b b)).sub (entry v v u u b b a a)).div_const 2).congr_deriv
  have hlast (w d x y : E) : H w d x y = H w d y x := hH w d x y
  simp only [lower_apply, hs, hlast]
  ring

/-- If the final argument vanishes, only its derivative contributes to the lowered symbol. -/
private theorem lower_deriv_at_zero (K : MetricDerivative) {x y z : ℝ → E} {dx dy dz : E}
    (hx : HasDerivAt x dx 0) (hy : HasDerivAt y dy 0) (hz : HasDerivAt z dz 0) (h0 : z 0 = 0) :
    HasDerivAt (fun s ↦ lower K (x s) (y s) (z s)) (lower K (x 0) (y 0) dz) 0 := by
  have entry {f g h : ℝ → E} {df dg dh : E} (hf : HasDerivAt f df 0)
      (hg : HasDerivAt g dg 0) (hh : HasDerivAt h dh 0) :
      HasDerivAt (fun s ↦ K (f s) (g s) (h s))
        (K df (g 0) (h 0) + K (f 0) dg (h 0) + K (f 0) (g 0) dh) 0 := by
    simpa only [add_apply] using (bilinear_deriv K hf hg).clm_apply hh
  simp only [lower_apply]
  apply ((((entry hx hy hz).add (entry hy hx hz)).sub (entry hz hx hy)).div_const 2).congr_deriv
  simp [h0]

private theorem pairingChange_deriv (B : Form) (K : MetricDerivative) (R : Connection)
    {u v x y : ℝ → E} {du dv dx dy : E} (hu : HasDerivAt u du 0) (hv : HasDerivAt v dv 0)
    (hx : HasDerivAt x dx 0) (hy : HasDerivAt y dy 0)
    (huv : R (u 0) (v 0) = 0) (hxy : R (x 0) (y 0) = 0) :
    HasDerivAt (fun s ↦ pairingChange B K R R (u s) (v s) (x s) (y s))
      (lower K (u 0) (v 0) (R dx (y 0) + R (x 0) dy) +
        lower K (x 0) (y 0) (R du (v 0) + R (u 0) dv)) 0 := by
  have d₁ := bilinear_deriv R hu hv
  have d₂ := bilinear_deriv R hx hy
  have dB := bilinear_deriv B d₂ d₁
  apply (((lower_deriv_at_zero K hu hv d₂ hxy).add
    (lower_deriv_at_zero K hx hy d₁ huv)).sub dB).congr_deriv
  simp [huv, hxy]

/-- First slope variation of the numerator change when the connection vanishes on the plane. -/
theorem numeratorChange_deriv (B : Form) (K : MetricDerivative) (H : MetricHessian)
    (R : Connection) (u v a b : E)
    (hK : ∀ w, Symmetric (K w)) (hH : ∀ w d, Symmetric (H w d))
    (hs : ∀ w d, H w d = H d w) (hr : ∀ w d, R w d = R d w)
    (hu : R u u = 0) (hv : R v v = 0) (hm : R u v = 0) :
    HasDerivAt (fun s : ℝ ↦ numeratorChange B K H R R (u + s • a) (v + s • b))
      (2 * (alternating K H R u v a + alternating K H R v u b)) 0 := by
  have du := line_deriv u a
  have dv := line_deriv v b
  have cross := pairingChange_deriv B K R du dv du dv (by simpa using hm) (by simpa using hm)
  have diag := pairingChange_deriv B K R du du dv dv (by simpa using hu) (by simpa using hv)
  apply (((hessianPart_deriv H u v a b hH hs).add cross).sub diag).congr_deriv
  have hlow : lower K v u = lower K u v := by
    apply ContinuousLinearMap.ext
    intro w
    rw [lower_apply, lower_apply, hK w v u, add_comm (K v u w)]
  simp only [alternating, zero_smul, add_zero, map_add, hlow, hr a v, hr a u, hr b v]
  ring

end Hopf.Ambient.Deformation
