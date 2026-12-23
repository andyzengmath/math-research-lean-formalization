import Hopf.CoeffLowerChart
import Hopf.CoeffPath
import Hopf.LimitAffine
import Hopf.LimitRadius

/-!
# First time derivative of the angular acceleration of a quadratic metric path
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Cheeger.Parametric Deformation Slope Surface

private theorem quadratic_rate {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (a b c : X) :
    HasDerivAt (fun t : ℝ ↦ a + t • b + t^2 • c) b 0 := by
  simpa [Pi.add_def] using
    ((hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id' (0 : ℝ)).smul_const b)).add
      ((hasDerivAt_pow 2 0).smul_const c)

private def loweredValue (A : E → Form) (p u v w : E) : ℝ :=
  A p (Deformation.acceleration p u v) w + lower (fderiv ℝ A p) u v w

private theorem loweredValue_path {g : Field} {P Q : E → Form} (h : QuadPath g P Q)
    {p : E} (hp : unitSphereProduct p) (hP : ContDiffAt ℝ ∞ P p) (hQ : ContDiffAt ℝ ∞ Q p)
    (u v w : E) (t : ℝ) :
    loweredValue (g t) p u v w = loweredValue half p u v w + t • loweredValue P p u v w +
      t^2 • loweredValue Q p u v w := by
  have hh : ContDiffAt ℝ ∞ half p := by
    rw [← h.path.regular.zero]
    exact (h.path.regular.smooth 0 p hp).comp p (contDiffAt_const.prodMk contDiffAt_id)
  have D := (((hh.differentiableAt (by simp)).hasFDerivAt).fun_add
    ((hP.differentiableAt (by simp)).hasFDerivAt.const_smul t)).fun_add
    ((hQ.differentiableAt (by simp)).hasFDerivAt.const_smul (t^2))
  simp only [Pi.smul_apply] at D
  have eq := funext (h.formula t)
  unfold loweredValue
  rw [eq, D.fderiv]
  simp only [lower_apply, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem rayAccel_smooth {g : Field} (h : Regular g) {z : Anchor} (hz : z ∈ anchors)
    (ha : Positive (chartOf g 0 z.1 0)) (v : Four) (i j : Param) :
    ContDiffAt ℝ ∞ (fun q ↦ rayAccel g z v q i j) 0 := by
  let H (q : Param) := chartOf g q.1 z.1
  have hj : ContDiffAt ℝ ∞ (Function.uncurry H) (0,0) :=
    h.joint contDiffAt_fst contDiffAt_const hz.1
  have hA : ContDiffAt ℝ ∞ (fun q ↦ H q 0) 0 :=
    h.smooth_chart contDiffAt_fst contDiffAt_const contDiffAt_const hz.1
  have hC : ContDiffAt ℝ ∞ (fun q ↦ fderiv ℝ (H q) 0) 0 :=
    hj.fderiv (g := fun _ ↦ (0 : E)) contDiffAt_const (by simp)
  have hG := smooth_christoffel hA hC ha.invertible
  have hU (k : Param) : ContDiffAt ℝ ∞ (fun q : Param ↦ graphColumn z v q.2 k) 0 :=
    contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_const)
  exact (hG.clm_apply (hU i)).clm_apply (hU j)

private theorem initial_along {g : Field} (h : Regular g) {z : Anchor} (hz : z ∈ anchors)
    (i j : Param) : gamma (chartOf g 0 z.1) 0 (along z i) (along z j) = 0 := by
  have h₀ := (h.initial_geodesic hz).2 (splitPair i) (splitPair j)
  simpa only [along, accel, dd_torusChart hz, d_torusChart hz, torusChart_zero hz, zero_add]
    using h₀

/-- Along the time axis, the angular acceleration starts at zero. Its lowered derivative
depends only on the linear coefficient of the ambient metric. -/
theorem QuadPath.time_lower {g : Field} {P Q : E → Form} (h : QuadPath g P Q)
    {z : Anchor} (hz : z ∈ anchors) (hP : ContDiffAt ℝ ∞ P z.1)
    (hQ : ContDiffAt ℝ ∞ Q z.1) (v : Four) (i j : Param) :
    let R := d eU (fun p ↦ rayAccel g z v p i j) 0
    tangentAt z.1 R ∧ ∀ w, tangentAt z.1 w →
      half z.1 R w = P z.1 (Deformation.acceleration z.1 (along z i) (along z j)) w +
        lower (fderiv ℝ P z.1) (along z i) (along z j) w := by
  let U := along z i
  let V := along z j
  let c (s : ℝ) := gamma (chartOf g s z.1) 0 U V
  let R := d eU (fun p ↦ rayAccel g z v p i j) 0
  obtain ⟨b,hb,hpos⟩ := h.path.regular.positive
  have pos : ∀ᶠ s in 𝓝 (0 : ℝ), Positive (chartOf g s z.1 0) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hb] with s hs
    exact hpos s (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs) _ hz.1
  have H := (rayAccel_smooth h.path.regular hz pos.self_of_nhds v i j).differentiableAt (by simp)
  have line : HasDerivAt (fun s : ℝ ↦ (s, (0 : ℝ))) eU 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ))
  have hc : HasDerivAt c R 0 := by
    have eq := H.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by rfl)
    simpa only [Function.comp_def, rayAccel, graphColumn_zero, c, R, d, U, V] using eq
  have h₀ : c 0 = 0 := initial_along h.path.regular hz i j
  have ht : ∀ᶠ s in 𝓝 (0 : ℝ), tangentAt z.1 (c s) :=
    pos.mono fun _ hs ↦ h.path.regular.gamma_tangent hz.1 hs U V
  have htan := Comparison.tangent_deriv hz.1 ht hc.differentiableAt
  rw [hc.deriv] at htan
  refine ⟨htan,?_⟩
  intro w hw
  have hm : HasDerivAt (fun s ↦ g s z.1) (P z.1) 0 := by
    simp_rw [h.formula]
    exact quadratic_rate ..
  have hL := (hm.clm_apply hc).clm_apply (hasDerivAt_const (0 : ℝ) w)
  have hR := quadratic_rate (loweredValue half z.1 U V w) (loweredValue P z.1 U V w)
    (loweredValue Q z.1 U V w)
  have hu : tangentAt z.1 U := Comparison.angular_tangent ..
  have hv : tangentAt z.1 V := Comparison.angular_tangent ..
  have eq : (fun s : ℝ ↦ g s z.1 (c s) w) =ᶠ[𝓝 0] fun t ↦
      loweredValue half z.1 U V w + t • loweredValue P z.1 U V w +
        t^2 • loweredValue Q z.1 U V w := by
    filter_upwards [pos] with s hs
    exact (h.path.regular.gamma_lower hz.1 hs hu hv hw).trans
      (loweredValue_path h hz.1 hP hQ U V w s)
  change half z.1 R w = loweredValue P z.1 U V w
  simpa only [h₀, h.path.regular.zero, map_zero, zero_apply, add_zero, zero_add, add_apply]
    using hL.unique (hR.congr_of_eventuallyEq eq)

end Hopf.Ambient.Reduction.Auxiliary
