import Hopf.ProfileData
import Hopf.CheegerQuotient

/-!
# Angular velocities at a common-axis plane
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Cheeger.Parametric

private theorem dot_rate_const {f g : ℝ → Vec} {u v : Vec} {r : ℝ}
    (hf : HasDerivAt f u 0) (hg : HasDerivAt g v 0)
    (h : (fun s ↦ dot (f s) (g s)) =ᶠ[𝓝 0] fun _ ↦ r) :
    dot u (g 0) + dot (f 0) v = 0 :=
  (derivDot hf hg).unique ((hasDerivAt_const 0 r).congr_of_eventuallyEq h)

private theorem basisRate_dot_fst {z : Frame ℝ} {m : Vec}
    (hu : aligned m z.u) (hv : aligned m z.v) (b : Four) :
    dot m ((basisRate z b).2.1.1) = 0 := by
  change dot m (add3 (scale3 b.1 z.u.1) (scale3 b.2.1 z.v.1)) = 0
  rw [dot_add_right, dot_scale_right, dot_scale_right, hu.1, hv.1]
  simp

private theorem origin_dot_fst (z : Anchor) (w : Vec) :
    dot w (origin z).2.1.1 = -dot (cross z.2 z.1.1) w := by
  have hu : (origin z).2.1.1 = scale3 (-1) (cross z.2 z.1.1) := by
    simp [origin, Slope.dColumn, torusVector, axial, scale3]
  rw [hu, dot_scale_right, dot_comm w, neg_one_mul]

/-- An angular velocity which changes only the ordered basis has zero anchor derivative. -/
theorem anchor_immersion {c : ℝ → Anchor} (hc : ContDiffAt ℝ ∞ c 0)
    (h : ∀ᶠ s in 𝓝 0, c s ∈ anchors) (b : Four)
    (hb : deriv (origin ∘ c) 0 = basisRate (center (c 0) h.self_of_nhds) b) :
    deriv c 0 = 0 := by
  have hz := h.self_of_nhds
  let z := center (c 0) hz
  let m := (c 0).2
  let x := (c 0).1.1
  let dm := (deriv c 0).2
  have dc := (hc.differentiableAt (by simp)).hasDerivAt
  have dO : HasDerivAt (origin ∘ c) (basisRate z b) 0 :=
    (((origin_smooth _).comp 0 hc).differentiableAt (by simp)).hasDerivAt.congr_deriv hb
  have dp : HasDerivAt (fun s ↦ (c s).1) (0 : E) 0 := derivFst dO
  refine Prod.ext ((derivFst dc).unique dp) ?_
  have dM : HasDerivAt (fun s ↦ (c s).2) dm 0 := derivSnd dc
  have huu := dot_rate_const dM dM (r := 1) (h.mono fun _ hs ↦ hs.2.1)
  change dot dm m + dot m dm = 0 at huu
  have hm : dot m dm = 0 := by
    rw [dot_comm dm m] at huu
    linarith only [huu]
  have hux := dot_rate_const dM (derivFst dp) (r := 0) (h.mono fun _ hs ↦ hs.2.2.1)
  change dot dm x + dot m 0 = 0 at hux
  have hx : dot x dm = 0 := by
    rwa [dot_comm dm x, show dot m 0 = 0 by simp [dot], add_zero] at hux
  let du := (basisRate z b).2.1.1
  have dU := derivFst (derivFst (derivSnd dO))
  have hal := center_aligned hz
  have hdu : dot m du = 0 := basisRate_dot_fst (z := z) (m := m) hal.1 hal.2 b
  have hu := dot_rate_const dM dU (r := 0)
    (h.mono fun s hs ↦ (center_aligned (z := c s) hs).1.1)
  change dot dm (origin (c 0)).2.1.1 + dot m du = 0 at hu
  have hcross : dot (cross m x) dm = 0 := by
    rwa [origin_dot_fst, hdu, add_zero, neg_eq_zero] at hu
  have he := orthogonal_expansion (m := m) (x := x) (w := dm) hz.2.1 hz.1.1 hz.2.2.1 hm
  change dm = 0
  simpa only [hx, hcross, zero_smul, add_zero] using he.symm

/-- An admissible anchor germ gives a velocity tangent to the common-axis frame locus. -/
theorem anchor_velocity {c : ℝ → Anchor} (hc : ContDiffAt ℝ ∞ c 0)
    (h : ∀ᶠ s in 𝓝 0, c s ∈ anchors) :
    deriv (origin ∘ c) 0 ∈ torusSpace (center (c 0) h.self_of_nhds) := by
  classical
  let y (s : ℝ) := if hs : c s ∈ anchors then center (c s) hs
    else center (c 0) h.self_of_nhds
  have he : (fun s ↦ columns (y s)) =ᶠ[𝓝 0] origin ∘ c := by
    filter_upwards [h] with s hs
    simpa only [y, dite_eq_left hs, Function.comp_apply] using center_columns hs
  apply (mem_torusSpace (center_flat h.self_of_nhds) _).mpr
  refine ⟨y, (columns_smooth_iff y).mp (((origin_smooth _).comp 0 hc).congr_of_eventuallyEq he),
    by simp [y, h.self_of_nhds], he.deriv_eq, ?_⟩
  intro s
  dsimp only [y]
  split <;> exact center_flat _

end Hopf.Ambient.Reduction
