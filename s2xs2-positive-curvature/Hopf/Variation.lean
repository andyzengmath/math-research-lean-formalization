import Hopf.RealMetric
import Hopf.Torus
import Hopf.Koszul
import Hopf.Analysis

/-!
# First normal derivatives on the equatorial torus

Factor the linear perturbation (6.2) into its two heights and differentiate it
on the full ambient space. At zero height the product rule evaluates the
coefficient fields at the base point.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient

/-- The linear perturbation in the metric, with its prescribed lowered rotation field. -/
def pTensor (t : ℝ) (p u v : E) : ℝ := pTerm t p (lowerL t p) u v

/-- Coefficient of one height in the angular tensor. The three scalar arguments are
the corresponding entries of four times the correction. -/
private def normalCoeff (t : ℝ) (p u v n : E) (a b c : ℝ) : ℝ :=
  -2 * ((2 * lowerL t p (Eu p) n + t^2 / 4 * a) * lam p u * lam p v +
    (lowerL t p (Ev p) n + t^2 / 4 * b) * symProd (lam p) (rhoY eC p) u v +
    (t^2 / 4 * c) * rhoY eC p u * rhoY eC p v)

private def coeffS (t : ℝ) (p u v : E) : ℝ :=
  normalCoeff t p u v (Ns p) (correction p).xs.v (correction p).ys.v (correction p).zs.v

private def coeffT (t : ℝ) (p u v : E) : ℝ :=
  normalCoeff t p u v (Nt p) (correction p).xt.v (correction p).yt.v (correction p).zt.v

private theorem pTensor_eq_height (t : ℝ) (p u v : E) :
    pTensor t p u v = height p (coeffS t p u v) (coeffT t p u v) := by
  simp only [pTensor, pTerm, duu, duv, dvv, height, coeffS, coeffT, normalCoeff]
  ring

private theorem smooth_normalCoeff (t : ℝ) {p : E} (hd : denominator p ≠ 0)
    {U V N : E → E} (hU : ContDiffAt ℝ ∞ U p) (hV : ContDiffAt ℝ ∞ V p)
    (hN : ContDiffAt ℝ ∞ N p) {a b c : E → ℝ} (ha : ContDiffAt ℝ ∞ a p)
    (hb : ContDiffAt ℝ ∞ b p) (hc : ContDiffAt ℝ ∞ c p) :
    ContDiffAt ℝ ∞ (fun y ↦ normalCoeff t y (U y) (V y) (N y) (a y) (b y) (c y)) p := by
  obtain ⟨hu, hv, _⟩ := koszul_fields_smooth p
  unfold normalCoeff symProd lam rhoY
  fun_prop (disch := assumption)

private theorem fderiv_height_zero {p : E} (hs : zs p = 0) (ht : zt p = 0)
    {a b : E → ℝ} (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (w : E) :
    fderiv ℝ (fun y ↦ height y (a y) (b y)) p w = height w (a p) (b p) := by
  have zs_eq : (zs : E → ℝ) = fun y ↦ y.1.2.2 := by funext y; simp [zs, eC, dot]
  have zt_eq : (zt : E → ℝ) = fun y ↦ y.2.2.2 := by funext y; simp [zt, eC, dot]
  have h₁ := (hasFDerivAt_id (𝕜 := ℝ) p).fst.snd.snd
  have h₂ := (hasFDerivAt_id (𝕜 := ℝ) p).snd.snd.snd
  simp only [height, zs_eq, zt_eq] at hs ht ⊢
  have h := (h₁.mul ha.hasFDerivAt).add (h₂.mul hb.hasFDerivAt)
  exact (congrArg (fun A : E →L[ℝ] ℝ ↦ A w) h.fderiv).trans (by simp [hs, ht, mul_comm])

private theorem fderiv_pTensor_height (t : ℝ) (p w : E) (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) {U V : E → E}
    (hU : ContDiffAt ℝ ∞ U p) (hV : ContDiffAt ℝ ∞ V p) :
    fderiv ℝ (fun y ↦ pTensor t y (U y) (V y)) p w =
      height w (coeffS t p (U p) (V p)) (coeffT t p (U p) (V p)) := by
  simp only [pTensor_eq_height]
  apply fderiv_height_zero hs ht
  all_goals
    apply ContDiffAt.differentiableAt (n := ∞) _ (by simp)
  · apply smooth_normalCoeff t (denominator_pos p hp).ne' hU hV (koszul_fields_smooth p).2.2.1
    all_goals
      simp only [correction, Rotation.fourW, Rotation.constant, Rotation.jet_mul,
        Rotation.jet_add, Rotation.jet_neg, Rotation.jet_sub, Rotation.jet_num]
      fun_prop
  · apply smooth_normalCoeff t (denominator_pos p hp).ne' hU hV (koszul_fields_smooth p).2.2.2.1
    all_goals
      simp only [correction, Rotation.fourW, Rotation.constant, Rotation.jet_mul,
        Rotation.jet_add, Rotation.jet_neg, Rotation.jet_sub, Rotation.jet_num]
      fun_prop

/-- Along the zero set, differentiating the two vector arguments contributes zero. -/
theorem pTensor_moving (t : ℝ) {p : E} (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) {U V : E → E}
    (hU : ContDiffAt ℝ ∞ U p) (hV : ContDiffAt ℝ ∞ V p) (w : E) :
    fderiv ℝ (fun y ↦ pTensor t y (U y) (V y)) p w =
      fderiv ℝ (fun y ↦ pTensor t y (U p) (V p)) p w := by
  rw [fderiv_pTensor_height t p w hp hs ht hU hV,
    fderiv_pTensor_height t p w hp hs ht contDiffAt_const contDiffAt_const]

/-- The linear perturbation has zero derivative along the torus. -/
theorem pTensor_equator_tangent (t : ℝ) {p w : E} (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) (hws : zs w = 0) (hwt : zt w = 0) (u v : E) :
    fderiv ℝ (fun y ↦ pTensor t y u v) p w = 0 := by
  rw [fderiv_pTensor_height t p w hp hs ht contDiffAt_const contDiffAt_const]
  simp [height, hws, hwt]

private theorem angular_covectors (p : E) (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) :
    lam p (Eu p) = 1 ∧ lam p (Ev p) = 0 ∧ rhoY eC p (Eu p) = 0 ∧ rhoY eC p (Ev p) = 1 := by
  obtain ⟨hx, hy⟩ := hp
  simp [zs, zt, eC, dot] at hs ht
  simp [dot, hs, ht] at hx hy
  simp [lam, rhoY, Eu, Ev, zero3, cross, eC, dot]
  simpa only [add_comm] using And.intro hx hy

/-- Ambient first derivative of the angular uu entry of the linear perturbation. -/
theorem fderiv_pTensor_uu (t : ℝ) (p w : E) (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) :
    fderiv ℝ (fun y ↦ pTensor t y (Eu y) (Eu y)) p w =
      -2 * (2 * height w (lowerL t p (Eu p) (Ns p)) (lowerL t p (Eu p) (Nt p)) +
        t^2 / 4 * height w (correction p).xs.v (correction p).xt.v) := by
  obtain ⟨hu, _, hmix, _⟩ := angular_covectors p hp hs ht
  have h := (koszul_fields_smooth p).1
  rw [fderiv_pTensor_height t p w hp hs ht h h]
  simp only [height, coeffS, coeffT, normalCoeff, symProd, hu, hmix, mul_zero,
    mul_one, add_zero]
  ring

/-- Ambient first derivative of the angular uv entry of the linear perturbation. -/
theorem fderiv_pTensor_uv (t : ℝ) (p w : E) (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) :
    fderiv ℝ (fun y ↦ pTensor t y (Eu y) (Ev y)) p w =
      -2 * (height w (lowerL t p (Ev p) (Ns p)) (lowerL t p (Ev p) (Nt p)) +
        t^2 / 4 * height w (correction p).ys.v (correction p).yt.v) := by
  obtain ⟨hu, huv, hvu, hv⟩ := angular_covectors p hp hs ht
  obtain ⟨hU, hV, _⟩ := koszul_fields_smooth p
  rw [fderiv_pTensor_height t p w hp hs ht hU hV]
  simp only [height, coeffS, coeffT, normalCoeff, symProd, hu, huv, hvu, hv, mul_zero,
    mul_one, add_zero, zero_add]
  ring

/-- Ambient first derivative of the angular vv entry of the linear perturbation. -/
theorem fderiv_pTensor_vv (t : ℝ) (p w : E) (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) :
    fderiv ℝ (fun y ↦ pTensor t y (Ev y) (Ev y)) p w =
      -2 * (t^2 / 4 * height w (correction p).zs.v (correction p).zt.v) := by
  obtain ⟨_, hmix, _, hv⟩ := angular_covectors p hp hs ht
  have h := (koszul_fields_smooth p).2.1
  rw [fderiv_pTensor_height t p w hp hs ht h h]
  simp only [height, coeffS, coeffT, normalCoeff, symProd, hmix, hv, mul_zero,
    mul_one, zero_add, add_zero]
  ring

/-- The derivative in the second parameter at zero, evaluated on any two ambient vectors. -/
theorem deriv_g_at_zero (t : ℝ) (p u v : E) :
    deriv (fun r ↦ g t r p u v) 0 = pTensor t p u v := by
  have h := ((hasDerivAt_const (0 : ℝ) (initial t p u v)).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const (pTensor t p u v))).fun_add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (qTerm t p u v))
  change deriv (fun r : ℝ ↦ initial t p u v + r * pTensor t p u v + r^2 * qTerm t p u v) 0 = _
  simpa using h.deriv

/-- Angular entries of the quadratic perturbation on the equatorial torus. -/
theorem qTerm_equator_entries (t : ℝ) (p : E) (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) :
    qTerm t p (Eu p) (Eu p) = initial t p (L p) (L p) - t^3 * (dot eA p.2)^2 ∧
    qTerm t p (Eu p) (Ev p) = 0 ∧ qTerm t p (Ev p) (Ev p) = 0 := by
  obtain ⟨hu, huv, _⟩ := angular_covectors p hp hs ht
  simp [qTerm, hu, huv]

end Hopf.Ambient
