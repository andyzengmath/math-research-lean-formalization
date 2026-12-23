import Hopf.ChartRegularity
import Hopf.Variation

/-!
# First derivative of the chart metric at the rotation axis

At the pair of rotation-axis vectors, the quadratic perturbation has zero first jet.
The linear perturbation vanishes on all vector pairs, so only its base-point derivative
contributes to the first jet of the pullback.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient

private theorem freeze_slots {a : E → E} {b : E → E × E} {F : E × (E × E) → ℝ} {x : E}
    (hF : DifferentiableAt ℝ F (a x, b x)) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (hz : ∀ s, F (a x, s) = 0) (w : E) :
    fderiv ℝ (fun y ↦ F (a y, b y)) x w =
      fderiv ℝ (fun y ↦ F (y, b x)) (a x) (fderiv ℝ a x w) := by
  let D := fderiv ℝ F (a x, b x)
  have hr := (hF.hasFDerivAt.comp (b x) (hasFDerivAt_prodMk_right (a x) (b x))).fderiv
  have hrw := congrArg (fun T : (E × E) →L[ℝ] ℝ ↦ T (fderiv ℝ b x w)) hr
  change fderiv ℝ (fun s ↦ F (a x, s)) (b x) (fderiv ℝ b x w) =
    D (0, fderiv ℝ b x w) at hrw
  simp [hz] at hrw
  change fderiv ℝ (F ∘ fun y ↦ (a y, b y)) x w =
    fderiv ℝ (F ∘ fun y ↦ (y, b x)) (a x) (fderiv ℝ a x w)
  rw [(hF.hasFDerivAt.comp x (ha.hasFDerivAt.prodMk hb.hasFDerivAt)).fderiv,
    (hF.hasFDerivAt.comp (a x) (hasFDerivAt_prodMk_left (a x) (b x))).fderiv]
  change D (fderiv ℝ a x w, fderiv ℝ b x w) = D (fderiv ℝ a x w, 0)
  rw [← add_zero (D (fderiv ℝ a x w, 0)), hrw, ← map_add]
  simp

private def qWeight (t : ℝ) (p : E) : ℝ :=
  initial t p (L p) (L p) - t^3 * (dot eA p.2)^2

private theorem qWeight_first (t : ℝ) (p : E) (hp : unitSphereProduct p)
    (hL : L p = 0) (hA : dot eA p.2 = 0) :
    qWeight t p = 0 ∧ HasFDerivAt (qWeight t) (0 : E →L[ℝ] ℝ) p := by
  have hz (y u : E) : initial t y u 0 = 0 := by
    rw [← g_initial, ← gForm_apply, map_zero]
  have hz' (y u : E) : initial t y 0 u = 0 := (initial_symm _ _ _ _).trans (hz y u)
  have hLs := (koszul_fields_smooth p).2.2.2.2
  have hlen := smooth_initial (t := fun _ : E ↦ t) contDiffAt_const contDiffAt_id hLs hLs
    (denominator_pos p hp).ne'
  have hlen' : fderiv ℝ (fun y ↦ initial t y (L y) (L y)) p = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    have h := dirAlong_initial t (fun _ ↦ w) L L p hp hLs hLs
    simpa [dirAlong, hL, dInitial, hz, hz'] using h
  have hd : HasFDerivAt (fun y ↦ initial t y (L y) (L y)) (0 : E →L[ℝ] ℝ) p :=
    hlen' ▸ (hlen.differentiableAt (by simp)).hasFDerivAt
  have hs : ContDiffAt ℝ ∞ (fun y : E ↦ dot eA y.2) p :=
    smooth_dot contDiffAt_const contDiffAt_snd
  have hs' := (hs.differentiableAt (by simp)).hasFDerivAt
  refine ⟨by simp [qWeight, hL, hA, hz], ?_⟩
  change HasFDerivAt (fun y ↦ initial t y (L y) (L y) - t^3 * (dot eA y.2)^2) _ p
  simpa [sq, hA] using hd.fun_sub ((hs'.mul hs').const_mul (t^3))

private theorem vanishing_mul {f g : E → ℝ} {x : E}
    (hf : HasFDerivAt f (0 : E →L[ℝ] ℝ) x) (h0 : f x = 0)
    (hg : DifferentiableAt ℝ g x) :
    HasFDerivAt (fun y ↦ f y * g y) (0 : E →L[ℝ] ℝ) x := by
  simpa [h0] using hf.fun_mul hg.hasFDerivAt

/-- The first derivative of the centered metric at the axis for arbitrary ambient directions. -/
theorem axis_first_shift (t r : ℝ) (w u v : E) :
    let p : E := (eB, eB)
    fderiv ℝ (chartMetric t r p) 0 w u v =
      fderiv ℝ (chartMetric t 0 p) 0 w u v +
        r * fderiv ℝ (fun y ↦ pTensor t y (proj p u) (proj p v)) p (proj p w) := by
  let p : E := (eB, eB)
  have hp : unitSphereProduct p := by norm_num [unitSphereProduct, p, eB, dot]
  have hs : zs p = 0 := by simp [zs, p, eC, eB, dot]
  have ht : zt p = 0 := by simp [zt, p, eC, eB, dot]
  have hL : L p = 0 := by ext <;> simp [p, L, orbit, eB, cross]
  have hA : dot eA p.2 = 0 := by simp [p, eA, eB, dot]
  let a := fun z : E ↦ chart p (proj p z)
  let V := fun z s : E ↦ velocity p z s
  have ha0 : a 0 = p := by simp [a]
  have hV0 (s : E) : V 0 s = proj p s := by simp [V, velocity, chart_fderiv_zero]
  have hc : ContDiffAt ℝ ∞ (chart p) ((proj p) 0) :=
    smooth_chart contDiffAt_const contDiffAt_id
  have ha := hc.differentiableAt (by simp) |>.hasFDerivAt.comp 0 (proj p).hasFDerivAt
  have hda : fderiv ℝ a 0 w = proj p w := by
    change fderiv ℝ (chart p ∘ proj p) 0 w = _
    rw [ha.fderiv]
    simp [chart_fderiv_zero]
  have hV (s : E) : ContDiffAt ℝ ∞ (fun z ↦ V z s) 0 :=
    smooth_velocity contDiffAt_const contDiffAt_id contDiffAt_const
  let P := fun z : E ↦ pTensor t (a z) (V z u) (V z v)
  have hden : denominator (a 0) ≠ 0 := ha0 ▸ (denominator_pos p hp).ne'
  have hP : ContDiffAt ℝ ∞ P 0 :=
    smooth_pTerm contDiffAt_const (smooth_chart contDiffAt_const (proj p).contDiff.contDiffAt)
      (hV u) (hV v) hden
  have hP' : fderiv ℝ P 0 w =
      fderiv ℝ (fun y ↦ pTensor t y (proj p u) (proj p v)) p (proj p w) := by
    let F := fun s : E × (E × E) ↦ pTensor t s.1 s.2.1 s.2.2
    have hF : ContDiffAt ℝ ∞ F (a 0, V 0 u, V 0 v) :=
      smooth_pTerm contDiffAt_const contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd hden
    have hslots (s : E × E) : F (a 0, s) = 0 := by
      change pTerm t (a 0) _ _ _ = 0
      rw [ha0]
      exact pTerm_eq_zero_of_heights _ _ _ hs ht _ _
    have h := freeze_slots (a := a) (b := fun z ↦ (V z u, V z v))
      (hF.differentiableAt (by simp)) ha.differentiableAt
      (((hV u).prodMk (hV v)).differentiableAt (by simp)) hslots w
    simpa only [F, ha0, hV0, hda] using h
  let Q := fun z : E ↦ qTerm t (a z) (V z u) (V z v)
  have hQ : HasFDerivAt Q (0 : E →L[ℝ] ℝ) 0 := by
    obtain ⟨h0, hd⟩ := qWeight_first t p hp hL hA
    rw [← ha0] at h0 hd
    have hwt : HasFDerivAt (fun z ↦ qWeight t (a z)) (0 : E →L[ℝ] ℝ) 0 := by
      simpa only [ContinuousLinearMap.zero_comp, Function.comp_def] using hd.comp 0 ha
    have hlam (s : E) : DifferentiableAt ℝ (fun z ↦ lam (a z) (V z s)) 0 := by
      apply ContDiffAt.differentiableAt (n := ∞) _ (by simp)
      exact smooth_dot (smooth_cross contDiffAt_const
        (smooth_chart contDiffAt_const (proj p).contDiff.contDiffAt).fst) (hV s).fst
    have hu := vanishing_mul hwt h0 (hlam u)
    exact vanishing_mul hu (show qWeight t (a 0) * lam (a 0) (V 0 u) = 0 by rw [h0, zero_mul])
      (hlam v)
  have hmetric (s : ℝ) : DifferentiableAt ℝ (chartMetric t s p) 0 :=
    (chartMetric_smooth t s hp).differentiable (by simp) _
  let M := fun z : E ↦ chartMetric t 0 p z u v
  have hM : DifferentiableAt ℝ M 0 :=
    ((hmetric 0).clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const v)
  have heq : (fun z ↦ chartMetric t r p z u v) =
      fun z ↦ M z + r * P z + r^2 * Q z := by
    funext z
    simp only [chartMetric_apply, M, P, Q, a, V, chartPair, g, deformed, pTensor]
    ring
  change fderiv ℝ (chartMetric t r p) 0 w u v = fderiv ℝ (chartMetric t 0 p) 0 w u v +
    r * fderiv ℝ (fun y ↦ pTensor t y (proj p u) (proj p v)) p (proj p w)
  rw [← form_derivative (hmetric r), ← form_derivative (hmetric 0), heq]
  have hlin := (hP.differentiableAt (by simp)).hasFDerivAt.const_mul r
  have h := (hM.hasFDerivAt.fun_add hlin).fun_add (hQ.const_mul (r^2))
  rw [h.fderiv]
  simp [M, hP']

end Hopf.Ambient
