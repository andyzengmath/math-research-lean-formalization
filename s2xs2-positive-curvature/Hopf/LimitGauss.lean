import Hopf.LimitExponential
import Hopf.LimitVariation

/-!
# Constant speed and the Gauss lemma
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

variable {t : ℝ} {p u v : E}

theorem shoot_velocity (ht : 0 ≤ t) (hp : unitSphereProduct p)
    (hu : tangentAt p u) (s : ℝ) :
    let w := primal t p u
    HasDerivAt (fun a : ℝ ↦ shoot t p (a • u))
      (downMap t (shoot t p (s • u)) (flow t p w s w)) s := by
  dsimp only
  simp_rw [shoot_tangent ht hu]
  rw [downMap_apply, flow_moment]
  exact flow_position t hp (primal_tangent ht hu) _

theorem shoot_speed (ht : 0 ≤ t) (hp : unitSphereProduct p)
    (hu : tangentAt p u) (s : ℝ) :
    let c := fun a : ℝ ↦ shoot t p (a • u)
    metric t (c s) (deriv c s) (deriv c s) = metric t p u u := by
  let w := primal t p u
  dsimp only
  rw [(shoot_velocity ht hp hu s).deriv, metric_down ht, shoot_tangent ht hu, dot6_comm,
    downMap_pair, flow_moment, flow_inner]
  have h := downMap_pair t p w w
  rw [show downMap t p w = u from down_primal ht _ _, dot6_comm] at h
  exact h.symm

theorem shoot_radial (ht : 0 ≤ t) (hp : unitSphereProduct p) (hu : tangentAt p u) :
    let w := primal t p u
    fderiv ℝ (shoot t p) u u = downMap t (shoot t p u) (flow t p w 1 w) := by
  have hs : ContDiffAt ℝ ∞ (shoot t p) u :=
    shoot_smooth ht contDiffAt_const contDiffAt_id
  have h : HasDerivAt (fun a : ℝ ↦ a • u) u 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const u
  have d : HasDerivAt (fun a : ℝ ↦ shoot t p (a • u)) (fderiv ℝ (shoot t p) u u) 1 :=
    (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 1 h (by simp)
  simpa only [one_smul] using d.unique (shoot_velocity ht hp hu 1)

/-- The normal coordinates satisfy the Gauss lemma for the actual metric. -/
theorem shoot_gauss (ht : 0 ≤ t) (hp : unitSphereProduct p)
    (hu : tangentAt p u) (hv : tangentAt p v) :
    metric t (shoot t p u) (fderiv ℝ (shoot t p) u u) (fderiv ℝ (shoot t p) u v) =
      metric t p u v := by
  let w (a : ℝ) := primal t p (u + a • v)
  let X (a s : ℝ) := flow t p (w a) s p
  let W (a s : ℝ) := flow t p (w a) s (w a)
  let b (a : ℝ) := t • orbitAdj p (w a)
  have hw : ContDiff ℝ ∞ w := (primal t p).contDiff.comp (by fun_prop)
  have htang (a : ℝ) : tangentAt p (w a) := by
    have e (x y z : Vec) : dot x (y + a • z) = dot x y + a * dot x z := by
      change dot x (add3 y (scale3 a z)) = _
      rw [dot_add_right, dot_scale_right]
    apply primal_tangent ht
    exact ⟨by simp only [Prod.fst_add, Prod.smul_fst, e, hu.1, hv.1, mul_zero, add_zero],
      by simp only [Prod.snd_add, Prod.smul_snd, e, hu.2, hv.2, mul_zero, add_zero]⟩
  have hX : ContDiff ℝ ∞ (Function.uncurry X) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ flow_smooth t contDiffAt_const
      (hw.comp contDiff_fst).contDiffAt contDiffAt_snd contDiffAt_const
  have hW (s : ℝ) : DifferentiableAt ℝ (fun a ↦ W a s) 0 :=
    (flow_smooth t contDiffAt_const hw.contDiffAt contDiffAt_const
      hw.contDiffAt).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ b 0 :=
    ((contDiffAt_const (c := t)).smul
      (smooth_moment contDiffAt_const hw.contDiffAt)).differentiableAt (by simp)
  have h := radial_pairing X W b p u v hX hW hb (fun _ ↦ flow_zero _ _ _ _)
    (fun _ _ ↦ flow_unit _ _ _ _ hp)
    (fun a ↦ by simpa only [W,flow_zero,b,w,downMap_apply] using down_primal ht p (u + a • v))
    (fun a ↦ flow_position _ hp (htang a)) (flow_acceleration _ _ _ (htang 0))
    (fun a s ↦ by simp only [W, flow_zero,flow_inner])
    (fun s ↦ by simp only [X,W,flow_zero,flow_moment])
  have hf : ContDiffAt ℝ ∞ (shoot t p) u :=
    shoot_smooth ht contDiffAt_const contDiffAt_id
  have hl : HasDerivAt (fun a : ℝ ↦ u + a • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add u
  have d : HasDerivAt (fun a ↦ X a 1) (fderiv ℝ (shoot t p) u v) 0 := by
    have e (a : ℝ) : X a 1 = shoot t p (u + a • v) := by
      simp only [X, shoot, radial_zero (htang a), add_zero, w]
    simp_rw [e]
    exact (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  rw [shoot_radial ht hp hu, metric_down ht]
  rw [d.deriv] at h
  simpa only [W, flow_zero, w, zero_smul, add_zero, metric_apply] using h

end Hopf.Ambient.Cheeger.Parametric.Comparison
