import Hopf.ProfileMinimum
import Hopf.CriticalCurves

/-! # Quadratic coefficients along curves in space and time -/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Deformation

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : V × ℝ → ℝ}

/-- First time derivative on the time-zero slice. -/
def timeSlope (F : V × ℝ → ℝ) (w : V) : ℝ := deriv (fun t ↦ F (w,t)) 0

private theorem partial_time {w : V} (h : DifferentiableAt ℝ F (w,0)) :
    timeSlope F w = fderiv ℝ F (w,0) (0,1) := by
  have hd : HasDerivAt (fun t : ℝ ↦ (w,t)) (0,1) 0 :=
    (hasDerivAt_const (0 : ℝ) w).prodMk (hasDerivAt_id' (0 : ℝ))
  exact (h.hasFDerivAt.comp_hasDerivAt 0 hd).deriv

private theorem timeSlope_deriv (h : ContDiffAt ℝ ∞ F 0) :
    HasFDerivAt (timeSlope F)
      (((ContinuousLinearMap.apply ℝ ℝ ((0,1) : V × ℝ)).comp
        (Tube.hess F 0)).comp (ContinuousLinearMap.inl ℝ V ℝ)) 0 := by
  have hD := (h.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasFDerivAt
  have evt : ∀ᶠ w : V in 𝓝 0, DifferentiableAt ℝ F (w,0) := by
    have hc : ContinuousAt (fun w : V ↦ (w,(0 : ℝ))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    exact hc.eventually ((h.of_le (m := 1) (by simp)).eventually (by simp)
      |>.mono fun _ hw ↦ hw.differentiableAt_one)
  apply HasFDerivAt.congr_of_eventuallyEq _ (evt.mono fun _ hw ↦ partial_time hw)
  exact (((ContinuousLinearMap.apply ℝ ℝ ((0,1) : V × ℝ)).hasFDerivAt.comp 0 hD).comp
    (f := fun w : V ↦ (w,0)) 0 (hasFDerivAt_prodMk_left (0 : V) (0 : ℝ)))

theorem timeSlope_differentiable (h : ContDiffAt ℝ ∞ F 0) :
    DifferentiableAt ℝ (timeSlope F) 0 := (timeSlope_deriv h).differentiableAt

private theorem joint_critical (h : ContDiffAt ℝ ∞ F 0)
    (hx : fderiv ℝ (fun w : V ↦ F (w,0)) 0 = 0) (ht : timeSlope F 0 = 0) :
    fderiv ℝ F 0 = 0 := by
  have hd := (h.differentiableAt (by simp)).hasFDerivAt
  have hor := (hd.comp (g := F) (f := fun w : V ↦ (w,0)) 0
    (hasFDerivAt_prodMk_left (0 : V) (0 : ℝ))).fderiv
  change fderiv ℝ (fun w : V ↦ F (w,0)) 0 = _ at hor
  rw [hx] at hor
  rw [partial_time (h.differentiableAt (by simp))] at ht
  change fderiv ℝ F 0 (0,1) = 0 at ht
  apply ContinuousLinearMap.ext
  intro p
  have sp : p = (p.1,0) + p.2 • ((0,1) : V × ℝ) := by simp
  have hz := DFunLike.congr_fun hor p.1
  change 0 = fderiv ℝ F 0 (p.1,0) at hz
  rw [sp,map_add,map_smul,← hz,ht,smul_zero,zero_add]
  rfl

/-- At a flat center the quadratic coefficient consists of the spatial Hessian,
the space derivative of the time slope and the pure time coefficient. -/
theorem curve_velocityValue (h : ContDiffAt ℝ ∞ F 0)
    (hx : fderiv ℝ (fun w : V ↦ F (w,0)) 0 = 0) (ht : timeSlope F 0 = 0)
    {c : ℝ → V} (hc : ContDiffAt ℝ ∞ c 0) (hz : c 0 = 0) :
    deriv (deriv (fun t ↦ F (c t,t))) 0 / 2 =
      velocityValue (fun w : V ↦ F (w,0)) (timeSlope F)
        (deriv (deriv (fun t ↦ F (0,t))) 0 / 2) (deriv c 0) := by
  let H := Tube.hess F 0
  let v := deriv c 0
  let e : V × ℝ := (0,1)
  let a : V × ℝ := (v,0)
  have crit := joint_critical h hx ht
  have ds : HasDerivAt (fun t ↦ (c t,t)) (v,1) 0 :=
    (hc.differentiableAt (by simp)).hasDerivAt.prodMk (hasDerivAt_id' (0 : ℝ))
  have d := critical_curve_second h crit (hc.prodMk contDiffAt_id) (by simp [hz])
  simp only [id_eq,ds.deriv] at d
  have dt : HasDerivAt (fun t : ℝ ↦ ((0 : V),t)) e 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : V)).prodMk (hasDerivAt_id' (0 : ℝ))
  have d' := critical_curve_second h crit
    (contDiffAt_const (c := (0 : V)) |>.prodMk contDiffAt_id) rfl
  simp only [id_eq,dt.deriv] at d'
  have hsp := Tube.hess_comp_of_critical (h.of_le (by simp)) crit
    (contDiffAt_id.prodMk (contDiffAt_const (c := (0 : ℝ)))) (p := (0 : V × ℝ)) rfl
  simp only [id_eq] at hsp
  have spa : Tube.hess (fun w : V ↦ F (w,0)) 0 v v = H a a := by
    change Tube.hess (F ∘ fun w : V ↦ (w,0)) 0 v v = _
    rw [hsp,(hasFDerivAt_prodMk_left (0 : V) (0 : ℝ)).fderiv]
    rfl
  have mix : fderiv ℝ (timeSlope F) 0 v = H a e := by
    rw [(timeSlope_deriv h).fderiv]
    rfl
  have sym : H e a = H a e := (h.isSymmSndFDerivAt (by simp)).eq e a
  change deriv (deriv (fun t ↦ F (c t,t))) 0 = H (v,1) (v,1) at d
  change deriv (deriv (fun t ↦ F (0,t))) 0 = H e e at d'
  have split : (v,(1 : ℝ)) = a + e := by simp [a,e]
  rw [d,d',velocityValue,spa,mix,split,map_add]
  simp only [_root_.add_apply,map_add,sym]
  ring

end Hopf.Ambient.Reduction.Auxiliary
