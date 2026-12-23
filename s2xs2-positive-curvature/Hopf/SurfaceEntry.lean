import Hopf.SurfaceChain
import Hopf.Riemann

/-!
# Derivatives of the induced metric in linear coordinates
-/

noncomputable section
open Filter
open scoped ContDiff Topology
namespace Hopf.Ambient.Surface

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

def entry (A : X → Form) (P : X → E) (i j : X) (x : X) :=
  A x (d i P x) (d j P x)

theorem d_pair {A : X → Form} {U V : X → E}
    (ha : DifferentiableAt ℝ A x) (hu : DifferentiableAt ℝ U x)
    (hv : DifferentiableAt ℝ V x) (a : X) :
    d a (fun y ↦ A y (U y) (V y)) x =
      d a A x (U x) (V x) + A x (d a U x) (V x) + A x (U x) (d a V x) := by
  have h := (ha.hasFDerivAt.clm_apply hu.hasFDerivAt).clm_apply hv.hasFDerivAt
  simp only [d, h.fderiv, add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply]
  ring

theorem d2_entry {A : X → Form} {P : X → E}
    (ha : ContDiffAt ℝ ∞ A x) (hp : ContDiffAt ℝ ∞ P x) (a b i j : X) :
    d a (d b (entry A P i j)) x =
      d a (d b A) x (d i P x) (d j P x) +
      d b A x (d a (d i P) x) (d j P x) + d b A x (d i P x) (d a (d j P) x) +
      (d a A x (d b (d i P) x) (d j P x) + A x (d a (d b (d i P)) x) (d j P x) +
        A x (d b (d i P) x) (d a (d j P) x)) +
      (d a A x (d i P x) (d b (d j P) x) + A x (d a (d i P) x) (d b (d j P) x) +
        A x (d i P x) (d a (d b (d j P)) x)) := by
  have hi := smooth_d hp i
  have hj := smooth_d hp j
  let f := fun y ↦ d b A y (d i P y) (d j P y)
  let g := fun y ↦ A y (d b (d i P) y) (d j P y)
  let h := fun y ↦ A y (d i P y) (d b (d j P) y)
  have hf := (((smooth_d ha b).clm_apply hi).clm_apply hj).differentiableAt (by simp)
  have hg := ((ha.clm_apply (smooth_d hi b)).clm_apply hj).differentiableAt (by simp)
  have hh := ((ha.clm_apply hi).clm_apply (smooth_d hj b)).differentiableAt (by simp)
  have eq : d b (entry A P i j) =ᶠ[𝓝 x] fun y ↦ f y + g y + h y := by
    filter_upwards [eventually_diff ha, eventually_diff hi, eventually_diff hj] with y ha' hi' hj'
    exact d_pair ha' hi' hj' b
  have ha' := ha.differentiableAt (by simp)
  have hi' := hi.differentiableAt (by simp)
  have hj' := hj.differentiableAt (by simp)
  rw [← d_pair ((smooth_d ha b).differentiableAt (by simp)) hi' hj',
    ← d_pair ha' ((smooth_d hi b).differentiableAt (by simp)) hj',
    ← d_pair ha' hi' ((smooth_d hj b).differentiableAt (by simp))]
  have diff : HasFDerivAt (fun y ↦ f y + g y + h y)
      (fderiv ℝ f x + fderiv ℝ g x + fderiv ℝ h x) x :=
    (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fun_add hh.hasFDerivAt
  exact DFunLike.congr_fun (eq.fderiv_eq.trans diff.fderiv) a

end Hopf.Ambient.Surface
