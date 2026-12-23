import Hopf.NormalPolynomial
import Hopf.NormalSymmetry

/-!
# A quadratic perturbation and the angular curvature term
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

def metricValue (M P Q : Tensor) (x : Param) : Change → Metric :=
  polynomial (M ∘ point x) (P ∘ point x) (Q ∘ point x)

def determinant (M P Q : Tensor) (x : Param) (s : Change) : ℝ :=
  let A := metricValue M P Q x s
  let u := side s.1 eU
  let v := side s.1 eV
  A u u * A v v - A u v ^ 2

def angular (M P Q : Tensor) (x : Param) : Change → ℝ :=
  polynomial (angularTerm M x) (angularTerm P x) (angularTerm Q x)

variable {M P Q : Tensor} {x : Param}

theorem smooth_metricValue (h : Regular M x) (hp : Regular P x) (hq : Regular Q x) :
    ContDiffAt ℝ ∞ (metricValue M P Q x) 0 := by
  have pt : ContDiffAt ℝ ∞ (point x) 0 := by
    unfold point
    exact contDiffAt_const.add (ver.contDiff.contDiffAt.comp _ contDiffAt_fst)
  have sm {R : Tensor} (r : Regular R x) : ContDiffAt ℝ ∞ (R ∘ point x) 0 := by
    have hR := r.smooth.self_of_nhds
    rw [← point_zero] at hR
    exact hR.comp 0 pt
  exact smooth_polynomial (sm h) (sm hp) (sm hq)

theorem smooth_side (i : Param) : ContDiff ℝ ∞ (fun v ↦ side v i) := by
  simp only [side, incline, combine_apply]
  fun_prop

theorem smooth_determinant (h : Regular M x) (hp : Regular P x) (hq : Regular Q x) :
    ContDiffAt ℝ ∞ (determinant M P Q x) 0 := by
  have hm := smooth_metricValue h hp hq
  have hs (i : Param) : ContDiffAt ℝ ∞ (fun s : Change ↦ side s.1 i) 0 :=
    (smooth_side i).contDiffAt.comp _ contDiffAt_fst
  have hv (i j : Param) := (hm.clm_apply (hs i)).clm_apply (hs j)
  exact ((hv eU eU).mul (hv eV eV)).sub ((hv eU eV).pow 2)

@[simp] theorem metricValue_zero (M P Q : Tensor) (x : Param) :
    metricValue M P Q x 0 = M (hor x) := by
  simp only [metricValue, polynomial_zero, Function.comp_apply, point_zero]

theorem Adapted.determinant_zero (h : Adapted M x) (P Q : Tensor) :
    determinant M P Q x 0 = 9/8 := by
  simp only [determinant, metricValue_zero, Prod.fst_zero, side_zero]
  exact h.area

theorem smooth_angular (h : Regular M x) (hp : Regular P x) (hq : Regular Q x) :
    ContDiffAt ℝ ∞ (angular M P Q x) 0 :=
  smooth_polynomial h.smooth_angularTerm hp.smooth_angularTerm hq.smooth_angularTerm

theorem Adapted.angular_origin (h : Adapted M x) (P Q : Tensor) :
    angular M P Q x 0 = 0 := (polynomial_zero _ _ _).trans h.angular_zero

theorem Adapted.diff_angular (h : Adapted M x) (hp : TangentZero P x)
    (hq : Regular Q x) (v : Change) :
    d v (angular M P Q x) 0 = 0 := by
  rw [angular, diff_polynomial h.smooth_angularTerm hp.smooth_angularTerm hq.smooth_angularTerm,
    h.angular_first, hp.angular_zero, smul_zero, add_zero]

end Hopf.Ambient.Normal
