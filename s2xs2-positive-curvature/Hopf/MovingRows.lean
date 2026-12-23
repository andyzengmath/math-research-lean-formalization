import Hopf.TransportLower
import Hopf.AngularShift
import Hopf.AngularRates
import Hopf.ShapeRows

/-!
# The normal rows at an angular displacement

After recentering, the extra accelerations in the needed entries are radial
or zero. Only the mixed angular entry acquires a speed factor.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger

private theorem label_radial (e : Vec) (q w : E) (a b : ℝ) :
    hLabel e q (a • q.1, b • q.2) w = 0 := by
  have first (x y : Vec) (k : ℝ) : dot (cross x y) (k • x) = 0 := by
    simp [dot, cross]
    ring
  have second (x y : Vec) (k : ℝ) : dot (cross x y) (k • y) = 0 := by
    simp [dot, cross]
    ring
  simp [hLabel, symProd, nuX, nuY, rhoX, rhoY, first, second]

private theorem tensor_radial (q w : E) (a b : ℝ) :
    firstTensor q (a • q.1, b • q.2) w = 0 := by
  have h : iota (a • q.1, b • q.2) = (a • (iota q).1, b • (iota q).2) := by
    ext <;> simp [iota, scale3]
  rw [firstTensor, h, label_radial, label_radial, add_zero]

private theorem tensor_zero (q w : E) : firstTensor q 0 w = 0 := by
  have h := tensor_radial q w 0 0
  rw [zero_smul, zero_smul] at h
  exact h

private theorem scale_first (K : MetricDerivative) (d : ℝ) (u v w : E) :
    lower K (d • u) v w = d * lower K u v w := by
  simp only [lower_apply, map_smul, smul_apply, smul_eq_mul]
  ring

private theorem scale_second (K : MetricDerivative) (d : ℝ) (u v w : E) :
    lower K u (d • v) w = d * lower K u v w := by
  simp only [lower_apply, map_smul, smul_apply, smul_eq_mul]
  ring

attribute [local irreducible] timeBlock lower firstTensor

theorem moving_rows {z : Anchor} (hz : z ∈ anchors) (t : ℝ) (w : E) :
    let p := z.1
    let m := z.2
    let u := torusU p m
    let v := torusV p m
    let μ := dot eA m
    let ν := dot eB m
    let K := fderiv ℝ (timeBlock 0 p)
    let X := fun i ↦ lineX p i w m t
    let Y := fun i ↦ lineY p i w m t
    let C := fun i ↦ lineCos p i t
    lower (K (t • u)) v v w = rowZ μ ν (C u) (X u) (Y u) ∧
    lower (K (t • u)) u v w = speed t * rowY μ ν (C u) (X u) (Y u) ∧
    lower (K (t • v)) u u w = rowX μ ν (C v) (X v) (Y v) ∧
    lower (K (t • v)) u v w = speed t * rowY μ ν (C v) (X v) (Y v) := by
  have a := angular_shift hz t 0
  have b := angular_shift hz 0 t
  have e : speed 0 = 1 := by norm_num [speed]
  simp only [zero_smul, add_zero, zero_add, e, one_smul] at a b
  obtain ⟨au, av, ax, bx⟩ := shifted_acceleration hz t
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [transport_lower hz.1, au, acceleration, tensor_radial, add_zero, a.2.2]
    exact (lower_rows a.1 _).2.2
  · rw [transport_lower hz.1, ax, tensor_zero, add_zero, a.2.1, a.2.2, scale_first]
    exact congrArg (speed t * ·) (lower_rows a.1 _).2.1
  · rw [transport_lower hz.1, av, acceleration, tensor_radial, add_zero, b.2.1]
    exact (lower_rows b.1 _).1
  · rw [transport_lower hz.1, bx, tensor_zero, add_zero, b.2.1, b.2.2, scale_second]
    exact congrArg (speed t * ·) (lower_rows b.1 _).2.1

end Hopf.Ambient.Deformation
