import Hopf.Forms

/-!
# Christoffel symbols in linear coordinates

A first derivative C takes a direction and then two vectors. The Christoffel
map has two vector arguments and is obtained by raising the final covector.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient

-- Give instance search the intermediate operator spaces in the curried derivative.
scoped instance formGroup : NormedAddCommGroup Form := inferInstance
scoped instance formSpace : NormedSpace ℝ Form := inferInstance

abbrev MetricDerivative := E →L[ℝ] Form
abbrev MetricHessian := E →L[ℝ] MetricDerivative

def lower (C : MetricDerivative) (u v : E) : Covector :=
  (2 : ℝ)⁻¹ • (C u v + C v u - (C.flip u).flip v)

theorem lower_apply (C : MetricDerivative) (u v w : E) :
    lower C u v w = (C u v w + C v u w - C w u v) / 2 := by
  simp only [lower, smul_apply, add_apply, sub_apply, ContinuousLinearMap.flip_apply,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

def christoffel (A : Form) (C : MetricDerivative) : Connection :=
  let b := LinearMap.mk₂ ℝ (fun u v ↦ A.inverse (lower C u v))
    (by
      intro u v w
      rw [← map_add]
      congr 1
      apply ContinuousLinearMap.ext
      intro x
      simp only [lower_apply, add_apply, map_add]
      ring)
    (by
      intro s u v
      rw [← map_smul]
      congr 1
      apply ContinuousLinearMap.ext
      intro x
      simp only [lower_apply, smul_apply, map_smul, smul_eq_mul]
      ring)
    (by
      intro u v w
      rw [← map_add]
      congr 1
      apply ContinuousLinearMap.ext
      intro x
      simp only [lower_apply, add_apply, map_add]
      ring)
    (by
      intro s u v
      rw [← map_smul]
      congr 1
      apply ContinuousLinearMap.ext
      intro x
      simp only [lower_apply, smul_apply, map_smul, smul_eq_mul]
      ring)
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp b)

theorem christoffel_apply (A : Form) (C : MetricDerivative) (u v : E) :
    christoffel A C u v = A.inverse (lower C u v) := rfl

theorem christoffel_lower {A : Form} (ha : A.IsInvertible)
    (C : MetricDerivative) (u v : E) : A (christoffel A C u v) = lower C u v :=
  apply_inverse ha _

theorem christoffel_symm (A : Form) {C : MetricDerivative} (hs : ∀ w, Symmetric (C w))
    (u v : E) : christoffel A C u v = christoffel A C v u := by
  rw [christoffel_apply, christoffel_apply]
  congr 1
  apply ContinuousLinearMap.ext
  intro w
  rw [lower_apply, lower_apply, hs w u v, add_comm (C u v w)]

theorem metric_compatible {A : Form} (ha : A.IsInvertible) (hs : Symmetric A)
    {C : MetricDerivative} (hc : ∀ w, Symmetric (C w)) (u v w : E) :
    C u v w = A (christoffel A C u v) w + A v (christoffel A C u w) := by
  rw [hs v, christoffel_lower ha, christoffel_lower ha, lower_apply, lower_apply, hc u w v]
  ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

theorem smooth_christoffel {A : X → Form} {C : X → MetricDerivative}
    (ha : ContDiffAt ℝ ∞ A x) (hc : ContDiffAt ℝ ∞ C x) (hi : (A x).IsInvertible) :
    ContDiffAt ℝ ∞ (fun y ↦ christoffel (A y) (C y)) x := by
  have inv : ContDiffAt ℝ ∞ (fun y ↦ (A y).inverse) x :=
    hi.contDiffAt_map_inverse.comp x ha
  apply smooth_operator
  apply smooth_operator
  simp only [christoffel_apply]
  apply (inv.fst'.fst').clm_apply
  apply smooth_operator
  simp only [lower_apply]
  have h := hc.fst' (y := (0 : E)) |>.fst' (y := (0 : E)) |>.fst' (y := (0 : E))
  fun_prop

/-- Evaluate a first derivative on two constant vectors by differentiating
the scalar component. -/
theorem form_derivative {H : E → Form} {z : E} (hd : DifferentiableAt ℝ H z)
    (w u v : E) :
    fderiv ℝ (fun y ↦ H y u v) z w = fderiv ℝ H z w u v := by
  have h := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const u z)).clm_apply
    (hasFDerivAt_const v z)
  rw [h.fderiv]
  simp

theorem derivative_symm {H : E → Form} {z : E} (hd : DifferentiableAt ℝ H z)
    (hs : ∀ y, Symmetric (H y)) (w : E) : Symmetric (fderiv ℝ H z w) := by
  intro u v
  rw [← form_derivative hd, ← form_derivative hd]
  simp_rw [show (fun y ↦ H y u v) = (fun y ↦ H y v u) from funext fun y ↦ hs y u v]

end Hopf.Ambient
