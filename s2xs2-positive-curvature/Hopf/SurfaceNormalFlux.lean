import Hopf.SurfaceLabel
import Hopf.SurfaceMixedCurl

/-!
# Time expansion of the rotation shape
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

attribute [local irreducible] lieForm lieInitial

/-- The tensor derivative in the rotation formula differentiates only the point. -/
theorem normalShape_eq (t : ℝ) (w : Param → Param) (i j x : Param) :
    normalShape t w i j x = labelShape (lieInitial t) x i j (w x) := by
  have h := (smooth_lie_at t (belt x)).differentiableAt (by simp)
  rw [normalShape, loweredShape, lower_apply, ← form_derivative h, ← form_derivative h,
    ← form_derivative h]
  simp only [lie_apply, normalField, labelShape]

def quarticColumn (w : Param → Param) (i j x : Param) :=
  labelShape kLabelCross x i j (w x)

def cubicColumn (w : Param → Param) (x : Param) : ℝ := -2 * Real.cos x.2 * (w x).2

def secondFlux (w : Param → Param) : Param → ℝ :=
  flux2 (shapeY angleD₁ w) (shapeZ angleD₁ w)

def fourthFlux (w : Param → Param) : Param → ℝ :=
  flux2 (quarticColumn w eU eV) (quarticColumn w eV eV)

variable {w : Param → Param} {x : Param}

theorem smooth_quarticColumn (hw : ContDiffAt ℝ ∞ w x) (i j : Param) :
    ContDiffAt ℝ ∞ (quarticColumn w i j) x :=
  (smooth_labelShape_kLabelCross i j).contDiffAt.comp x (f := fun y ↦ (y,w y))
    (contDiffAt_id.prodMk hw)

theorem normalShape_uv (t : ℝ) (w : Param → Param) :
    normalShape t w eU eV =
      fun y ↦ t^2 * shapeY angleD₁ w y + t^4 * quarticColumn w eU eV y := by
  funext y
  rw [normalShape_eq, labelShape_lieInitial_uv]
  rfl

theorem normalShape_vv (t : ℝ) (w : Param → Param) :
    normalShape t w eV eV =
      fun y ↦ t^2 * shapeZ angleD₁ w y + t^3 * cubicColumn w y +
        t^4 * quarticColumn w eV eV y := by
  funext y
  rw [normalShape_eq, labelShape_lieInitial_vv]
  rfl

/-- Separate the three powers before applying the two angular cancellation identities. -/
theorem normalFlux_eq (hw : ContDiffAt ℝ ∞ w x) (t : ℝ) :
    normalFlux t w x =
      t^2 * secondFlux w x + t^3 * d eU (cubicColumn w) x + t^4 * fourthFlux w x := by
  have hy := (smooth_shapeY_D₁ hw).differentiableAt (by simp)
  have hz := (smooth_shapeZ_D₁ hw).differentiableAt (by simp)
  have hc : ContDiffAt ℝ ∞ (cubicColumn w) x := by unfold cubicColumn; fun_prop
  have hd := hc.differentiableAt (by simp)
  have hk := (smooth_quarticColumn hw eU eV).differentiableAt (by simp)
  have hl := (smooth_quarticColumn hw eV eV).differentiableAt (by simp)
  simp only [normalFlux, secondFlux, fourthFlux, flux2, normalShape_uv, normalShape_vv]
  rw [d_add ((hz.const_mul _).fun_add (hd.const_mul _)) (hl.const_mul _),
    d_add (hz.const_mul _) (hd.const_mul _), d_add (hy.const_mul _) (hk.const_mul _),
    d_scale hy, d_scale hz, d_scale hd, d_scale hk, d_scale hl]
  ring

theorem cubic_rotation (k : AngleRotation) (x : Param) :
    d eU (cubicColumn (rotationField k)) x = 0 := by
  have hf : ContDiffAt ℝ ∞ (cubicColumn (rotationField k)) x := by
    unfold cubicColumn
    have h := smooth_rotationField k x
    fun_prop
  rw [d_eU_eq_angleDu (hf.differentiableAt (by simp))]
  simp [angleDu, cubicColumn, rotationField]

theorem rotation_global (k : AngleRotation) : ContDiff ℝ ∞ (rotationField k) :=
  contDiff_iff_contDiffAt.mpr (smooth_rotationField k)

end Hopf.Ambient.Surface
