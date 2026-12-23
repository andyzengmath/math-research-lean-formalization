import Hopf.NormalOperators
import Hopf.SurfaceNormalFlux

/-!
# Covector arrays for the angular rotation identities
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient.Latitude
open Surface

/-- The covector with the specified values on the two coordinate directions. -/
private def cov (a : Param) : Normal.Cov :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a.1 +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight a.2

private theorem smooth_cov {a : Param → Param} {x : Param} (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (fun y ↦ cov (a y)) x :=
  (contDiffAt_const.smulRight ha.fst).add (contDiffAt_const.smulRight ha.snd)

private def toColumns (a : Param × Param × Param) : Normal.Columns :=
  (cov a.1, cov a.2.1, cov a.2.2)

private theorem smooth_toColumns {a : Param → Param × Param × Param} {x : Param}
    (ha : ContDiffAt ℝ ∞ a x) : ContDiffAt ℝ ∞ (fun y ↦ toColumns (a y)) x :=
  (smooth_cov ha.fst).prodMk ((smooth_cov ha.snd.fst).prodMk (smooth_cov ha.snd.snd))

/-- The angular correction array. -/
def W (x : Param) : Normal.Columns := toColumns (angleColumnValues (angleW (x.2 - x.1)))

/-- The quadratic coefficient of the rotation shape. -/
def D₁ (x : Param) : Normal.Columns := toColumns (angleColumnValues (angleD₁ (x.2 - x.1)))

/-- The cubic coefficient has a single nonzero component. -/
def D₃ (x : Param) : Normal.Columns :=
  (0, 0, (-2 * Real.cos x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The quartic coefficient evaluated along the two basis normals in each tangential slot. -/
def D₄ (x : Param) : Normal.Columns :=
  let pair := fun i j ↦ (labelShape kLabelCross x i j eU, labelShape kLabelCross x i j eV)
  toColumns (pair eU eU, pair eU eV, pair eV eV)

@[simp] theorem W_uu (x z : Param) : (W x).1 z = shapeX angleW (fun _ ↦ z) x := rfl

@[simp] theorem W_uv (x z : Param) : (W x).2.1 z = shapeY angleW (fun _ ↦ z) x := rfl

@[simp] theorem W_vv (x z : Param) : (W x).2.2 z = shapeZ angleW (fun _ ↦ z) x := rfl

@[simp] theorem D₁_uu (x z : Param) : (D₁ x).1 z = shapeX angleD₁ (fun _ ↦ z) x := rfl

@[simp] theorem D₁_uv (x z : Param) : (D₁ x).2.1 z = shapeY angleD₁ (fun _ ↦ z) x := rfl

@[simp] theorem D₁_vv (x z : Param) : (D₁ x).2.2 z = shapeZ angleD₁ (fun _ ↦ z) x := rfl

@[simp] theorem D₃_uu (x z : Param) : (D₃ x).1 z = 0 := rfl

@[simp] theorem D₃_uv (x z : Param) : (D₃ x).2.1 z = 0 := rfl

@[simp] theorem D₃_vv (x z : Param) : (D₃ x).2.2 z = -2 * Real.cos x.2 * z.2 := rfl

@[simp] theorem D₄_uu (x z : Param) : (D₄ x).1 z =
    z.1 * labelShape kLabelCross x eU eU eU + z.2 * labelShape kLabelCross x eU eU eV := rfl

@[simp] theorem D₄_uv (x z : Param) : (D₄ x).2.1 z =
    z.1 * labelShape kLabelCross x eU eV eU + z.2 * labelShape kLabelCross x eU eV eV := rfl

@[simp] theorem D₄_vv (x z : Param) : (D₄ x).2.2 z =
    z.1 * labelShape kLabelCross x eV eV eU + z.2 * labelShape kLabelCross x eV eV eV := rfl

@[fun_prop] theorem smooth_W (x : Param) : ContDiffAt ℝ ∞ W x := by
  apply smooth_toColumns (a := fun y : Param ↦ angleColumnValues (angleW (y.2 - y.1)))
  simp only [angleW_values]
  fun_prop

@[fun_prop] theorem smooth_D₁ (x : Param) : ContDiffAt ℝ ∞ D₁ x := by
  apply smooth_toColumns (a := fun y : Param ↦ angleColumnValues (angleD₁ (y.2 - y.1)))
  simp only [angleD₁_values]
  fun_prop

@[fun_prop] theorem smooth_D₃ (x : Param) : ContDiffAt ℝ ∞ D₃ x := by
  unfold D₃
  fun_prop

@[fun_prop] theorem smooth_D₄ (x : Param) : ContDiffAt ℝ ∞ D₄ x := by
  have h (i j z : Param) : ContDiffAt ℝ ∞ (fun y ↦ labelShape kLabelCross y i j z) x :=
    (smooth_labelShape_kLabelCross i j).contDiffAt.comp x (f := fun y : Param ↦ (y, z))
      (contDiffAt_id.prodMk contDiffAt_const)
  have pair (i j : Param) := (h i j eU).prodMk (h i j eV)
  exact smooth_toColumns ((pair eU eU).prodMk ((pair eU eV).prodMk (pair eV eV)))

private theorem cov_ext {A B : Normal.Cov} (hu : A eU = B eU) (hv : A eV = B eV) : A = B := by
  ext <;> first | exact hu | exact hv

/-- Recover the covector-valued polynomial from the three label evaluations. -/
theorem label_expansion (t : ℝ) (x : Param) (J : Normal.Columns)
    (hu : ∀ z, J.1 z = labelShape (lieInitial t) x eU eU z)
    (hm : ∀ z, J.2.1 z = labelShape (lieInitial t) x eU eV z)
    (hv : ∀ z, J.2.2 z = labelShape (lieInitial t) x eV eV z) :
    J = t ^ 2 • D₁ x + t ^ 3 • D₃ x + t ^ 4 • D₄ x := by
  refine Prod.ext (cov_ext ?_ ?_) (Prod.ext (cov_ext ?_ ?_) (cov_ext ?_ ?_)) <;>
    simp only [hu, hm, hv, labelShape_lieInitial_uu, labelShape_lieInitial_uv,
      labelShape_lieInitial_vv] <;> simp [shapeX, shapeY, shapeZ, eU, eV]

theorem contraction_W (i : AngleRotation) (x : Param) :
    Normal.contraction (rotationField i) W x = 2 * Normal.Xi (rotationField i) D₁ x :=
  (Surface.angle_paired i x).1

theorem Xi_W (i : AngleRotation) (x : Param) :
    2 * Normal.Xi (rotationField i) W x = (D₁ x).2.2 (rotationField i x) :=
  (Surface.angle_paired i x).2

theorem Xi_D₃ (i : AngleRotation) (x : Param) : Normal.Xi (rotationField i) D₃ x = 0 := by
  change d eU (cubicColumn (rotationField i)) x - d eV (fun _ : Param ↦ (0 : ℝ)) x = 0
  rw [cubic_rotation]
  simp [d]

end Hopf.Ambient.Latitude
