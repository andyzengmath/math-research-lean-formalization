import Hopf.SurfaceCurl
import Hopf.Angles

/-!
# Angular cancellation in surface coordinates

The longitude directions evaluate the Fréchet derivative on the two coordinate axes.
This identifies the cancellation formulas for the rotation shapes with the corresponding
operators on the surface parameter plane.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient.Surface

/-- The difference of the two first derivatives in the angular flux. -/
def flux2 (b c : Param → ℝ) (x : Param) : ℝ := d eU c x - d eV b x

/-- Pair a vertical field with the two coefficients of the uu column. -/
def shapeX (s : ℝ → Rotation.Shape ℝ) (w : Param → Param) (x : Param) : ℝ :=
  (w x).1 * (s (x.2 - x.1)).xs.v + (w x).2 * (s (x.2 - x.1)).xt.v

/-- Pair a vertical field with the two coefficients of the uv column. -/
def shapeY (s : ℝ → Rotation.Shape ℝ) (w : Param → Param) (x : Param) : ℝ :=
  (w x).1 * (s (x.2 - x.1)).ys.v + (w x).2 * (s (x.2 - x.1)).yt.v

/-- Pair a vertical field with the two coefficients of the vv column. -/
def shapeZ (s : ℝ → Rotation.Shape ℝ) (w : Param → Param) (x : Param) : ℝ :=
  (w x).1 * (s (x.2 - x.1)).zs.v + (w x).2 * (s (x.2 - x.1)).zt.v

/-- Vertical components of either rotation in longitude coordinates. -/
def rotationField (i : AngleRotation) (x : Param) : Param := (i.value x.1, i.value x.2)

@[fun_prop]
theorem smooth_rotationField (i : AngleRotation) (x : Param) :
    ContDiffAt ℝ ∞ (rotationField i) x := by
  cases i <;> unfold rotationField AngleRotation.value <;> fun_prop

variable {w : Param → Param} {x : Param} {s : ℝ → Rotation.Shape ℝ}

private theorem smooth_columns_W (x : Param) :
    ContDiffAt ℝ ∞ (fun y : Param ↦ angleColumnValues (angleW (y.2 - y.1))) x := by
  simp only [angleW_values]
  fun_prop

private theorem smooth_columns_D₁ (x : Param) :
    ContDiffAt ℝ ∞ (fun y : Param ↦ angleColumnValues (angleD₁ (y.2 - y.1))) x := by
  simp only [angleD₁_values]
  fun_prop

private theorem smooth_shapeX (hw : ContDiffAt ℝ ∞ w x)
    (hs : ContDiffAt ℝ ∞ (fun y : Param ↦ angleColumnValues (s (y.2 - y.1))) x) :
    ContDiffAt ℝ ∞ (shapeX s w) x :=
  (hw.fst.mul hs.fst.fst).add (hw.snd.mul hs.fst.snd)

@[fun_prop]
theorem smooth_shapeX_W (hw : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (shapeX angleW w) x :=
  smooth_shapeX hw (smooth_columns_W x)

@[fun_prop]
theorem smooth_shapeX_D₁ (hw : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (shapeX angleD₁ w) x :=
  smooth_shapeX hw (smooth_columns_D₁ x)

private theorem smooth_shapeY (hw : ContDiffAt ℝ ∞ w x)
    (hs : ContDiffAt ℝ ∞ (fun y : Param ↦ angleColumnValues (s (y.2 - y.1))) x) :
    ContDiffAt ℝ ∞ (shapeY s w) x :=
  (hw.fst.mul hs.snd.fst.fst).add (hw.snd.mul hs.snd.fst.snd)

@[fun_prop]
theorem smooth_shapeY_W (hw : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (shapeY angleW w) x :=
  smooth_shapeY hw (smooth_columns_W x)

@[fun_prop]
theorem smooth_shapeY_D₁ (hw : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (shapeY angleD₁ w) x :=
  smooth_shapeY hw (smooth_columns_D₁ x)

private theorem smooth_shapeZ (hw : ContDiffAt ℝ ∞ w x)
    (hs : ContDiffAt ℝ ∞ (fun y : Param ↦ angleColumnValues (s (y.2 - y.1))) x) :
    ContDiffAt ℝ ∞ (shapeZ s w) x :=
  (hw.fst.mul hs.snd.snd.fst).add (hw.snd.mul hs.snd.snd.snd)

@[fun_prop]
theorem smooth_shapeZ_W (hw : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (shapeZ angleW w) x :=
  smooth_shapeZ hw (smooth_columns_W x)

@[fun_prop]
theorem smooth_shapeZ_D₁ (hw : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (shapeZ angleD₁ w) x :=
  smooth_shapeZ hw (smooth_columns_D₁ x)

/-- The first coordinate directional derivative agrees with the curried partial derivative. -/
theorem d_eU_eq_angleDu {g : Param → ℝ} (hg : DifferentiableAt ℝ g x) :
    d eU g x = angleDu (fun u v ↦ g (u, v)) x.1 x.2 := by
  have h : HasDerivAt (fun u : ℝ ↦ (u, x.2)) eU x.1 :=
    (hasDerivAt_id' x.1).prodMk (hasDerivAt_const _ _)
  exact (hg.hasFDerivAt.comp_hasDerivAt x.1 h).deriv.symm

/-- The second coordinate directional derivative agrees with the curried partial derivative. -/
theorem d_eV_eq_angleDv {g : Param → ℝ} (hg : DifferentiableAt ℝ g x) :
    d eV g x = angleDv (fun u v ↦ g (u, v)) x.1 x.2 := by
  have h : HasDerivAt (fun v : ℝ ↦ (x.1, v)) eV x.2 :=
    HasFDerivAtFilter.prodMk (hasDerivAt_const x.2 x.1) (hasDerivAt_id' x.2)
  exact (hg.hasFDerivAt.comp_hasDerivAt x.2 h).deriv.symm

/-- Both angular cancellation identities in surface derivative notation. -/
theorem angle_paired (i : AngleRotation) (x : Param) :
    let f := rotationField i
    angularCurl (shapeX angleW f) (shapeY angleW f) (shapeZ angleW f) x =
      2 * flux2 (shapeY angleD₁ f) (shapeZ angleD₁ f) x ∧
    2 * flux2 (shapeY angleW f) (shapeZ angleW f) x = shapeZ angleD₁ f x := by
  dsimp only
  simp (disch := apply ContDiffAt.differentiableAt (n := ∞) <;> first | fun_prop | simp) only
    [angularCurl, flux2, d_eU_eq_angleDu, d_eV_eq_angleDv]
  exact Hopf.angle_paired i x.1 x.2

/-- The longitude Hessian of the potential gives the constant cubic coefficient. -/
theorem angle_cubic (x : Param) :
    2 * Real.cos x.2 ^ 2 + (1 / 2) * d eV (d eV (fun y : Param ↦ Real.cos y.2 ^ 2)) x = 1 := by
  simp (disch := apply ContDiffAt.differentiableAt (n := ∞) <;> first | fun_prop | simp) only
    [d_eV_eq_angleDv]
  exact Hopf.angle_cubic x.2

end Hopf.Ambient.Surface
