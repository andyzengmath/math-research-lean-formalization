import Hopf.SurfaceLatitude
import Hopf.SurfaceChart
import Hopf.SurfaceRates
import Hopf.SurfaceSpin
import Hopf.AngularJets

/-!
# A moving surface realizing the sheared angular columns

A latitude graph follows the two prescribed height functions. The rotation angle vanishes
at the chosen center, and its longitude derivative supplies exactly the shear there.
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

/-- Move off the equator along the two prescribed latitude functions. -/
def displaced (w : Param → Param) (q y : Param) : E := latitude y (q.1 • w y)

/-- The angle of simultaneous rotation relative to the center longitude. -/
def phase (x : Param) (w : Param → Param) (q y : Param) : ℝ :=
  -(q.2 * Real.cos (q.1 * (w x).1) ^ 2 * (y.1 - x.1))

/-- Rotate the displaced surface through its longitude-dependent angle. -/
def moving (x : Param) (w : Param → Param) (q y : Param) : E :=
  spin (phase x w q y) (displaced w q y)

/-- Base point and angular velocities of the displaced surface at its center. -/
def baseCols (x : Param) (w : Param → Param) (s : ℝ) : Cheeger.Columns :=
  let P := displaced w (s, 0)
  (P x, d eU P x, d eV P x)

/-- Heights of the base point and its two angular velocities. -/
def liftData (w : Param → Param) (x : Param) : E :=
  (((w x).1, (d eU w x).1, (d eV w x).1), ((w x).2, (d eU w x).2, (d eV w x).2))

variable {w : Param → Param}

theorem displaced_smooth (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (Function.uncurry (displaced w)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact smooth_latitude contDiffAt_snd
    (contDiffAt_fst.fst.smul (hw.contDiffAt.comp z contDiffAt_snd))

theorem displaced_slice_smooth (hw : ContDiff ℝ ∞ w) (q : Param) :
    ContDiff ℝ ∞ (displaced w q) :=
  (displaced_smooth hw).comp (f := fun y : Param ↦ (q, y)) (contDiff_const.prodMk contDiff_id)

theorem displaced_unit (w : Param → Param) (q y : Param) : unitSphereProduct (displaced w q y) :=
  latitude_unit _ _

@[simp] theorem displaced_zero (w : Param → Param) : displaced w 0 = belt := by
  funext y
  simp [displaced]

@[simp] theorem phase_center (x : Param) (w : Param → Param) (q : Param) : phase x w q x = 0 := by
  simp [phase]

theorem moving_smooth (x : Param) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (Function.uncurry (moving x w)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  apply smooth_spin (p := Function.uncurry (displaced w)) _ (displaced_smooth hw).contDiffAt
  change ContDiffAt ℝ ∞ (fun z : Param × Param ↦ phase x w z.1 z.2) z
  unfold phase
  fun_prop

theorem moving_slice_smooth (x : Param) (hw : ContDiff ℝ ∞ w) (q : Param) :
    ContDiff ℝ ∞ (moving x w q) :=
  (moving_smooth x hw).comp (f := fun y : Param ↦ (q, y)) (contDiff_const.prodMk contDiff_id)

@[simp] theorem moving_zero (x : Param) (w : Param → Param) : moving x w 0 = belt := by
  funext y
  simp [moving, phase]

@[simp] theorem moving_center (x : Param) (w : Param → Param) (q : Param) :
    moving x w q x = displaced w q x := by simp [moving]

theorem moving_unit (x : Param) (w : Param → Param) (q y : Param) :
    unitSphereProduct (moving x w q y) := spin_unit _ (displaced_unit w q y)

private theorem d_spin {s : Param → ℝ} {P : Param → E} {y : Param}
    (hs : DifferentiableAt ℝ s y) (hP : DifferentiableAt ℝ P y) (i : Param) :
    d i (fun z ↦ spin (s z) (P z)) y =
      spin (s y) (d i P y + d i s y • L (P y)) := by
  let G := fun a : ℝ × E ↦ spin a.1 a.2
  let D := fderiv ℝ G (s y, P y)
  have hG : ContDiffAt ℝ ∞ G (s y, P y) := smooth_spin contDiffAt_fst contDiffAt_snd
  have hd : HasFDerivAt G D (s y, P y) := (hG.differentiableAt (by simp)).hasFDerivAt
  have left (a : ℝ) : D (a, 0) = a • L (spin (s y) (P y)) := by
    have h := hd.comp (s y) (hasFDerivAt_prodMk_left (s y) (P y))
    exact DFunLike.congr_fun (h.unique (spin_hasDerivAt (s y) (P y)).hasFDerivAt) a
  have right (v : E) : D (0, v) = spin (s y) v := by
    have h := hd.comp (P y) (hasFDerivAt_prodMk_right (s y) (P y))
    exact DFunLike.congr_fun (h.unique (spinLinear (s y)).hasFDerivAt) v
  calc
    _ = D (d i s y, d i P y) :=
      DFunLike.congr_fun (hd.comp y (hs.hasFDerivAt.prodMk hP.hasFDerivAt)).fderiv i
    _ = D (0, d i P y) + D (d i s y, 0) := by rw [← map_add]; simp
    _ = _ := by rw [right, left, spin_add, spin_smul, spin_L]

private theorem d_phase (x : Param) (w : Param → Param) (q i y : Param) :
    d i (phase x w q) y = -(q.2 * Real.cos (q.1 * (w x).1) ^ 2 * i.1) := by
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).sub_const x.1).const_mul
    (q.2 * Real.cos (q.1 * (w x).1) ^ 2)).neg
  exact (DFunLike.congr_fun h.fderiv i).trans (by simp)

theorem d_moving (x : Param) (hw : ContDiff ℝ ∞ w) (q i y : Param) :
    d i (moving x w q) y = spin (phase x w q y)
      (d i (displaced w q) y + (-(q.2 * Real.cos (q.1 * (w x).1) ^ 2 * i.1)) •
        L (displaced w q y)) := by
  have hs : DifferentiableAt ℝ (phase x w q) y := by unfold phase; fun_prop
  unfold moving
  rw [d_spin hs ((displaced_slice_smooth hw q).differentiable (by simp) y), d_phase]

/-- Longitude pairs with the first angular one-form by the squared latitude radius.
The contribution from differentiating that radius cancels. -/
theorem lam_d_displaced (hw : ContDiff ℝ ∞ w) (q i y : Param) :
    lam (displaced w q y) (d i (displaced w q) y) = Real.cos (q.1 * (w y).1) ^ 2 * i.1 := by
  let A := fun z : Param ↦ Real.cos (q.1 * (w z).1)
  have ha : DifferentiableAt ℝ A y := ((hw.differentiable (by simp) y).fst.const_mul q.1).cos
  have hy := hasFDerivAt_fst (𝕜 := ℝ) (p := y)
  have hp := ((displaced_slice_smooth hw q).differentiable (by simp) y).hasFDerivAt
  have hx := DFunLike.congr_fun (hp.fst.fst.unique (ha.hasFDerivAt.mul hy.cos)) i
  have hz := DFunLike.congr_fun (hp.fst.snd.fst.unique (ha.hasFDerivAt.mul hy.sin)) i
  change (d i (displaced w q) y).1.1 =
    A y * (-Real.sin y.1 * i.1) + Real.cos y.1 * d i A y at hx
  change (d i (displaced w q) y).1.2.1 =
    A y * (Real.cos y.1 * i.1) + Real.sin y.1 * d i A y at hz
  simp only [lam, eC, cross, dot, zero_mul, one_mul, sub_zero, zero_sub, add_zero]
  rw [hx, hz]
  change -(A y * Real.sin y.1) * _ + (A y * Real.cos y.1) * _ = A y ^ 2 * i.1
  linear_combination A y ^ 2 * i.1 * Real.sin_sq_add_cos_sq y.1

theorem d_moving_center (x : Param) (hw : ContDiff ℝ ∞ w) (q i : Param) :
    d i (moving x w q) x = shear (displaced w q x) q.2 (d i (displaced w q) x) := by
  rw [d_moving x hw, phase_center, spin_zero]
  change _ = d i (displaced w q) x -
    (q.2 * lam (displaced w q x) (d i (displaced w q) x)) • L (displaced w q x)
  rw [lam_d_displaced hw, neg_smul, ← sub_eq_add_neg, mul_assoc]

theorem d_eU_moving_center (x : Param) (hw : ContDiff ℝ ∞ w) (q : Param) :
    d eU (moving x w q) x = shear (displaced w q x) q.2 (d eU (displaced w q) x) :=
  d_moving_center x hw q eU

theorem d_eV_moving_center (x : Param) (hw : ContDiff ℝ ∞ w) (q : Param) :
    d eV (moving x w q) x = shear (displaced w q x) q.2 (d eV (displaced w q) x) :=
  d_moving_center x hw q eV

/-- External displacement differentiates only through the latitude parameter. -/
theorem d_displaced_external (w : Param → Param) (i y : Param) :
    d i (fun q ↦ displaced w q y) 0 = vert (i.1 • w y) := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Param))).smul_const (w y)
  have hl : ContDiffAt ℝ ∞ (latitude y) 0 := smooth_latitude contDiffAt_const contDiffAt_id
  have hl' : HasFDerivAt (latitude y) (fderiv ℝ (latitude y) 0) ((0 : Param).1 • w y) := by
    simpa using (hl.differentiableAt (by simp)).hasFDerivAt
  have hd := hl'.comp (f := fun q : Param ↦ q.1 • w y) (0 : Param) h
  calc
    _ = d (i.1 • w y) (latitude y) 0 := DFunLike.congr_fun hd.fderiv i
    _ = _ := d_latitude_zero y _

private theorem d_phase_external (x : Param) (w : Param → Param) (i y : Param) :
    d i (fun q ↦ phase x w q y) 0 = -(i.2 * (y.1 - x.1)) := by
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Param))
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : Param))
  have h := ((h₂.mul (((h₁.mul_const (w x).1).cos).pow 2)).mul_const (y.1 - x.1)).neg
  exact (DFunLike.congr_fun h.fderiv i).trans (by simp; ring)

theorem d_moving_external (x : Param) (w : Param → Param) (i y : Param) :
    d i (fun q ↦ moving x w q y) 0 =
      vert (i.1 • w y) + (-(i.2 * (y.1 - x.1))) • L (belt y) := by
  have hs : DifferentiableAt ℝ (fun q ↦ phase x w q y) 0 := by unfold phase; fun_prop
  have hp : ContDiffAt ℝ ∞ (fun q ↦ displaced w q y) 0 := by
    exact smooth_latitude contDiffAt_const (contDiffAt_fst.smul contDiffAt_const)
  unfold moving
  rw [d_spin hs (hp.differentiableAt (by simp)), d_phase_external, d_displaced_external]
  simp [phase]

theorem d_eU_moving_external (x : Param) (w : Param → Param) (y : Param) :
    d eU (fun q ↦ moving x w q y) 0 = vert (w y) := by simp [d_moving_external, eU]

theorem d_eV_moving_external (x : Param) (w : Param → Param) (y : Param) :
    d eV (fun q ↦ moving x w q y) 0 = (-(y.1 - x.1)) • L (belt y) := by
  simp [d_moving_external, eV, vert]

private theorem displaced_columns_smooth (x : Param) (hw : ContDiff ℝ ∞ w) :
    ContDiffAt ℝ ∞ (fun q ↦ (displaced w q x, d eU (displaced w q) x,
      d eV (displaced w q) x)) 0 := by
  let f := displaced w
  have h : ContDiffAt ℝ ∞ (Function.uncurry f) (0, x) := (displaced_smooth hw).contDiffAt
  have hx : ContDiffAt ℝ ∞ (fun q : Param ↦ (q, x)) 0 := contDiffAt_id.prodMk contDiffAt_const
  exact (h.comp 0 hx).prodMk (((smooth_d_right h eU).comp 0 hx).prodMk
    ((smooth_d_right h eV).comp 0 hx))

theorem baseCols_smooth (x : Param) (hw : ContDiff ℝ ∞ w) : ContDiffAt ℝ ∞ (baseCols x w) 0 :=
  (displaced_columns_smooth x hw).comp 0 (f := fun s : ℝ ↦ (s, (0 : ℝ)))
    (contDiffAt_id.prodMk contDiffAt_const)

theorem baseCols_zero (x : Param) (w : Param → Param) :
    baseCols x w 0 = (belt x, Eu (belt x), Ev (belt x)) := by
  change (displaced w 0 x, d eU (displaced w 0) x, d eV (displaced w 0) x) = _
  rw [displaced_zero, d_eU_belt, d_eV_belt]

private theorem d_vert (x i : Param) (hw : ContDiff ℝ ∞ w) :
    d i (fun y ↦ vert (w y)) x = vert (d i w x) := by
  have hd := (hw.differentiable (by simp) x).hasFDerivAt
  exact DFunLike.congr_fun ((hd.fst.smul_const eC).prodMk (hd.snd.smul_const eC)).fderiv i

theorem deriv_baseCols (x : Param) (hw : ContDiff ℝ ∞ w) :
    deriv (baseCols x w) 0 = Deformation.liftHeights (liftData w x) := by
  let B := fun q ↦ (displaced w q x, d eU (displaced w q) x, d eV (displaced w q) x)
  have hB : HasFDerivAt B (fderiv ℝ B 0) 0 :=
    ((displaced_columns_smooth x hw).differentiableAt (by simp)).hasFDerivAt
  have line : deriv (baseCols x w) 0 = d eU B 0 :=
    (hB.comp (f := fun s : ℝ ↦ (s, (0 : ℝ))) 0 (hasFDerivAt_prodMk_left 0 0)).hasDerivAt.deriv
  have joint := (displaced_smooth hw).contDiffAt (x := (0, x))
  have swap (i : Param) : d eU (fun q ↦ d i (displaced w q) x) 0 = vert (d i w x) := by
    rw [d_swap joint]
    simpa only [d_displaced_external, eU, one_smul] using d_vert x i hw
  have base : d eU (fun q ↦ displaced w q x) 0 = vert (w x) := by
    simp [d_displaced_external, eU]
  rw [line]
  change d eU B 0 = (vert (w x), vert (d eU w x), vert (d eV w x))
  apply Prod.ext
  · exact (DFunLike.congr_fun hB.fst.fderiv eU).symm.trans base
  apply Prod.ext
  · exact (DFunLike.congr_fun hB.snd.fst.fderiv eU).symm.trans (swap eU)
  · exact (DFunLike.congr_fun hB.snd.snd.fderiv eU).symm.trans (swap eV)

theorem baseCols_frames (x : Param) (hw : ContDiff ℝ ∞ w) :
    ∀ᶠ s in 𝓝 0, ∃ y : Frame ℝ, Cheeger.columns y = baseCols x w s := by
  let z := equatorFrame (belt x) (belt_unit x) (zs_belt x) (zt_belt x)
  have hz : baseCols x w 0 = Cheeger.columns z := baseCols_zero x w
  filter_upwards [Cheeger.independent_near_columns (baseCols_smooth x hw) hz] with s hs
  let P := displaced w (s, 0)
  have ht (i : Param) : tangentAt (P x) (d i P x) :=
    surface_tangent (displaced_slice_smooth hw _) (displaced_unit w _) i
  exact ⟨⟨P x, d eU P x, d eV P x, displaced_unit w _ x, ht eU, ht eV, hs⟩, rfl⟩

end Hopf.Ambient.Surface
