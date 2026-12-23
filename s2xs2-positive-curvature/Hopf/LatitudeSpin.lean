import Hopf.SurfaceLabel
import Hopf.SurfaceTilt
import Hopf.SurfaceForms

/-!
# Rotation of the lowered angular acceleration

The rotation transports both angular derivatives and the testing vector. Commuting
its parameter with the ambient base derivative differentiates the first-kind symbol.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient.Latitude
open Surface

attribute [local irreducible] initial gForm chartMetric

private theorem alongFirst {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Param → Y} (h : DifferentiableAt ℝ F 0) :
    HasDerivAt (fun s : ℝ ↦ F (s, 0)) (d eU F 0) 0 :=
  (h.hasFDerivAt.comp (f := fun s : ℝ ↦ (s, (0 : ℝ))) 0 (hasFDerivAt_prodMk_left 0 0)).hasDerivAt

private theorem firstSlot {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → Y} {a : Y} (h : HasDerivAt f a 0) :
    d eU (fun q : Param ↦ f q.1) 0 = a := by
  have H := h.hasFDerivAt.comp (0 : Param) (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Param)))
  exact (DFunLike.congr_fun H.fderiv eU).trans (by simp [eU])

private theorem affineSlot {f : E → ℝ} {p : E} (h : DifferentiableAt ℝ f p) (a : E) :
    d eU (fun q : Param ↦ f (p + q.1 • a)) 0 = fderiv ℝ f p a := by
  have hl := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Param))).smul_const a).const_add p
  have hc : HasFDerivAt f (fderiv ℝ f p) (p + (0 : Param).1 • a) := by simpa using h.hasFDerivAt
  have H := hc.comp (0 : Param) hl
  exact (DFunLike.congr_fun H.fderiv eU).trans (by simp [eU])

/-- Differentiate the base derivative after rotating all four ambient slots. -/
private theorem spin_metric_jet (t : ℝ) {p : E} (hp : unitSphereProduct p) (a u v : E) :
    HasDerivAt (fun s ↦ fderiv ℝ (gForm t 0) (spin s p) (spin s a) (spin s u) (spin s v))
      (fderiv ℝ (fun b ↦ lieInitial t b u v) p a) 0 := by
  let F (q y : Param) := initial t (spin q.1 (p + y.1 • a)) (spin q.1 u) (spin q.1 v)
  have hs : ContDiffAt ℝ ∞ (Function.uncurry F) (0, 0) := by
    change ContDiffAt ℝ ∞ (fun w : Param × Param ↦
      initial t (spin w.1.1 (p + w.2.1 • a)) (spin w.1.1 u) (spin w.1.1 v)) _
    apply smooth_initial <;> first | fun_prop | simpa using (denominator_pos p hp).ne'
  have right (q : Param) : d eU (F q) 0 =
      fderiv ℝ (gForm t 0) (spin q.1 p) (spin q.1 a) (spin q.1 u) (spin q.1 v) := by
    have hg : DifferentiableAt ℝ (gForm t 0) (spin q.1 p) :=
      (smooth_gForm contDiffAt_const contDiffAt_const contDiffAt_id
        (spin_unit q.1 hp)).differentiableAt (by simp)
    let f := fun b ↦ gForm t 0 b (spin q.1 u) (spin q.1 v)
    have hf : DifferentiableAt ℝ f (spin q.1 p) :=
      (hg.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
    simp only [F, spin_add, spin_smul, ← g_initial, ← gForm_apply]
    exact (affineSlot hf _).trans (form_derivative hg ..)
  have left (y : Param) : d eU (fun q ↦ F q y) 0 = lieInitial t (p + y.1 • a) u v :=
    firstSlot (spin_initial t _ u v)
  have hd := alongFirst ((fixed_angle (smooth_d_right hs eU)).differentiableAt (by simp))
  change HasDerivAt (fun s : ℝ ↦ d eU (F (s, 0)) 0)
    (d eU (fun q ↦ d eU (F q) 0) 0) 0 at hd
  rw [d_swap hs, funext left] at hd
  have hl : ContDiffAt ℝ ∞ (fun b ↦ lieInitial t b u v) p :=
    smooth_lieInitial contDiffAt_const contDiffAt_id contDiffAt_const contDiffAt_const
  simpa only [right, affineSlot (hl.differentiableAt (by simp))] using hd

private def rotated (q : Param) (y : Param) : E := spin q.1 (belt y)

private theorem rotated_zero : rotated 0 = belt := by funext y; simp [rotated]

private theorem rotated_smooth (q x : Param) :
    ContDiffAt ℝ ∞ (Function.uncurry rotated) (q, x) :=
  smooth_spin contDiffAt_fst.fst (smooth_belt contDiffAt_snd)

private theorem rotated_slice (q : Param) : ContDiff ℝ ∞ (rotated q) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  exact smooth_spin contDiffAt_const (smooth_belt contDiffAt_id)

private theorem rotated_velocity (y : Param) :
    d eU (fun q ↦ rotated q y) 0 = vert (rotationField .first y) := by
  exact (firstSlot (spin_hasDerivAt 0 (belt y))).trans (by rw [spin_zero, L_belt]; rfl)

private theorem rotated_column (q k x : Param) :
    d k (rotated q) x = spin q.1 (d k belt x) :=
  DFunLike.congr_fun ((spinLinear q.1).fderiv_comp_left
    ((smooth_belt contDiffAt_id).differentiableAt (by simp))) k

private theorem rotated_hessian (q i j x : Param) :
    d i (d j (rotated q)) x = spin q.1 (d i (d j belt) x) := by
  rw [show d j (rotated q) = spinLinear q.1 ∘ d j belt from funext (rotated_column q j)]
  exact DFunLike.congr_fun ((spinLinear q.1).fderiv_comp_left
    ((smooth_d (smooth_belt contDiffAt_id) j).differentiableAt (by simp))) i

/-- Write the exact lowered acceleration of the rotated surface in transported slots. -/
private theorem rotated_lower {t : ℝ} (ht : Admissible t 0) (s : ℝ) (x i j z : Param) :
    let p := belt x
    let u := d i belt x
    let v := d j belt x
    let n := vert z
    gForm t 0 (spin s p) (covariant t 0 (rotated (s, 0)) x i j) (spin s n) =
      initial t (spin s p) (spin s (d i (d j belt) x)) (spin s n) +
        lower (fderiv ℝ (gForm t 0) (spin s p)) (spin s u) (spin s v) (spin s n) := by
  have hn : tangentAt (rotated (s, 0) x) (spin s (vert z)) := by
    constructor <;> change dot (spin3 s _) (spin3 s _) = 0 <;>
      rw [spin3_dot] <;> simp [belt, vert, dot, eC]
  have h := accel_lower ht (rotated_slice (s, 0)) (fun y ↦ spin_unit s (belt_unit y)) x i j hn
  change gForm t 0 _ (covariant t 0 (rotated (s, 0)) x i j) _ = _ at h
  simpa only [rotated_hessian, rotated_column, rotated, gForm_apply, g_initial] using h

/-- The first rotation gives the Lie derivative shape in every coordinate pair. -/
theorem speed_first_lower {t : ℝ} (ht : Admissible t 0) (x i j z : Param)
    (hi : i = eU ∨ i = eV) (hj : j = eU ∨ j = eV) :
    gForm t 0 (belt x) (speed t (moving x (rotationField .first)) x eU i j) (vert z) =
      labelShape (lieInitial t) x i j z := by
  have hw := contDiff_iff_contDiffAt.mpr (smooth_rotationField .first)
  rw [speed_congr ht (moving_smooth x hw).contDiffAt (rotated_smooth 0 x) (moving_zero x _)
    rotated_zero (fun y ↦ (d_eU_moving_external x _ y).trans (rotated_velocity y).symm) i j]
  let p := belt x
  let u := d i belt x
  let v := d j belt x
  let n := vert z
  have hp : unitSphereProduct p := belt_unit x
  have hg : ContDiffAt ℝ ∞ (fun s : ℝ ↦ gForm t 0 (spin s p)) 0 :=
    smooth_gForm contDiffAt_const contDiffAt_const (smooth_spin contDiffAt_id contDiffAt_const)
      (by simpa using hp)
  have hcov := smooth_covariant ht (rotated_smooth 0 x) rotated_zero i j
  have hc := alongFirst (hcov.differentiableAt (by simp))
  change HasDerivAt (fun s : ℝ ↦ covariant t 0 (rotated (s, 0)) x i j)
    (speed t rotated x eU i j) 0 at hc
  have lhs := (((hg.differentiableAt (by simp)).hasDerivAt.clm_apply hc).clm_apply
    (spin_hasDerivAt 0 n))
  simp only [spin_zero, show ((0, 0) : Param) = 0 from rfl, rotated_zero,
    covariant_belt ht x i j hi hj, map_zero, zero_apply, add_zero, zero_add] at lhs
  have hsym := (((spin_metric_jet t hp u v n).fun_add (spin_metric_jet t hp v u n)).fun_sub
    (spin_metric_jet t hp n u v)).div_const 2
  have rhs := (spin_initial t p (d i (d j belt) x) n).fun_add hsym
  apply lhs.unique (rhs.congr_of_eventuallyEq ?_)
  exact Filter.Eventually.of_forall fun s ↦ by
    simpa only [lower_apply] using rotated_lower ht s x i j z

end Hopf.Ambient.Latitude
