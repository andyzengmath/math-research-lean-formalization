import Hopf.SurfaceRegularity
import Hopf.SurfaceChain
import Hopf.SurfaceMoving
import Hopf.SurfaceFlux
import Hopf.TorusConnection

/-!
# Infinitesimal rotations of the equatorial surface

The first variation of the covariant angular acceleration depends only on the variation
field along the surface. Both rotation fields arise from genuine families of great-circle
tori, whose background covariant angular acceleration vanishes.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient.Surface

attribute [local irreducible] chartMetric gForm g

private abbrev AngularData := ℝ × E × E × E × E

private def angularData (P : Family) (x i j q : Param) : AngularData :=
  (q.2, P q x, d i (P q) x, d j (P q) x, d i (d j (P q)) x)

private def evaluateData (t : ℝ) (z : AngularData) : E :=
  proj z.2.1 z.2.2.2.2 +
    gamma (chartMetric t z.1 z.2.1) 0 z.2.2.1 z.2.2.2.1

private theorem smooth_evaluateData {t : ℝ} {z : AngularData} (ht : Admissible t z.1)
    (hp : unitSphereProduct z.2.1) : ContDiffAt ℝ ∞ (evaluateData t) z := by
  have met := smooth_chartMetric (t := fun _ : AngularData ↦ t) contDiffAt_const
    contDiffAt_fst contDiffAt_snd.fst (z := fun _ ↦ (0 : E)) contDiffAt_const hp
  have met' := smooth_chartMetric_d (t := fun _ : AngularData ↦ t) contDiffAt_const
    contDiffAt_fst contDiffAt_snd.fst (z := fun _ ↦ (0 : E)) contDiffAt_const hp
  have conn := smooth_christoffel met met' (chartMetric_positive ht hp).invertible
  exact (smooth_proj contDiffAt_snd.fst contDiffAt_snd.snd.snd.snd).add
    ((conn.clm_apply contDiffAt_snd.snd.fst).clm_apply contDiffAt_snd.snd.snd.fst)

private theorem angularData_derivative {P : Family} {x : Param}
    (hp : ContDiffAt ℝ ∞ (Function.uncurry P) (0, x)) (a i j : Param) :
    let w := fun y ↦ d a (fun q ↦ P q y) 0
    d a (angularData P x i j) 0 = (a.2, w x, d i w x, d j w x, d i (d j w) x) := by
  have h0 := ((fixed_angle hp).differentiableAt (by simp)).hasFDerivAt
  have h1 (v : Param) := ((fixed_angle (smooth_d_right hp v)).differentiableAt
    (by simp)).hasFDerivAt
  have h2 := ((fixed_angle (smooth_dd_right hp i j)).differentiableAt (by simp)).hasFDerivAt
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : Param))).prodMk
    (h0.prodMk ((h1 i).prodMk ((h1 j).prodMk h2)))
  calc
    _ = (a.2, d a (fun q ↦ P q x) 0, d a (fun q ↦ d i (P q) x) 0,
        d a (fun q ↦ d j (P q) x) 0, d a (fun q ↦ d i (d j (P q)) x) 0) :=
      DFunLike.congr_fun h.fderiv a
    _ = _ := by rw [d_swap hp, d_swap hp, d_dd_swap hp]

private theorem smooth_angularData {P : Family} {x : Param}
    (hp : ContDiffAt ℝ ∞ (Function.uncurry P) (0, x)) (i j : Param) :
    ContDiffAt ℝ ∞ (angularData P x i j) 0 :=
  contDiffAt_snd.prodMk ((fixed_angle hp).prodMk ((fixed_angle (smooth_d_right hp i)).prodMk
    ((fixed_angle (smooth_d_right hp j)).prodMk (fixed_angle (smooth_dd_right hp i j)))))

/-- Equal variation fields along the belt give equal first variations of angular acceleration. -/
theorem speed_congr {t : ℝ} {P Q : Family} {x a : Param} (ht : Admissible t 0)
    (hp : ContDiffAt ℝ ∞ (Function.uncurry P) (0, x))
    (hq : ContDiffAt ℝ ∞ (Function.uncurry Q) (0, x)) (hp₀ : P 0 = belt) (hq₀ : Q 0 = belt)
    (hw : ∀ y, d a (fun q ↦ P q y) 0 = d a (fun q ↦ Q q y) 0) (i j : Param) :
    speed t P x a i j = speed t Q x a i j := by
  have hz : angularData P x i j 0 = angularData Q x i j 0 := by simp only [angularData, hp₀, hq₀]
  have hu : unitSphereProduct (Q 0 x) := hq₀.symm ▸ belt_unit x
  have he : DifferentiableAt ℝ (evaluateData t) (angularData Q x i j 0) :=
    (smooth_evaluateData ht hu).differentiableAt (by simp)
  have hd : d a (angularData P x i j) 0 = d a (angularData Q x i j) 0 := by
    rw [angularData_derivative hp, angularData_derivative hq, funext hw]
  change d a (evaluateData t ∘ angularData P x i j) 0 =
    d a (evaluateData t ∘ angularData Q x i j) 0
  rw [d_chain (hz.symm ▸ he) ((smooth_angularData hp i j).differentiableAt (by simp)),
    d_chain he ((smooth_angularData hq i j).differentiableAt (by simp)), hz, hd]

/-- Rotate the two sphere factors about the second axis or the negative first axis. -/
private def tilt3 (k : AngleRotation) (s : ℝ) (u : V3 ℝ) : V3 ℝ :=
  match k with
  | .first => spin3 s u
  | .second => (u.1, Real.cos s * u.2.1 + Real.sin s * u.2.2,
      -Real.sin s * u.2.1 + Real.cos s * u.2.2)

private def tiltLinear (k : AngleRotation) (s : ℝ) : V3 ℝ →L[ℝ] V3 ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := tilt3 k s
    map_add' := by
      intro u v
      cases k
      · exact spin3_add s u v
      · ext <;> simp [tilt3] <;> ring
    map_smul' := by
      intro a u
      cases k
      · exact spin3_smul s a u
      · ext <;> simp [tilt3] <;> ring }

private theorem tilt_dot (k : AngleRotation) (s : ℝ) (u v : V3 ℝ) :
    dot (tiltLinear k s u) (tiltLinear k s v) = dot u v := by
  cases k
  · exact spin3_dot s u v
  · change dot (tilt3 .second s u) (tilt3 .second s v) = _
    dsimp [tilt3, dot]
    linear_combination (u.2.1 * v.2.1 + u.2.2 * v.2.2) * Real.sin_sq_add_cos_sq s

private theorem tilt_cross (k : AngleRotation) (s : ℝ) (u v : V3 ℝ) :
    cross (tiltLinear k s u) (tiltLinear k s v) = tiltLinear k s (cross u v) := by
  cases k
  · exact spin3_cross s u v
  · change cross (tilt3 .second s u) (tilt3 .second s v) = tilt3 .second s (cross u v)
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp [tilt3, cross]
    · linear_combination (u.2.1 * v.2.2 - u.2.2 * v.2.1) * Real.sin_sq_add_cos_sq s
    · ring
    · ring

private def tiltPair (k : AngleRotation) (s : ℝ) : E →L[ℝ] E :=
  (tiltLinear k s).prodMap (tiltLinear k s)

private def tilted (k : AngleRotation) (q : Param) : Param → E := tiltPair k q.1 ∘ belt

private theorem tilted_zero (k : AngleRotation) : tilted k 0 = belt := by
  funext y
  change (tilt3 k 0 (belt y).1, tilt3 k 0 (belt y).2) = belt y
  cases k <;> simp [tilt3, spin3]

private theorem smooth_tilted (k : AngleRotation) (q y : Param) :
    ContDiffAt ℝ ∞ (Function.uncurry (tilted k)) (q, y) := by
  change ContDiffAt ℝ ∞ (fun z : Param × Param ↦
    (tilt3 k z.1.1 (belt z.2).1, tilt3 k z.1.1 (belt z.2).2)) _
  cases k <;> unfold tilt3 <;> fun_prop

private theorem tilt3_external (k : AngleRotation) (u : ℝ) :
    d eU (fun q : Param ↦ tilt3 k q.1 (Real.cos u, Real.sin u, 0)) 0 = k.value u • eC := by
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Param))
  cases k with
  | first =>
    have h := (hf.cos.mul_const (Real.cos u)).prodMk
      ((hasFDerivAt_const (Real.sin u) (0 : Param)).prodMk (hf.sin.neg.mul_const (Real.cos u)))
    simp only [tilt3, spin3, mul_zero, add_zero]
    exact (DFunLike.congr_fun h.fderiv eU).trans (by simp [eU, eC, AngleRotation.value])
  | second =>
    have h := (hasFDerivAt_const (Real.cos u) (0 : Param)).prodMk
      ((hf.cos.mul_const (Real.sin u)).prodMk (hf.sin.neg.mul_const (Real.sin u)))
    simp only [tilt3, mul_zero, add_zero]
    exact (DFunLike.congr_fun h.fderiv eU).trans (by simp [eU, eC, AngleRotation.value])

private theorem tilted_external (k : AngleRotation) (y : Param) :
    d eU (fun q ↦ tilted k q y) 0 = vert (rotationField k y) := by
  have h := ((fixed_angle (smooth_tilted k 0 y)).differentiableAt (by simp)).hasFDerivAt
  exact Prod.ext ((DFunLike.congr_fun h.fst.fderiv eU).symm.trans (tilt3_external k y.1))
    ((DFunLike.congr_fun h.snd.fderiv eU).symm.trans (tilt3_external k y.2))

private theorem d_tilted (k : AngleRotation) (q i x : Param) :
    d i (tilted k q) x = tiltPair k q.1 (d i belt x) := by
  have hb : DifferentiableAt ℝ belt x := (smooth_belt contDiffAt_id).differentiableAt (by simp)
  exact DFunLike.congr_fun ((tiltPair k q.1).fderiv_comp_left hb) i

private theorem dd_tilted (k : AngleRotation) (q i j x : Param) :
    d i (d j (tilted k q)) x = tiltPair k q.1 (d i (d j belt) x) := by
  have hb : ContDiffAt ℝ ∞ belt x := smooth_belt contDiffAt_id
  rw [show d j (tilted k q) = tiltPair k q.1 ∘ d j belt from funext (d_tilted k q j)]
  exact DFunLike.congr_fun ((tiltPair k q.1).fderiv_comp_left
    ((smooth_d hb j).differentiableAt (by simp))) i

private theorem tilt_proj (k : AngleRotation) (s : ℝ) (p v : E) :
    proj (tiltPair k s p) (tiltPair k s v) = tiltPair k s (proj p v) := by
  rw [proj_apply, proj_apply, map_sub]
  congr 1
  apply Prod.ext
  · change dot (tiltLinear k s p.1) (tiltLinear k s v.1) • tiltLinear k s p.1 =
      tiltLinear k s (dot p.1 v.1 • p.1)
    rw [tilt_dot, map_smul]
  · change dot (tiltLinear k s p.2) (tiltLinear k s v.2) • tiltLinear k s p.2 =
      tiltLinear k s (dot p.2 v.2 • p.2)
    rw [tilt_dot, map_smul]

private theorem covariant_tilted (k : AngleRotation) (q x i j : Param)
    (hi : i = eU ∨ i = eV) (hj : j = eU ∨ j = eV) :
    covariant 0 0 (tilted k q) x i j = 0 := by
  let p := belt x
  let A := tiltLinear k q.1
  let T := tiltPair k q.1
  have hp : unitSphereProduct (T p) :=
    ⟨(tilt_dot k q.1 p.1 p.1).trans (belt_unit x).1,
      (tilt_dot k q.1 p.2 p.2).trans (belt_unit x).2⟩
  have hu : T (Eu p) = torusU (T p) (A eC) :=
    Prod.ext (tilt_cross k q.1 eC p.1).symm (map_zero A)
  have hv : T (Ev p) = torusV (T p) (A eC) :=
    Prod.ext (map_zero A) (tilt_cross k q.1 eC p.2).symm
  have vel (a : Param) (ha : a = eU ∨ a = eV) :
      d a (tilted k q) x = torusU (T p) (A eC) ∨
        d a (tilted k q) x = torusV (T p) (A eC) := by
    rw [d_tilted]
    rcases ha with rfl | rfl
    · exact Or.inl ((congrArg T (d_eU_belt x)).trans hu)
    · exact Or.inr ((congrArg T (d_eV_belt x)).trans hv)
  have radial : proj (tilted k q x) (d i (d j (tilted k q)) x) = 0 := by
    rw [dd_tilted, show tilted k q x = T p from rfl, tilt_proj, proj_d_d_belt, map_zero]
  rw [covariant, radial, zero_add]
  exact Deformation.torus_gamma (T p) (A eC) hp
    ((tilt_dot ..).trans (by norm_num [eC, dot])) ((tilt_dot ..).trans (zs_belt x))
    ((tilt_dot ..).trans (zt_belt x)) _ _ (vel i hi) (vel j hj)

private theorem speed_tilted (k : AngleRotation) (x i j : Param)
    (hi : i = eU ∨ i = eV) (hj : j = eU ∨ j = eV) :
    speed 0 (tilted k) x eU i j = 0 := by
  have h := ((smooth_covariant admissible_zero (smooth_tilted k 0 x)
    (tilted_zero k) i j).differentiableAt (by simp)).hasFDerivAt
  have line : HasDerivAt (fun s : ℝ ↦ (s, (0 : ℝ))) eU 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ))
  have dh := h.comp_hasDerivAt_of_eq (0 : ℝ) line rfl
  change HasDerivAt (fun s : ℝ ↦ covariant 0 0 (tilted k (s, 0)) x i j)
    (speed 0 (tilted k) x eU i j) 0 at dh
  simp only [covariant_tilted k _ x i j hi hj] at dh
  exact dh.unique (hasDerivAt_const 0 (0 : E))

/-- Both infinitesimal rotations preserve vanishing angular acceleration in the background. -/
theorem speed_rotation_zero (k : AngleRotation) (x i j : Param)
    (hi : i = eU ∨ i = eV) (hj : j = eU ∨ j = eV) :
    speed 0 (moving x (rotationField k)) x eU i j = 0 := by
  have hw := contDiff_iff_contDiffAt.mpr (smooth_rotationField k)
  rw [speed_congr admissible_zero (moving_smooth x hw).contDiffAt (smooth_tilted k 0 x)
    (moving_zero x _) (tilted_zero k) (fun y ↦ (d_eU_moving_external x _ y).trans
      (tilted_external k y).symm) i j]
  exact speed_tilted k x i j hi hj

end Hopf.Ambient.Surface
