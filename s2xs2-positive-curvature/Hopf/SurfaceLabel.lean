import Hopf.SurfaceLatitude
import Hopf.SurfaceSpin
import Hopf.ShapeValues
import Hopf.TensorDerivative
import Hopf.Angles

/-!
# Rotation shape on the equatorial torus

The first variation of the lowered normal acceleration pairs the angular acceleration
with the varying tensor and adds its first-kind Christoffel expression.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient.Surface

/-- The variation of the lowered normal acceleration, tested against a vertical vector. -/
def labelShape (h : E → E → E → ℝ) (x i j w : Param) : ℝ :=
  let p := belt x
  let u := d i belt x
  let v := d j belt x
  let n := vert w
  h p (d i (d j belt) x) n +
    (fderiv ℝ (fun a ↦ h a v n) p u + fderiv ℝ (fun a ↦ h a u n) p v -
      fderiv ℝ (fun a ↦ h a u v) p n) / 2

private def cubic (p u v : E) : ℝ := symProd (rhoY eA p) (rhoY eC p) u v

private theorem fderiv_hLabel (e : V3 ℝ) (p z u v : E) :
    fderiv ℝ (fun a ↦ hLabel e a u v) p z = Deformation.dLabel e p z u v := by
  let P := fun s : ℝ ↦ p + s • z
  have line : HasDerivAt P z 0 := by
    simpa [P] using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add p
  have base : P 0 = p := by simp [P]
  have radial (b : E) : Deformation.radialRate (P 0) (fun _ ↦ b) :=
    ⟨0, 0, by simpa only [zero_smul, ← Prod.zero_eq_mk] using hasDerivAt_const (0 : ℝ) b⟩
  have h := Deformation.label_deriv e line (radial u) (radial v)
  have hs : ContDiffAt ℝ ∞ (fun a ↦ hLabel e a u v) p := by fun_prop
  rw [base] at h
  have pull := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 line base.symm
  exact pull.unique h

private theorem hLabel_radial (e : V3 ℝ) (p n : E) (a b : ℝ) :
    hLabel e p (a • p.1, b • p.2) n = 0 := by
  have left (f g : V3 ℝ) (r : ℝ) : dot (cross f g) (r • f) = 0 := by
    simp [dot, cross]
    ring
  have right (f g : V3 ℝ) (r : ℝ) : dot (cross f g) (r • g) = 0 := by
    simp [dot, cross]
    ring
  simp [hLabel, symProd, nuX, nuY, rhoX, rhoY, left, right]

private theorem labelShape_hLabel (x i j w : Param) :
    labelShape (hLabel eC) x i j w =
      Deformation.shape eC (belt x) (d i belt x) (d j belt x) (vert w) := by
  simp only [labelShape, d_d_belt, hLabel_radial, zero_add, fderiv_hLabel, Deformation.shape]

private theorem quadratic_shapes (x w : Param) :
    let a := angleD₁ (x.2 - x.1)
    labelShape (hLabel eC) x eU eU w = w.1 * a.xs.v + w.2 * a.xt.v ∧
    labelShape (hLabel eC) x eU eV w = w.1 * a.ys.v + w.2 * a.yt.v ∧
    labelShape (hLabel eC) x eV eV w = w.1 * a.zs.v + w.2 * a.zt.v := by
  have hc : dot (eC : V3 ℝ) eC = 1 := by norm_num [dot, eC]
  have h := Deformation.shape_values eC (belt_unit x) hc (zs_belt x) (zt_belt x) (vert w)
  dsimp only at h
  have hr (t : ℝ) : dot eC (t • (eC : V3 ℝ)) = t := by simp [dot, eC]
  simp only [dot_belt, vert, hr, hc, one_mul] at h
  have a := angleD₁_values (x.2 - x.1)
  simp only [angleColumnValues, Prod.mk.injEq] at a
  obtain ⟨⟨hs, ht⟩, ⟨js, jt⟩, ks, kt⟩ := a
  simp only [labelShape_hLabel, d_eU_belt, d_eV_belt]
  unfold vert
  rw [show Eu (belt x) = torusU (belt x) eC from rfl,
    show Ev (belt x) = torusV (belt x) eC from rfl, h.1, h.2.1, h.2.2, hs, ht, js, jt, ks, kt]
  unfold Deformation.shapeA Deformation.shapeB Deformation.shapeY
  exact ⟨by ring, by ring, by ring⟩

/-- For a fixed label and input, the second factor's one-form is linear in its base point. -/
private def rhoBase (e : V3 ℝ) (v : E) : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
  toFun := fun p ↦ rhoY e p v
  map_add' := by intro p q; simp [rhoY, cross, dot]; ring
  map_smul' := by intro r p; simp [rhoY, cross, dot]; ring }

private theorem fderiv_cubic (p z u v : E) :
    fderiv ℝ (fun a ↦ cubic a u v) p z =
      symProd (rhoY eA z) (rhoY eC p) u v + symProd (rhoY eA p) (rhoY eC z) u v := by
  have r (e : V3 ℝ) (b : E) :
      HasFDerivAt (fun a ↦ rhoY e a b) (rhoBase e b) p := (rhoBase e b).hasFDerivAt
  have h := ((r eA u).mul (r eC v)).add ((r eC u).mul (r eA v))
  exact (DFunLike.congr_fun h.fderiv z).trans (by simp [rhoBase, symProd]; ring)

private theorem cubic_shape (x i j w : Param) :
    labelShape cubic x i j w = 2 * Real.cos x.2 * w.2 * i.2 * j.2 := by
  simp only [labelShape, fderiv_cubic]
  simp [cubic, symProd, rhoY, d_d_belt, d_belt, vert, belt, eA, eC, dot, cross]
  linear_combination 2 * Real.cos x.2 * w.2 * i.2 * j.2 * Real.cos_sq_add_sin_sq x.2

@[fun_prop]
private theorem smooth_crossLabel {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p u v : X → E} {x : X} (hp : ContDiffAt ℝ ∞ p x) (hu : ContDiffAt ℝ ∞ u x)
    (hv : ContDiffAt ℝ ∞ v x) : ContDiffAt ℝ ∞ (fun z ↦ kLabelCross (p z) (u z) (v z)) x := by
  unfold kLabelCross symProd psi rhoX rhoY
  fun_prop

private theorem smooth_crossLabel_fderiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p u v z : X → E} {x : X} (hp : ContDiffAt ℝ ∞ p x) (hu : ContDiffAt ℝ ∞ u x)
    (hv : ContDiffAt ℝ ∞ v x) (hz : ContDiffAt ℝ ∞ z x) :
    ContDiffAt ℝ ∞ (fun a ↦ fderiv ℝ (fun b ↦ kLabelCross b (u a) (v a)) (p a) (z a)) x := by
  let f := fun a b ↦ kLabelCross b (u a) (v a)
  have h : ContDiffAt ℝ ∞ (Function.uncurry f) (x, p x) :=
    smooth_crossLabel contDiffAt_snd hu.fst' hv.fst'
  exact (h.fderiv hp (by simp)).clm_apply hz

/-- Each column of the quartic remainder is smooth in both the longitude and the normal. -/
theorem smooth_labelShape_kLabelCross (i j : Param) :
    ContDiff ℝ ∞ (fun q : Param × Param ↦ labelShape kLabelCross q.1 i j q.2) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  have hb : ContDiffAt ℝ ∞ belt q.1 := smooth_belt contDiffAt_id
  have p := hb.comp q contDiffAt_fst
  have velocity (k : Param) := (smooth_d hb k).comp q contDiffAt_fst
  have acc := (smooth_d (smooth_d hb j) i).comp q contDiffAt_fst
  have n : ContDiffAt ℝ ∞ (fun a : Param × Param ↦ vert a.2) q := smooth_vert contDiffAt_snd
  exact (smooth_crossLabel p acc n).add
    ((((smooth_crossLabel_fderiv p (velocity j) n (velocity i)).add
      (smooth_crossLabel_fderiv p (velocity i) n (velocity j))).sub
      (smooth_crossLabel_fderiv p (velocity i) (velocity j) n)).div_const 2)

private theorem fderiv_lie (t : ℝ) (p z u v : E) :
    fderiv ℝ (fun a ↦ lieInitial t a u v) p z =
      t ^ 2 * fderiv ℝ (fun a ↦ hLabel eC a u v) p z -
      t ^ 3 * fderiv ℝ (fun a ↦ cubic a u v) p z +
      t ^ 4 * fderiv ℝ (fun a ↦ kLabelCross a u v) p z := by
  have hh : ContDiffAt ℝ ∞ (fun a ↦ hLabel eC a u v) p := by fun_prop
  have hc : ContDiffAt ℝ ∞ (fun a ↦ cubic a u v) p := by unfold cubic symProd rhoY; fun_prop
  have hk : ContDiffAt ℝ ∞ (fun a ↦ kLabelCross a u v) p := by fun_prop
  have h := (((hh.differentiableAt (by simp)).hasFDerivAt.const_mul (t ^ 2)).sub
    ((hc.differentiableAt (by simp)).hasFDerivAt.const_mul (t ^ 3))).add
      ((hk.differentiableAt (by simp)).hasFDerivAt.const_mul (t ^ 4))
  exact (DFunLike.congr_fun h.fderiv z).trans (by simp)

private theorem labelShape_lie (t : ℝ) (x i j w : Param) :
    labelShape (lieInitial t) x i j w =
      t ^ 2 * labelShape (hLabel eC) x i j w - t ^ 3 * labelShape cubic x i j w +
      t ^ 4 * labelShape kLabelCross x i j w := by
  simp only [labelShape, fderiv_lie]
  simp only [lieInitial, cubic]
  ring

theorem labelShape_lieInitial_uu (t : ℝ) (x w : Param) :
    labelShape (lieInitial t) x eU eU w =
      t ^ 2 * (w.1 * (angleD₁ (x.2 - x.1)).xs.v + w.2 * (angleD₁ (x.2 - x.1)).xt.v) +
      t ^ 4 * labelShape kLabelCross x eU eU w := by
  rw [labelShape_lie, (quadratic_shapes x w).1, cubic_shape]
  simp [eU]

theorem labelShape_lieInitial_uv (t : ℝ) (x w : Param) :
    labelShape (lieInitial t) x eU eV w =
      t ^ 2 * (w.1 * (angleD₁ (x.2 - x.1)).ys.v + w.2 * (angleD₁ (x.2 - x.1)).yt.v) +
      t ^ 4 * labelShape kLabelCross x eU eV w := by
  rw [labelShape_lie, (quadratic_shapes x w).2.1, cubic_shape]
  simp [eU]

theorem labelShape_lieInitial_vv (t : ℝ) (x w : Param) :
    labelShape (lieInitial t) x eV eV w =
      t ^ 2 * (w.1 * (angleD₁ (x.2 - x.1)).zs.v + w.2 * (angleD₁ (x.2 - x.1)).zt.v) +
      t ^ 3 * (-2 * Real.cos x.2 * w.2) + t ^ 4 * labelShape kLabelCross x eV eV w := by
  rw [labelShape_lie, (quadratic_shapes x w).2.2, cubic_shape]
  simp only [eV, mul_one]
  ring

end Hopf.Ambient.Surface
