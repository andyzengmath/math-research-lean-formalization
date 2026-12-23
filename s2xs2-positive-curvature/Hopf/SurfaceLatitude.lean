import Hopf.SurfaceAngle
import Hopf.SurfaceDiff
import Hopf.Pullback

/-!
# Longitude and latitude on the product of spheres

The longitude map parametrizes the equatorial torus. Its angular accelerations are radial,
and the latitude parameters supply the two vertical directions along the torus.
-/

noncomputable section

namespace Hopf.Ambient.Surface

open scoped ContDiff

/-- The equatorial pair with the given two longitudes. -/
def belt (x : Param) : E :=
  ((Real.cos x.1, Real.sin x.1, 0), (Real.cos x.2, Real.sin x.2, 0))

/-- The two independent vertical velocities. -/
def vert (w : Param) : E := (w.1 • eC, w.2 • eC)

/-- The pair with longitudes `x` and latitudes `z`. -/
def latitude (x z : Param) : E :=
  ((Real.cos z.1 * Real.cos x.1, Real.cos z.1 * Real.sin x.1, Real.sin z.1),
   (Real.cos z.2 * Real.cos x.2, Real.cos z.2 * Real.sin x.2, Real.sin z.2))

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X} {f g : X → Param}

@[fun_prop]
theorem smooth_belt (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (fun a ↦ belt (f a)) p := by
  unfold belt
  fun_prop

@[fun_prop]
theorem smooth_vert (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (fun a ↦ vert (f a)) p := by
  unfold vert
  fun_prop

@[fun_prop]
theorem smooth_latitude (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fun a ↦ latitude (f a) (g a)) p := by
  unfold latitude
  fun_prop

theorem latitude_unit (x z : Param) : unitSphereProduct (latitude x z) := by
  have h (a b : ℝ) :
      dot (Real.cos b * Real.cos a, Real.cos b * Real.sin a, Real.sin b)
        (Real.cos b * Real.cos a, Real.cos b * Real.sin a, Real.sin b) = 1 := by
    dsimp [dot]
    linear_combination Real.cos b ^ 2 * Real.cos_sq_add_sin_sq a + Real.cos_sq_add_sin_sq b
  exact ⟨h x.1 z.1, h x.2 z.2⟩

@[simp] theorem latitude_zero (x : Param) : latitude x 0 = belt x := by
  simp [latitude, belt]

theorem belt_unit (x : Param) : unitSphereProduct (belt x) := by
  simpa using latitude_unit x 0

@[simp] theorem zs_belt (x : Param) : zs (belt x) = 0 := by simp [belt, zs, dot, eC]

@[simp] theorem zt_belt (x : Param) : zt (belt x) = 0 := by simp [belt, zt, dot, eC]

/-- Every equatorial unit pair admits simultaneous longitude coordinates. -/
theorem exists_belt {p : E} (hp : unitSphereProduct p) (hs : zs p = 0) (ht : zt p = 0) :
    ∃ x, belt x = p := by
  have h₁ : p.1.2.2 = 0 := by simpa [zs, dot, eC] using hs
  have h₂ : p.2.2.2 = 0 := by simpa [zt, dot, eC] using ht
  obtain ⟨a, ha, ha'⟩ := circle_angle (u := p.1.1) (v := p.1.2.1)
    (by simpa [dot, pow_two, h₁] using hp.1)
  obtain ⟨b, hb, hb'⟩ := circle_angle (u := p.2.1) (v := p.2.2.1)
    (by simpa [dot, pow_two, h₂] using hp.2)
  exact ⟨(a, b), by ext <;> simp [belt, ha, ha', hb, hb', h₁, h₂]⟩

theorem dot_belt (x : Param) : dot (belt x).1 (belt x).2 = Real.cos (x.2 - x.1) := by
  simp [belt, dot, Real.cos_sub, mul_comm]

theorem cross_belt (x : Param) : dot eC (cross (belt x).1 (belt x).2) = Real.sin (x.2 - x.1) := by
  simp [belt, dot, cross, eC, Real.sin_sub, mul_comm]

theorem L_belt (x : Param) : L (belt x) = vert (-Real.cos x.1, -Real.cos x.2) := by
  ext <;> simp [L, orbit, belt, vert, cross, eB, eC]

theorem d_latitude_zero (x w : Param) : d w (latitude x) 0 = vert w := by
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Param))
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : Param))
  have h := ((h₁.cos.mul_const (Real.cos x.1)).prodMk
    ((h₁.cos.mul_const (Real.sin x.1)).prodMk h₁.sin)).prodMk
    ((h₂.cos.mul_const (Real.cos x.2)).prodMk
      ((h₂.cos.mul_const (Real.sin x.2)).prodMk h₂.sin))
  rw [d, show fderiv ℝ (latitude x) 0 = _ from h.fderiv]
  simp [vert, eC]

/-- Ambient angular velocity for an arbitrary longitude direction. -/
theorem d_belt (j x : Param) : d j belt x =
    ((-Real.sin x.1 * j.1, Real.cos x.1 * j.1, 0),
     (-Real.sin x.2 * j.2, Real.cos x.2 * j.2, 0)) := by
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
  have hz := hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x
  have h := (h₁.cos.prodMk (h₁.sin.prodMk hz)).prodMk (h₂.cos.prodMk (h₂.sin.prodMk hz))
  rw [d, show fderiv ℝ belt x = _ from h.fderiv]
  simp

theorem d_eU_belt (x : Param) : d eU belt x = Eu (belt x) := by
  simp [d_belt, eU, belt, Eu, cross, eC, zero3]

theorem d_eV_belt (x : Param) : d eV belt x = Ev (belt x) := by
  simp [d_belt, eV, belt, Ev, cross, eC, zero3]

/-- The two angular accelerations are radial in their respective sphere factors. -/
theorem d_d_belt (i j x : Param) : d i (d j belt) x =
    (-(i.1 * j.1) • (belt x).1, -(i.2 * j.2) • (belt x).2) := by
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
  have hz := hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x
  have h := ((h₁.sin.neg.mul_const j.1).prodMk ((h₁.cos.mul_const j.1).prodMk hz)).prodMk
    ((h₂.sin.neg.mul_const j.2).prodMk ((h₂.cos.mul_const j.2).prodMk hz))
  simp only [Pi.neg_apply] at h
  rw [show d j belt = _ from funext (d_belt j), d,
    show fderiv ℝ _ x = _ from h.fderiv]
  ext <;> simp [belt] <;> ring

theorem proj_d_d_belt (i j x : Param) : proj (belt x) (d i (d j belt) x) = 0 := by
  rw [d_d_belt, proj_apply, sub_eq_zero]
  change _ = (dot (belt x).1 (scale3 _ (belt x).1) • (belt x).1,
    dot (belt x).2 (scale3 _ (belt x).2) • (belt x).2)
  rw [dot_scale_right, dot_scale_right, (belt_unit x).1, (belt_unit x).2, mul_one, mul_one]

end Hopf.Ambient.Surface
