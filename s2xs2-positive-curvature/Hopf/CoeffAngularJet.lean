import Hopf.SurfaceScalar

/-!
# Angular calculation for the induced metric coefficient
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Surface

namespace AngularCalculation

/-- Value, two directional derivatives and their mixed derivative at the angular origin. -/
structure Jet (i j : Param) where
  f : Param → ℝ
  val : ℝ
  di : ℝ
  dj : ℝ
  dij : ℝ
  smooth : ContDiffAt ℝ ∞ f 0
  value : f 0 = val
  first : d i f 0 = di
  second : d j f 0 = dj
  mixed : d i (d j f) 0 = dij

namespace Jet

variable {i j : Param}

private theorem d_const (r : ℝ) (b : Param) :
    d b (fun _ : Param ↦ r) = fun _ ↦ 0 := by funext y; simp [d]

def const (r : ℝ) : Jet i j where
  f := fun _ ↦ r
  val := r
  di := 0
  dj := 0
  dij := 0
  smooth := contDiffAt_const
  value := rfl
  first := by simp [d]
  second := by simp [d]
  mixed := by rw [d_const, d_const]

def add (a b : Jet i j) : Jet i j where
  f := fun y ↦ a.f y + b.f y
  val := a.val + b.val
  di := a.di + b.di
  dj := a.dj + b.dj
  dij := a.dij + b.dij
  smooth := a.smooth.add b.smooth
  value := by rw [a.value, b.value]
  first := by rw [d_add (a.smooth.differentiableAt (by simp))
    (b.smooth.differentiableAt (by simp)), a.first, b.first]
  second := by rw [d_add (a.smooth.differentiableAt (by simp))
    (b.smooth.differentiableAt (by simp)), a.second, b.second]
  mixed := by rw [dd_add a.smooth b.smooth, a.mixed, b.mixed]

def scale (r : ℝ) (a : Jet i j) : Jet i j where
  f := fun y ↦ r * a.f y
  val := r * a.val
  di := r * a.di
  dj := r * a.dj
  dij := r * a.dij
  smooth := contDiffAt_const.mul a.smooth
  value := by rw [a.value]
  first := by rw [d_scale (a.smooth.differentiableAt (by simp)), a.first]
  second := by rw [d_scale (a.smooth.differentiableAt (by simp)), a.second]
  mixed := by rw [dd_scale a.smooth, a.mixed]

def mul (a b : Jet i j) : Jet i j where
  f := fun y ↦ a.f y * b.f y
  val := a.val * b.val
  di := a.val * b.di + b.val * a.di
  dj := a.val * b.dj + b.val * a.dj
  dij := a.val * b.dij + b.dj * a.di + (b.val * a.dij + a.dj * b.di)
  smooth := a.smooth.mul b.smooth
  value := by rw [a.value, b.value]
  first := by rw [d_mul (a.smooth.differentiableAt (by simp))
    (b.smooth.differentiableAt (by simp)), a.value, b.value, a.first, b.first]
  second := by rw [d_mul (a.smooth.differentiableAt (by simp))
    (b.smooth.differentiableAt (by simp)), a.value, b.value, a.second, b.second]
  mixed := by rw [dd_mul a.smooth b.smooth, a.value, b.value, a.first, b.first,
    a.second, b.second, a.mixed, b.mixed]

def inv (a : Jet i j) (hn : a.val ≠ 0) : Jet i j := by
  let g := fun y ↦ (a.f y)⁻¹
  have h0 : a.f 0 ≠ 0 := a.value ▸ hn
  have hg : ContDiffAt ℝ ∞ g 0 := a.smooth.inv h0
  have eq : (fun y ↦ a.f y * g y) =ᶠ[𝓝 0] fun _ ↦ 1 :=
    (a.smooth.continuousAt.eventually_ne h0).mono fun y hy ↦ mul_inv_cancel₀ hy
  have first (b : Param) : d b g 0 = -a.val⁻¹^2 * d b a.f 0 := by
    have h := d_congr eq b
    rw [d_mul (a.smooth.differentiableAt (by simp)) (hg.differentiableAt (by simp))] at h
    rw [show g 0 = a.val⁻¹ by simp [g, a.value], a.value] at h
    simp only [d_const] at h
    field_simp [hn] at h ⊢
    linear_combination h
  refine ⟨g, a.val⁻¹, -a.val⁻¹^2 * a.di, -a.val⁻¹^2 * a.dj,
    2*a.val⁻¹^3*a.di*a.dj - a.val⁻¹^2*a.dij, hg, by simp [g, a.value],
    by rw [first, a.first], by rw [first, a.second], ?_⟩
  have h := dd_congr eq i j
  rw [dd_mul a.smooth hg, first i, first j, a.first, a.second, a.mixed] at h
  rw [show g 0 = a.val⁻¹ by simp [g, a.value], a.value] at h
  simp only [d_const] at h
  field_simp [hn] at h ⊢
  linear_combination h

def linear (P X : ℝ) : Jet i j := by
  let L := (P • ContinuousLinearMap.fst ℝ ℝ ℝ) + (X • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have he (a y : Param) : d a L y = P*a.1 + X*a.2 := by rw [d, L.fderiv]; rfl
  exact ⟨L, 0, P*i.1 + X*i.2, P*j.1 + X*j.2, 0, L.contDiff.contDiffAt, map_zero _,
    he .., he .., by rw [show d j L = _ from funext (he j)]; simp [d]⟩

end Jet
end AngularCalculation
end Hopf.Ambient.Reduction.Auxiliary
