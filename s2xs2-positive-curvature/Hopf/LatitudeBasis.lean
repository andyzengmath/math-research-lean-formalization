import Hopf.LatitudeChart

/-!
# The differential of the product latitude chart

In each sphere factor the height component recovers the latitude speed, and projection
onto the unit longitude direction recovers the scaled longitude speed.
-/

noncomputable section

namespace Hopf.Ambient.Latitude
open Surface
open Normal (Space hor ver)

def Nonpolar (y : Space) : Prop := Real.cos y.2.1 ≠ 0 ∧ Real.cos y.2.2 ≠ 0

theorem nonpolar_hor (x : Param) : Nonpolar (hor x) := by
  simp [Nonpolar, hor]

def sphereVelocity (u z a b : ℝ) : V3 ℝ :=
  (-Real.sin u * (Real.cos z * a) - Real.cos u * (Real.sin z * b),
   Real.cos u * (Real.cos z * a) - Real.sin u * (Real.sin z * b),
   Real.cos z * b)

theorem chart_velocity (y v : Space) : d v chart y =
    (sphereVelocity y.1.1 y.2.1 v.1.1 v.2.1, sphereVelocity y.1.2 y.2.2 v.1.2 v.2.2) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) y
  have hu := h.fst.fst
  have hv := h.fst.snd
  have hz := h.snd.fst
  have ht := h.snd.snd
  have h₁ := (hz.cos.mul hu.cos).prodMk ((hz.cos.mul hu.sin).prodMk hz.sin)
  have h₂ := (ht.cos.mul hv.cos).prodMk ((ht.cos.mul hv.sin).prodMk ht.sin)
  rw [d, show fderiv ℝ chart y = _ from (h₁.prodMk h₂).fderiv]
  ext <;> simp [sphereVelocity] <;> ring

private theorem sphere_tangent (u z a b : ℝ) :
    dot (Real.cos z * Real.cos u, Real.cos z * Real.sin u, Real.sin z)
      (sphereVelocity u z a b) = 0 := by
  dsimp [dot, sphereVelocity]
  linear_combination -Real.cos z * Real.sin z * b * Real.cos_sq_add_sin_sq u

theorem tangent (y v : Space) : tangentAt (chart y) (d v chart y) := by
  rw [chart_velocity]
  exact ⟨sphere_tangent _ _ _ _, sphere_tangent _ _ _ _⟩

private def sphereInverse (u z : ℝ) (w : V3 ℝ) : Param :=
  ((-Real.sin u * w.1 + Real.cos u * w.2.1) / Real.cos z, w.2.2 / Real.cos z)

private theorem inverse_velocity {u z : ℝ} (hz : Real.cos z ≠ 0) (a b : ℝ) :
    sphereInverse u z (sphereVelocity u z a b) = (a, b) := by
  apply Prod.ext
  · apply (div_eq_iff hz).2
    dsimp [sphereVelocity]
    linear_combination Real.cos z * a * Real.cos_sq_add_sin_sq u
  · apply (div_eq_iff hz).2
    dsimp [sphereVelocity]
    ring

theorem injective {y : Space} (hy : Nonpolar y) : Function.Injective (fderiv ℝ chart y) := by
  intro v w h
  change d v chart y = d w chart y at h
  rw [chart_velocity, chart_velocity] at h
  have h₁ := congrArg (sphereInverse y.1.1 y.2.1) (congrArg Prod.fst h)
  have h₂ := congrArg (sphereInverse y.1.2 y.2.2) (congrArg Prod.snd h)
  simp only [inverse_velocity hy.1] at h₁
  simp only [inverse_velocity hy.2] at h₂
  obtain ⟨hu₁, hz₁⟩ := Prod.mk.inj h₁
  obtain ⟨hu₂, hz₂⟩ := Prod.mk.inj h₂
  exact Prod.ext (Prod.ext hu₁ hu₂) (Prod.ext hz₁ hz₂)

private theorem velocity_inverse {u z : ℝ} (hz : Real.cos z ≠ 0) {w : V3 ℝ}
    (hw : dot (Real.cos z * Real.cos u, Real.cos z * Real.sin u, Real.sin z) w = 0) :
    sphereVelocity u z (sphereInverse u z w).1 (sphereInverse u z w).2 = w := by
  dsimp [dot] at hw
  ext <;> dsimp [sphereVelocity, sphereInverse] <;> field_simp
  · linear_combination -Real.cos u * hw + Real.cos z * w.1 * Real.cos_sq_add_sin_sq u
  · linear_combination -Real.sin u * hw + Real.cos z * w.2.1 * Real.cos_sq_add_sin_sq u

theorem onto {y : Space} (hy : Nonpolar y) {w : E} (hw : tangentAt (chart y) w) :
    ∃ v, d v chart y = w := by
  let a := sphereInverse y.1.1 y.2.1 w.1
  let b := sphereInverse y.1.2 y.2.2 w.2
  refine ⟨((a.1, b.1), (a.2, b.2)), ?_⟩
  rw [chart_velocity]
  exact Prod.ext (velocity_inverse hy.1 hw.1) (velocity_inverse hy.2 hw.2)

end Hopf.Ambient.Latitude
