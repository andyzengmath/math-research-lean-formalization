import Hopf.LabelDerivative

/-!
# Shape of one label in the two torus directions

The third argument of the lowered shape may be any ambient vector.
-/

noncomputable section

namespace Hopf.Ambient.Deformation

private theorem dotCrossPair (a b c d : V3 ℝ) :
    dot (cross a b) (cross c d) = dot a c * dot b d - dot a d * dot b c := by
  simp only [dot, cross]
  ring

private theorem dotSmulRight (t : ℝ) (a b : V3 ℝ) : dot a (t • b) = t * dot a b :=
  dot_scale_right t a b

private theorem dotSmulLeft (t : ℝ) (a b : V3 ℝ) : dot (t • a) b = t * dot a b := by
  rw [dot_comm, dotSmulRight, dot_comm b]

private theorem dotAddLeft (a b c : V3 ℝ) : dot (a + b) c = dot a c + dot b c := by
  change dot (add3 a b) c = _
  rw [dot_comm, dot_add_right, dot_comm c a, dot_comm c b]

private theorem dotZeroR (a : V3 ℝ) : dot a zero3 = 0 := by simp [dot, zero3]
private theorem dotZeroL (a : V3 ℝ) : dot zero3 a = 0 := by rw [dot_comm, dotZeroR]

private theorem crossZeroR (a : V3 ℝ) : cross a zero3 = zero3 := by simp [cross, zero3]

private theorem dotCrossSelf (a b : V3 ℝ) : dot (cross a b) b = 0 := by
  simp only [dot, cross]
  ring

private theorem dotSelfCross (a b : V3 ℝ) : dot a (cross a b) = 0 := by
  simp only [dot, cross]
  ring

private theorem normalAxis {m x y : V3 ℝ} (hm : dot m m = 1)
    (hx : dot m x = 0) (hy : dot m y = 0) : cross x y = dot m (cross x y) • m := by
  have h : dot m m • cross x y =
      dot m (cross x y) • m + dot m x • cross m y + dot m y • cross x m := by
    ext <;> simp [cross, dot] <;> ring
  simpa only [hm, hx, hy, one_smul, zero_smul, add_zero] using h

private theorem angularChangeC (p : E) (m : V3 ℝ) :
    changeC p (torusU p m) = dot m (cross p.1 p.2) ∧
    changeC p (torusV p m) = -(dot m (cross p.1 p.2)) := by
  constructor <;> simp [changeC, torusU, torusV, dot, cross, zero3] <;> ring

private theorem angularChangeAxis {p : E} {m : V3 ℝ}
    (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) :
    changeAxis p (torusU p m) = -(dot p.1 p.2) • m ∧
    changeAxis p (torusV p m) = dot p.1 p.2 • m := by
  have hu : changeAxis p (torusU p m) = dot m p.2 • p.1 - dot p.1 p.2 • m := by
    ext <;> simp [changeAxis, torusU, dot, cross, zero3] <;> ring
  have hv : changeAxis p (torusV p m) = dot p.1 p.2 • m - dot m p.1 • p.2 := by
    ext <;> simp [changeAxis, torusV, dot, cross, zero3] <;> ring
  exact ⟨by simpa only [hy, zero_smul, zero_sub, neg_smul] using hu,
    by simpa only [hx, zero_smul, sub_zero] using hv⟩

private theorem axisAgainstTurns {p : E} {m : V3 ℝ} (hp : unitSphereProduct p)
    (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) (w : E) :
    dot (changeAxis p w) (cross m p.1) = dot p.1 p.2 * dot m w.1 - dot m w.2 ∧
    dot (changeAxis p w) (cross m p.2) = dot m w.1 - dot p.1 p.2 * dot m w.2 := by
  constructor <;>
    simp only [changeAxis, dotAddLeft, dotCrossPair, dot_comm w.1 m, dot_comm w.2 m,
      dot_comm p.1 m, dot_comm p.2 m, dot_comm p.2 p.1, hx, hy, hp.1, hp.2] <;> ring

/-- The three shape entries on the angular basis, evaluated on any ambient vector. -/
theorem shape_values (e : V3 ℝ) {p : E} {m : V3 ℝ}
    (hp : unitSphereProduct p) (hm : dot m m = 1)
    (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) (w : E) :
    let u := torusU p m
    let v := torusV p m
    let C := dot p.1 p.2
    let r := dot m w.1
    let s := dot m w.2
    let μ := dot e m
    shape e p u u w = μ * (shapeA C * r + shapeB C * s) ∧
      shape e p u v w = μ * (shapeY C * r - shapeY C * s) ∧
      shape e p v v w = μ * (-shapeB C * r - shapeA C * s) := by
  let S := dot m (cross p.1 p.2)
  have axis : cross p.1 p.2 = S • m := normalAxis hm hx hy
  have sinSq : S ^ 2 = 1 - (dot p.1 p.2) ^ 2 := by
    have h := dotCrossPair p.1 p.2 p.1 p.2
    rw [axis, dotSmulLeft, dotSmulRight, hm, hp.1, hp.2, dot_comm p.2 p.1] at h
    linarith only [h]
  obtain ⟨huC, hvC⟩ := angularChangeC p m
  change changeC p (torusU p m) = S at huC
  change changeC p (torusV p m) = -S at hvC
  obtain ⟨huAxis, hvAxis⟩ := angularChangeAxis hx hy
  obtain ⟨hwu, hwv⟩ := axisAgainstTurns hp hx hy w
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [shape, dLabel, dSym, symProd, dNuX, dNuY, nuX, nuY, rhoX, rhoY,
      axis, huC, hvC, huAxis, hvAxis, dotSmulLeft, shapeA, shapeB, shapeY] <;>
    simp only [torusU, torusV, hwu, hwv, dotZeroR, dotZeroL, crossZeroR, dotCrossSelf,
      dotSelfCross, mul_zero, zero_mul, zero_add, add_zero, sub_zero, zero_sub] <;>
    simp only [dotCrossPair, dot_comm p.1 m, dot_comm p.2 m, hx, hy, hp.1, hp.2] <;>
    ring_nf <;> rw [sinSq] <;> ring

end Hopf.Ambient.Deformation
