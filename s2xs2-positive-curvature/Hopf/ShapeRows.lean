import Hopf.ShapeContraction

/-!
# The two signed labels and their angular derivatives

Use the two components of a vector against the common normal as
arguments. The second label changes both the cosine and the sign
on the second normal component.
-/

noncomputable section
namespace Hopf.Ambient.Deformation

def rowX (μ ν C r s : ℝ) : ℝ :=
  (μ*shapeA C + ν*shapeA (-C))*r + (μ*shapeB C - ν*shapeB (-C))*s

def rowY (μ ν C r s : ℝ) : ℝ :=
  (μ*shapeY C + ν*shapeY (-C))*r + (-μ*shapeY C + ν*shapeY (-C))*s

def rowZ (μ ν C r s : ℝ) : ℝ :=
  (-μ*shapeB C - ν*shapeB (-C))*r + (-μ*shapeA C + ν*shapeA (-C))*s

def rateX (μ ν C r s : ℝ) : ℝ :=
  (μ*(-2-6*C) - ν*(-2+6*C))*r + (μ*(3+4*C) + ν*(3-4*C))*s

def rateY (μ ν C r s : ℝ) : ℝ :=
  (μ*(3+5*C) - ν*(3-5*C))*r + (-μ*(3+5*C) - ν*(3-5*C))*s

def rateZ (μ ν C r s : ℝ) : ℝ :=
  (-μ*(3+4*C) + ν*(3-4*C))*r + (-μ*(-2-6*C) - ν*(-2+6*C))*s

private theorem shape_derivatives {c : ℝ → ℝ} {k : ℝ} (hc : HasDerivAt c k 0) :
    HasDerivAt (fun w ↦ shapeA (c w)) (k*(-2-6*c 0)) 0 ∧
      HasDerivAt (fun w ↦ shapeB (c w)) (k*(3+4*c 0)) 0 ∧
      HasDerivAt (fun w ↦ shapeY (c w)) (k*(3+5*c 0)) 0 := by
  have a := hasDerivAt_const (0 : ℝ) (1 : ℝ)
  refine ⟨?_, ?_, ?_⟩
  · apply ((a.sub (hc.const_mul 2)).sub ((hc.pow 2).const_mul 3)).congr_deriv
    ring
  · apply ((hc.const_mul 3).add ((hc.pow 2).const_mul 2)).congr_deriv
    ring
  · apply ((hc.mul ((hc.const_mul 5).const_add 6)).div_const 2).congr_deriv
    ring

theorem row_derivatives (μ ν : ℝ) {c r s : ℝ → ℝ} {k : ℝ} (hc : HasDerivAt c k 0)
    (hr : HasDerivAt r 0 0) (hs : HasDerivAt s 0 0) :
    HasDerivAt (fun w ↦ rowX μ ν (c w) (r w) (s w)) (k * rateX μ ν (c 0) (r 0) (s 0)) 0 ∧
    HasDerivAt (fun w ↦ rowY μ ν (c w) (r w) (s w)) (k * rateY μ ν (c 0) (r 0) (s 0)) 0 ∧
    HasDerivAt (fun w ↦ rowZ μ ν (c w) (r w) (s w)) (k * rateZ μ ν (c 0) (r 0) (s 0)) 0 := by
  obtain ⟨a, b, y⟩ := shape_derivatives hc
  obtain ⟨d, e, t⟩ := shape_derivatives hc.neg
  refine ⟨?_, ?_, ?_⟩
  · have p := ((a.const_mul μ).add (d.const_mul ν)).mul hr
    have q := ((b.const_mul μ).sub (e.const_mul ν)).mul hs
    apply (p.add q).congr_deriv
    simp only [rateX, Pi.neg_apply]
    ring
  · have p := ((y.const_mul μ).add (t.const_mul ν)).mul hr
    have q := ((y.const_mul (-μ)).add (t.const_mul ν)).mul hs
    apply (p.add q).congr_deriv
    simp only [rateY, Pi.neg_apply]
    ring
  · have p := ((b.const_mul (-μ)).sub (e.const_mul ν)).mul hr
    have q := ((a.const_mul (-μ)).add (d.const_mul ν)).mul hs
    apply (p.add q).congr_deriv
    simp only [rateZ, Pi.neg_apply]
    ring

theorem lower_rows {z : Anchor} (hz : z ∈ anchors) (w : E) :
    let C := dot z.1.1 z.1.2
    let μ := dot eA z.2
    let ν := dot eB z.2
    let r := dot z.2 w.1
    let s := dot z.2 w.2
    let K := fderiv ℝ (timeBlock 0 z.1) 0
    let U := torusU z.1 z.2
    let V := torusV z.1 z.2
    lower K U U w = rowX μ ν C r s ∧ lower K U V w = rowY μ ν C r s ∧
      lower K V V w = rowZ μ ν C r s := by
  obtain ⟨a, b, d⟩ := normal_columns hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  have h := angularGamma_lower admissible_zero hz.1
  simp only [h] at a b d
  exact ⟨a w, b w, d w⟩

end Hopf.Ambient.Deformation
