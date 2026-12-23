import Hopf.CoeffBend
import Hopf.CoeffFields
import Hopf.CoeffLine
import Hopf.CoeffLowerChart
import Hopf.RemarkValid
import Hopf.SurfaceTurn

/-!
# Lowering the pure slope variation of the angular acceleration
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Cheeger.Parametric Deformation Slope Surface

private theorem normal_weight_rate {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0)
    (h : 2 + f 0 ≠ 0) :
    HasDerivAt (fun t ↦ nWeight (f t)) (-a * nWeight (f 0)^2) 0 := by
  have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div (hf.const_add 2) h
  apply hd.congr_deriv
  simp only [nWeight, zero_mul, one_mul, zero_sub, div_eq_mul_inv, inv_pow]

private theorem half_across_rate {z : Anchor} (hz : z ∈ anchors) (i n w : Param) :
    fderiv ℝ half z.1 (along z i) (across z n) (across z w) =
      2 * i.2 * (-sAxis z * nWeight (cAxis z)^2 * n.1*w.1 +
        sAxis z * nWeight (-cAxis z)^2 * n.2*w.2) := by
  have hs : ContDiffAt ℝ ∞ half z.1 :=
    (contDiffAt_const (c := (1/2 : ℝ))).smul
      (smooth_metric contDiffAt_const contDiffAt_id (by norm_num : (0 : ℝ) ≤ 1))
  have L := ((line_tensor hz hs i).clm_apply (hasDerivAt_const (0 : ℝ) (across z n))).clm_apply
    (hasDerivAt_const (0 : ℝ) (across z w))
  have same (t : ℝ) :
      half (angleLine z i t).1 (across z n) (across z w) =
        normalPair (cAxis (angleLine z i t)) n w := half_across (angleLine_mem hz i t) n w
  simp only [same, map_zero, add_zero] at L
  obtain ⟨lo,hi⟩ := abs_le.mp (cAxis_abs hz)
  have hc := (line_rates hz i).1
  have U := normal_weight_rate hc (by simp only [angleLine_zero]; linarith)
  have V := normal_weight_rate hc.neg (by simp only [Pi.neg_apply, angleLine_zero]; linarith)
  have R := ((U.mul_const n.1).mul_const w.1).fun_add ((V.mul_const n.2).mul_const w.2)
  apply (L.unique R).trans
  simp only [Pi.neg_apply, angleLine_zero]
  ring

/-- The first-kind normal connection coefficient with one angular input. -/
theorem Regular.connection_lower {g : Field} (h : Regular g) {z : Anchor} (hz : z ∈ anchors)
    (i n w : Param) :
    half z.1 (gamma (chartOf g 0 z.1) 0 (along z i) (across z n)) (across z w) =
      connectionEntry (cAxis z) (sAxis z) i n w := by
  obtain ⟨b,hb,pos⟩ := h.positive
  have ha := pos 0 (by simpa using hb) _ hz.1
  have eq := h.gamma_lower hz.1 ha (along_tangent z i) (across_tangent hz n) (across_tangent hz w)
  rw [h.zero, axis_disjoint, map_zero, zero_apply, zero_add, lower_apply,
    half_across_rate hz, half_mixed hz, half_mixed hz] at eq
  apply eq.trans
  unfold connectionEntry spinWeight halfMixed
  ring

private theorem tilt_velocity {g : Field} (h : Regular g) {z : Anchor} (hz : z ∈ anchors)
    (ha : Positive (chartOf g 0 z.1 0)) (v : Four) (i j : Param) :
    let G := gamma (chartOf g 0 z.1) 0
    d eV (fun p ↦ rayAccel g z v p i j) 0 =
      G (along z i) (across z (graphTilt v j)) + G (along z j) (across z (graphTilt v i)) := by
  let H (q : Param) := chartOf g q.1 z.1
  let G := gamma (chartOf g 0 z.1) 0
  have hh : ContDiffAt ℝ ∞ (Function.uncurry H) (0,0) :=
    h.joint contDiffAt_fst contDiffAt_const hz.1
  have hcol (k : Param) : ContDiffAt ℝ ∞ (fun q : Param ↦ graphColumn z v q.2 k) 0 :=
    contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_const)
  have hd : ContDiffAt ℝ ∞ (fun q ↦ rayAccel g z v q i j) 0 :=
    ((smooth_symbol hh ha).clm_apply (hcol i)).clm_apply (hcol j)
  have hc (k : Param) : HasDerivAt (fun t ↦ graphColumn z v t k) (across z (graphTilt v k)) 0 := by
    simpa [graphColumn] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (across z (graphTilt v k))).const_add (along z k)
  have rate := ((hasDerivAt_const (0 : ℝ) G).clm_apply (hc i)).clm_apply (hc j)
  have sym (u w : E) : G u w = G w u :=
    christoffel_symm _ (derivative_symm ((h.chart_smooth 0 z.1 hz.1).differentiable (by simp) 0)
      (h.chart_symm 0 z.1 hz.1)) u w
  rw [partialV (hd.differentiableAt (by simp))]
  change deriv (fun t ↦ G (graphColumn z v t i) (graphColumn z v t j)) 0 = _
  rw [rate.deriv]
  simp only [zero_apply, zero_add, graphColumn_zero]
  rw [sym (across z _) (along z j), add_comm]

/-- Vary the two graph columns at fixed metric time and pair with an arbitrary normal. -/
theorem Regular.tilt_lower {g : Field} (h : Regular g) {z : Anchor} (hz : z ∈ anchors)
    (v : Four) (i j n : Param) :
    let T := d eV (fun p ↦ rayAccel g z v p i j) 0
    tangentAt z.1 T ∧
      half z.1 T (across z n) = tiltPair (cAxis z) (sAxis z) v i j n := by
  obtain ⟨b,hb,pos⟩ := h.positive
  have ha := pos 0 (by simpa using hb) _ hz.1
  dsimp only
  rw [tilt_velocity h hz ha]
  constructor
  · have ht (k l : Param) := h.gamma_tangent hz.1 ha (along z k) (across z (graphTilt v l))
    apply tangent_of_radial_zero hz.1
    rw [map_add, radial_zero (ht i j), radial_zero (ht j i), add_zero]
  · rw [map_add, add_apply, h.connection_lower hz, h.connection_lower hz, tiltPair]

end Hopf.Ambient.Reduction.Auxiliary
