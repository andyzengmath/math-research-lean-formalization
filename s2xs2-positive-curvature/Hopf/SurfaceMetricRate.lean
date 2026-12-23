import Hopf.SurfaceTurnRate

/-!
# The second derivatives of the induced metric
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

variable {w : Param → Param} {x : Param}

attribute [local irreducible] g gForm baseForm perturb initial lieForm

private theorem vert_linear (a q : Param) :
    d a (fun z : Param ↦ z.2) q = a.2 :=
  DFunLike.congr_fun (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).fderiv a

private theorem dd_linear (a : Param) :
    d a (d eV (fun z : Param ↦ z.2)) 0 = 0 := by
  rw [show d eV (fun z : Param ↦ z.2) = fun _ ↦ eV.2 from funext (vert_linear eV)]
  simp [d]

private theorem dd_quadratic {f p h : Param → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hp : ContDiffAt ℝ ∞ p 0)
    (hh : ContDiffAt ℝ ∞ h 0) (a : Param) :
    d a (d eV (fun z ↦ f z + z.2 * (p z + z.2 * h z))) 0 =
      d a (d eV f) 0 + d a p 0 + a.2 * (d eV p 0 + 2 * h 0) := by
  have hs : ContDiffAt ℝ ∞ (fun z : Param ↦ z.2) 0 := contDiffAt_snd
  have hq := hp.add (hs.mul hh)
  rw [dd_add hf (hs.mul hq), dd_mul hs hq, dd_linear]
  simp only [Prod.snd_zero, zero_mul, zero_add, mul_zero, add_zero,
    d_add (hp.differentiableAt (by simp)) ((hs.mul hh).differentiableAt (by simp)),
    d_mul (hs.differentiableAt (by simp)) (hh.differentiableAt (by simp)),
    vert_linear, eV]
  ring

private def qFamily (t : ℝ) (P : Family) (i j q y : Param) : ℝ :=
  qTerm t (P q y) (d i (P q) y) (d j (P q) y)

private theorem smooth_qFamily (t : ℝ) {P : Family}
    (hp : ContDiff ℝ ∞ (Function.uncurry P)) (hz : P 0 = belt) (i j y : Param) :
    ContDiffAt ℝ ∞ (fun q ↦ qFamily t P i j q y) 0 := by
  have hw := family_smooth hp 0 y
  have h₁ := column_smooth hp i 0 y
  have h₂ := column_smooth hp j 0 y
  have hd := (denominator_pos _ (belt_unit y)).ne'
  rw [← hz] at hd
  unfold qFamily qTerm lam L
  fun_prop (disch := assumption)

private theorem metric_polynomial (t : ℝ) (P : Family) (i j q y : Param) :
    metricOn t P i j q y =
      onFamily (baseForm t) P i j q y + q.2 *
        (onFamily (perturb t) P i j q y + q.2 * qFamily t P i j q y) := by
  rw [metricOn, induced, onFamily, onFamily, base_apply, perturb_apply, qFamily, pTensor, g,
    deformed]
  ring

/-- The first column variation and the pure metric perturbations have the
same spatial weight in both derivatives. -/
theorem rate_formula (t : ℝ) (hw : ContDiff ℝ ∞ w) (a i j y : Param) :
    let P := moving x w
    let N := field P a
    entryRate t P a eV i j y =
      -offset x y * pullRate (lieForm t) N i j y -
        i.1 * crossRate t N j y - j.1 * crossRate t N i y +
        pullRate (perturb t) N i j y +
        a.2 * (pullRate (perturb t) (field P eV) i j y +
          2 * qTerm t (belt y) (d i belt y) (d j belt y)) := by
  have hp := moving_smooth x hw
  have hz := moving_zero x w
  have ha : ContDiffAt ℝ ∞ (perturb t) (belt y) :=
    smooth_perturb contDiffAt_const contDiffAt_id (belt_unit y)
  have hb := smooth_base_at t (belt_unit y)
  dsimp only
  simp only [entryRate, metric_polynomial]
  rw [dd_quadratic (onFamily_smooth hb hp hz i j) (onFamily_smooth ha hp hz i j)
      (smooth_qFamily t hp hz i j y), base_rate t hw, d_onFamily ha hp hz,
    d_onFamily ha hp hz, qFamily, hz]

theorem pullRate_perturb (t : ℝ) (N : Param → E) (i j y : Param) :
    pullRate (perturb t) N i j y =
      fderiv ℝ (perturb t) (belt y) (N y) (d i belt y) (d j belt y) := by
  simp [pullRate, perturb_zero t (zs_belt y) (zt_belt y)]

end Hopf.Ambient.Surface
