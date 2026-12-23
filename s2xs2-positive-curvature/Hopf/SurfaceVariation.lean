import Hopf.SurfaceRegularity
import Hopf.SurfaceScalar

/-!
# Mixed Gauss variation on the equator

The numerator and the first derivatives of the sectional curvature
vanish at the center. Multiplication by the Gram determinant avoids
differentiating its reciprocal. The factor sixteen comes from dividing
eighteen by the equatorial Gram determinant.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

attribute [local irreducible] g gForm chartMetric covariant induced sectionValue

variable {P : Family} {x : Param} {t : ℝ}

private theorem dd_bend (ht : Admissible t 0)
    (hp : ContDiffAt ℝ ∞ (Function.uncurry P) (0,x)) (hz : P 0 = belt) (a b : Param) :
    d a (d b (fun q : Param ↦
      bend (gForm t q.2 (P q x)) (covariant t q.2 (P q) x) eU eV)) 0 =
    speedPair (gForm t 0 (belt x)) (speed t P x a) (speed t P x b) := by
  have h : unitSphereProduct (P 0 x) := hz.symm ▸ belt_unit x
  have hA : ContDiffAt ℝ ∞ (fun q : Param ↦ gForm t q.2 (P q x)) 0 :=
    smooth_gForm contDiffAt_const contDiffAt_snd (fixed_angle hp) h
  have s := smooth_covariant ht hp hz
  have z (i j : Param) (hi : i = eU ∨ i = eV) (hj : j = eU ∨ j = eV) :
      covariant t (0 : Param).2 (P 0) x i j = 0 := by
    rw [hz]
    exact covariant_belt ht x i j hi hj
  have huu := z eU eU (.inl rfl) (.inl rfl)
  have huv := z eU eV (.inl rfl) (.inr rfl)
  have hvv := z eV eV (.inr rfl) (.inr rfl)
  unfold bend
  rw [dd_sub ((hA.clm_apply (s eU eV)).clm_apply (s eU eV))
    ((hA.clm_apply (s eU eU)).clm_apply (s eV eV)),
    dd_pair_zero hA (s eU eV) (s eU eV) huv huv,
    dd_pair_zero hA (s eU eU) (s eV eV) huu hvv, hz]
  rfl

theorem dd_curl (hp : ContDiffAt ℝ ∞ (Function.uncurry P) (0,x))
    (hz : P 0 = belt) (t : ℝ) (a b : Param) :
    d a (d b (fun q : Param ↦ curl eU eV (induced t q.2 (P q)) x)) 0 =
      curl eU eV (entryRate t P a b) x := by
  have sm := smooth_metricOn hp hz t
  let U := metricOn t P eU eU
  let V := metricOn t P eV eV
  let W := metricOn t P eU eV
  have hU := fixed_angle (smooth_dd_right (sm eU eU) eV eV)
  have hV := fixed_angle (smooth_dd_right (sm eV eV) eU eU)
  have hW := fixed_angle (smooth_dd_right (sm eU eV) eU eV)
  change d a (d b (fun q ↦ d eV (d eV (U q)) x + d eU (d eU (V q)) x -
    2 * d eU (d eV (W q)) x)) 0 = _
  dsimp only at hU hV hW
  rw [dd_sub (hU.add hV) (contDiffAt_const.mul hW), dd_add hU hV, dd_scale hW,
    dd_swap (sm eU eU), dd_swap (sm eV eV), dd_swap (sm eU eV)]
  rfl

private theorem smooth_curl (hp : ContDiffAt ℝ ∞ (Function.uncurry P) (0,x))
    (hz : P 0 = belt) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun q : Param ↦ curl eU eV (induced t q.2 (P q)) x) 0 := by
  have s := smooth_metricOn hp hz t
  exact ((fixed_angle (smooth_dd_right (s eU eU) eV eV)).add
    (fixed_angle (smooth_dd_right (s eV eV) eU eU))).sub
      (contDiffAt_const.mul (fixed_angle (smooth_dd_right (s eU eV) eU eV)))

private theorem smooth_bend (ht : Admissible t 0)
    (hp : ContDiffAt ℝ ∞ (Function.uncurry P) (0,x)) (hz : P 0 = belt) :
    ContDiffAt ℝ ∞ (fun q : Param ↦
      bend (gForm t q.2 (P q x)) (covariant t q.2 (P q) x) eU eV) 0 := by
  have h : unitSphereProduct (P 0 x) := hz.symm ▸ belt_unit x
  have hA : ContDiffAt ℝ ∞ (fun q : Param ↦ gForm t q.2 (P q x)) 0 :=
    smooth_gForm contDiffAt_const contDiffAt_snd (fixed_angle hp) h
  have s := smooth_covariant ht hp hz
  exact ((hA.clm_apply (s eU eV)).clm_apply (s eU eV)).sub
    ((hA.clm_apply (s eU eU)).clm_apply (s eV eV))

/-- A moving parametrization need only represent the section near the base parameter. -/
theorem dd_section (ht : Admissible t 0)
    (hp : ContDiffAt ℝ ∞ (Function.uncurry P) (0,x)) (hz : P 0 = belt)
    {f : Param → ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (he : ∀ᶠ q in 𝓝 (0 : Param),
      f q = 18 * (surfaceNum t q.2 (P q) x / surfaceArea t q.2 (P q) x))
    (a b : Param) (h0 : f 0 = 0) (ha : d a f 0 = 0) (hb : d b f 0 = 0) :
    d a (d b f) 0 = 16 * (-curl eU eV (entryRate t P a b) x / 2 +
      speedPair (gForm t 0 (belt x)) (speed t P x a) (speed t P x b)) := by
  let A := fun q : Param ↦ surfaceArea t q.2 (P q) x
  let C := fun q : Param ↦ curl eU eV (induced t q.2 (P q)) x
  let B := fun q : Param ↦ bend (gForm t q.2 (P q x)) (covariant t q.2 (P q) x) eU eV
  have hA : ContDiffAt ℝ ∞ A 0 := smooth_surfaceArea hp hz t
  have hC : ContDiffAt ℝ ∞ C 0 := smooth_curl hp hz t
  have hB : ContDiffAt ℝ ∞ B 0 := smooth_bend ht hp hz
  have h9 : A 0 = 9/8 := by
    change surfaceArea t 0 (P 0) x = _
    rw [hz, surfaceArea_belt]
  have eq : (fun q ↦ f q * A q) =ᶠ[𝓝 0] fun q ↦ 18 * B q - 9 * C q := by
    filter_upwards [he,
      hA.continuousAt.eventually_ne (show A 0 ≠ 0 by rw [h9]; norm_num)] with q h hn
    rw [h, surfaceNum]
    change 18 * ((-C q / 2 + B q) / A q) * A q = _
    rw [mul_assoc, div_mul_cancel₀ _ hn]
    ring
  have de := dd_congr eq a b
  rw [dd_mul hf hA, h0, ha, hb, h9, dd_sub (contDiffAt_const.mul hB)
    (contDiffAt_const.mul hC), dd_scale hB, dd_scale hC] at de
  rw [← dd_curl hp hz, ← dd_bend ht hp hz]
  change _ = 16 * (-d a (d b C) 0 / 2 + d a (d b B) 0)
  linarith only [de]

end Hopf.Ambient.Surface
