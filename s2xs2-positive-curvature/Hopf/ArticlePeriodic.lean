import Hopf.NormalChart
import Hopf.TubeCalculus
import Hopf.LimitCalculus

/-!
# The integral of the linearized intrinsic curvature on the flat torus
-/

noncomputable section

open MeasureTheory
open scoped ContDiff Topology

namespace Hopf.Ambient.Article
open Surface

/-- A field on the angular parameter plane descends to the product of angle circles. -/
def AngularPeriodic {E : Type*} (f : Param → E) : Prop :=
  Function.Periodic f (2 * Real.pi, 0) ∧ Function.Periodic f (0, 2 * Real.pi)

private theorem contDiff_d {f : Param → ℝ} (hf : ContDiff ℝ ∞ f) (a : Param) :
    ContDiff ℝ ∞ (d a f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ smooth_d hf.contDiffAt a

private theorem periodic_d {f : Param → ℝ} {p : Param} (hf : Function.Periodic f p)
    (a : Param) : Function.Periodic (d a f) p := by
  intro x
  unfold d
  rw [← fderiv_comp_add_right (f := f) p, hf.funext]

private theorem slice_integrable {E : Type*} [NormedAddCommGroup E] {g : Param → E}
    (hg : Continuous g) (u T : ℝ) : IntervalIntegrable (fun v ↦ g (u, v)) volume 0 T :=
  (hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

private theorem integral_dV {f : Param → ℝ} {T : ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (0, T)) (u : ℝ) :
    (∫ v in 0..T, d eV f (u, v)) = 0 := by
  have hd (v : ℝ) : HasDerivAt (fun t ↦ f (u, t)) (d eV f (u, v)) v :=
    ((hf.differentiable (by simp) (u, v)).hasFDerivAt.comp v
      (hasFDerivAt_prodMk_right u v)).hasDerivAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hd v)
    (slice_integrable (contDiff_d hf eV).continuous u T), sub_eq_zero]
  simpa using hp (u, 0)

private theorem hasDerivAt_integral_dU {f : Param → ℝ} (hf : ContDiff ℝ ∞ f) (u T : ℝ) :
    HasDerivAt (fun x ↦ ∫ v in 0..T, f (x, v)) (∫ v in 0..T, d eU f (u, v)) u := by
  let L := fun x : Param ↦ (fderiv ℝ f x).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
  have hL : Continuous L := (hf.continuous_fderiv (by simp)).clm_comp continuous_const
  have hpartial (x v : ℝ) : fderiv ℝ (fun y ↦ f (y, v)) x = L (x, v) :=
    ((hf.differentiable (by simp) (x, v)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left x v)).fderiv
  have h := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (f := fun x v ↦ f (x, v)) (a := 0) (b := T) (x₀ := u) (μ := volume)
    Filter.univ_mem (hf.of_le (show 1 ≤ ∞ by simp)).contDiffOn).hasDerivAt
  simp only [hpartial] at h
  rw [ContinuousLinearMap.intervalIntegral_apply (slice_integrable hL u T) 1] at h
  exact h

private theorem integral_dU {f : Param → ℝ} {T : ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (T, 0)) :
    (∫ u in 0..T, ∫ v in 0..T, d eU f (u, v)) = 0 := by
  have hc : Continuous (fun u ↦ ∫ v in 0..T, d eU f (u, v)) :=
    ((contDiff_d hf eU).parametric_intervalIntegral).continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_integral_dU hf u T) (hc.intervalIntegrable _ _), sub_eq_zero]
  exact intervalIntegral.integral_congr fun v _ ↦ by simpa using hp (0, v)

/-- The periodic second derivatives in the angular curl integrate to zero over one period square. -/
theorem integral_angularCurl {a b c : Param → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (pa : AngularPeriodic a) (pb : AngularPeriodic b) (pc : AngularPeriodic c) :
    (∫ u in 0..2 * Real.pi, ∫ v in 0..2 * Real.pi, angularCurl a b c (u, v)) = 0 := by
  let F := fun x ↦ d eU c x - 2 * d eV b x
  have hC := contDiff_d hc eU
  have hB := contDiff_d hb eV
  have hF : ContDiff ℝ ∞ F := hC.sub (contDiff_const.mul hB)
  have pF : Function.Periodic F (2 * Real.pi, 0) := by
    intro x
    simp only [F, periodic_d pc.1 eU x, periodic_d pb.1 eV x]
  have hcurl (x : Param) : angularCurl a b c x = d eV (d eV a) x + d eU F x := by
    have hDx := hC.differentiable (by simp) x
    have hBx := hB.differentiable (by simp) x
    dsimp only [angularCurl, F]
    rw [d_sub hDx (hBx.const_mul 2), d_scale hBx]
    ring
  have inner (u : ℝ) : (∫ v in 0..2 * Real.pi, angularCurl a b c (u, v)) =
      ∫ v in 0..2 * Real.pi, d eU F (u, v) := by
    simp only [hcurl]
    rw [intervalIntegral.integral_add
      (slice_integrable (contDiff_d (contDiff_d ha eV) eV).continuous u _)
      (slice_integrable (contDiff_d hF eU).continuous u _),
      integral_dV (contDiff_d ha eV) (periodic_d pa.2 eV), zero_add]
  simp_rw [inner]
  exact integral_dU hF pF

/-- The intrinsic first variation of twice Gaussian curvature has zero integral. -/
theorem integral_firstVariation_angularCurl {a b c : Param → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (pa : AngularPeriodic a) (pb : AngularPeriodic b) (pc : AngularPeriodic c) :
    (∫ u in 0..2 * Real.pi, ∫ v in 0..2 * Real.pi,
      -Normal.κ / 2 * angularCurl a b c (u, v)) = 0 := by
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_angularCurl ha hb hc pa pb pc, mul_zero]

/-- Tensor form, assuming smoothness and periodicity along the lifted torus. -/
theorem integral_firstVariation_curlQ {Q : Normal.Tensor}
    (hQ : ContDiff ℝ ∞ (Q ∘ Normal.hor)) (pQ : AngularPeriodic (Q ∘ Normal.hor)) :
    (∫ u in 0..2 * Real.pi, ∫ v in 0..2 * Real.pi,
      -Normal.κ / 2 * Normal.curlQ Q (u, v)) = 0 := by
  have hs (i j : Param) : ContDiff ℝ ∞ (Normal.restriction Q i j) :=
    (hQ.clm_apply (contDiff_const (c := Normal.hor i))).clm_apply contDiff_const
  have hp (i j : Param) : AngularPeriodic (Normal.restriction Q i j) := by
    let ev := fun M : Normal.Metric ↦ M (Normal.hor i) (Normal.hor j)
    exact ⟨pQ.1.comp ev, pQ.2.comp ev⟩
  exact integral_firstVariation_angularCurl (hs eU eU) (hs eU eV) (hs eV eV)
    (hp eU eU) (hp eU eV) (hp eV eV)

end Hopf.Ambient.Article
