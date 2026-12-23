import Hopf.SurfaceGauss
import Hopf.SurfaceRates

/-!
# Stationarity from the first variation of the Gauss formula

In affine angular coordinates the entries of the base induced metric are locally constant.
If their first variations vanish locally and the base accelerations vanish at the point,
the sectional curvature has a stationary zero.
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Surface

/-- Local Gauss data at a fixed angular point along a real path. -/
structure GaussVariationData (f : ℝ → ℝ) where
  x : Param
  D : ℝ → ℝ
  A : ℝ → Form
  B : ℝ → Param → Param → E
  I : ℝ → Param → Param → Param → ℝ
  smoothD : ContDiffAt ℝ ∞ D 0
  nonzeroD : D 0 ≠ 0
  smoothA : ContDiffAt ℝ ∞ A 0
  diffB : ∀ i j, DifferentiableAt ℝ (fun s ↦ B s i j) 0
  zeroB : ∀ i j, B 0 i j = 0
  smoothI : ∀ i j, ContDiffAt ℝ ∞ (fun z : ℝ × Param ↦ I z.1 i j z.2) (0, x)
  flatI : ∀ i j, I 0 i j =ᶠ[𝓝 x] fun _ ↦ I 0 i j x
  rateI : ∀ i j, ∀ᶠ y in 𝓝 x, deriv (fun s ↦ I s i j y) 0 = 0
  gauss : ∀ᶠ s in 𝓝 (0 : ℝ), f s * D s = -curl eU eV (I s) x / 2 + bend (A s) (B s) eU eV

/-- The given curvature function admits local, undifferentiated Gauss data. -/
def GaussVariation (f : ℝ → ℝ) : Prop := Nonempty (GaussVariationData f)

private theorem deriv_axis {g : Param → ℝ} (hg : DifferentiableAt ℝ g 0) :
    HasDerivAt (fun s : ℝ ↦ g (s, 0)) (d eU g 0) 0 := by
  have hi : HasDerivAt (fun s : ℝ ↦ (s, (0 : ℝ))) eU 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  exact hg.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, (0 : ℝ))) 0 hi

private theorem angular_const (c : ℝ) (u v x : Param) :
    d u (d v (fun _ : Param ↦ c)) x = 0 := by
  have h : d v (fun _ : Param ↦ c) = fun _ ↦ 0 := by
    funext y
    simp [d]
  rw [h]
  simp [d]

private theorem angular_stationary {I : ℝ → Param → ℝ} {x : Param}
    (hs : ContDiffAt ℝ ∞ (Function.uncurry I) (0, x))
    (hf : I 0 =ᶠ[𝓝 x] fun _ ↦ I 0 x)
    (hr : ∀ᶠ y in 𝓝 x, deriv (fun s ↦ I s y) 0 = 0) (u v : Param) :
    d u (d v (I 0)) x = 0 ∧ HasDerivAt (fun s ↦ d u (d v (I s)) x) 0 0 := by
  let F (q y : Param) := I q.1 y
  have hlift : ContDiffAt ℝ ∞ (fun z : Param × Param ↦ (z.1.1, z.2)) (0, x) := by fun_prop
  have hF : ContDiffAt ℝ ∞ (Function.uncurry F) (0, x) := by
    change ContDiffAt ℝ ∞ ((Function.uncurry I) ∘ fun z : Param × Param ↦ (z.1.1, z.2)) (0, x)
    exact hs.comp (0, x) hlift
  have hc : ContinuousAt (fun y : Param ↦ ((0 : Param), y)) x :=
    continuousAt_const.prodMk continuousAt_id
  have hz : (fun y ↦ d eU (fun q ↦ F q y) 0) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hc.eventually (eventually_diff hF), hr] with y hy hzero
    have hg : DifferentiableAt ℝ (fun q ↦ F q y) 0 :=
      hy.comp 0 (f := fun q : Param ↦ (q, y)) (by fun_prop)
    exact (deriv_axis hg).deriv.symm.trans hzero
  have hd := (d_dd_swap hF eU u v).trans ((dd_congr hz u v).trans (angular_const 0 u v x))
  have hsm : ContDiffAt ℝ ∞ (fun q : Param ↦ d u (d v (F q)) x) 0 :=
    (smooth_dd_right hF u v).comp 0 (f := fun q : Param ↦ (q, x)) (by fun_prop)
  refine ⟨?_, hd ▸ deriv_axis (hsm.differentiableAt (by simp))⟩
  exact (dd_congr hf u v).trans (angular_const _ u v x)

private theorem pair_stationary {A : ℝ → Form} {U V : ℝ → E}
    (hA : DifferentiableAt ℝ A 0) (hU : DifferentiableAt ℝ U 0)
    (hV : DifferentiableAt ℝ V 0) (hzU : U 0 = 0) (hzV : V 0 = 0) :
    HasDerivAt (fun s ↦ A s (U s) (V s)) 0 0 := by
  have h := (hA.hasDerivAt.clm_apply hU.hasDerivAt).clm_apply hV.hasDerivAt
  simpa [hzU, hzV] using h

/-- A flat, totally geodesic base with zero first induced variation gives a stationary
zero of the sectional curvature. -/
theorem GaussVariation.stationary {f : ℝ → ℝ} (h : GaussVariation f) :
    f 0 = 0 ∧ HasDerivAt f 0 0 := by
  obtain ⟨p⟩ := h
  have ang (i j u v : Param) :=
    angular_stationary (I := fun s ↦ p.I s i j) (p.smoothI i j) (p.flatI i j) (p.rateI i j) u v
  obtain ⟨hu, du⟩ := ang eU eU eV eV
  obtain ⟨hv, dv⟩ := ang eV eV eU eU
  obtain ⟨hw, dw⟩ := ang eU eV eU eV
  have hc₀ : curl eU eV (p.I 0) p.x = 0 := by simp [curl, hu, hv, hw]
  have hc : HasDerivAt (fun s ↦ curl eU eV (p.I s) p.x) 0 0 := by
    simpa [curl] using (du.fun_add dv).fun_sub (dw.const_mul 2)
  have pair (i j k l : Param) := pair_stationary (p.smoothA.differentiableAt (by simp))
    (p.diffB i j) (p.diffB k l) (p.zeroB i j) (p.zeroB k l)
  have hb₀ : bend (p.A 0) (p.B 0) eU eV = 0 := by simp [bend, p.zeroB]
  have hb : HasDerivAt (fun s ↦ bend (p.A s) (p.B s) eU eV) 0 0 := by
    simpa [bend] using (pair eU eV eU eV).fun_sub (pair eU eU eV eV)
  let N (s : ℝ) := -curl eU eV (p.I s) p.x / 2 + bend (p.A s) (p.B s) eU eV
  have hN₀ : N 0 = 0 := by simp [N, hc₀, hb₀]
  have hN : HasDerivAt N 0 0 := by simpa [N] using (hc.neg.div_const 2).fun_add hb
  have he : f =ᶠ[𝓝 0] fun s ↦ N s / p.D s := by
    filter_upwards [p.gauss, p.smoothD.continuousAt.eventually_ne p.nonzeroD] with s he hn
    exact (eq_div_iff hn).2 he
  refine ⟨he.eq_of_nhds.trans (by simp [hN₀]), ?_⟩
  have hq := hN.fun_div (p.smoothD.differentiableAt (by simp)).hasDerivAt p.nonzeroD
  apply HasDerivAt.congr_of_eventuallyEq _ he
  simpa [hN₀] using hq

end Hopf.Ambient.Reduction.Auxiliary
