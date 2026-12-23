import Hopf.LimitGauss
import Hopf.LimitLine

/-!
# Rigidity of curves attaining equality in the radial speed estimate
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

private theorem radial_difference {g : Form} (hs : Symmetric g) (hp : Positive g)
    {x y : E} {r K : ℝ} (hx : g x x = r ^ 2 * K) (hy : g y y = K)
    (hxy : g x y = r * K) : r • y = x := by
  by_contra h
  have hpos := hp _ (sub_ne_zero.mpr h)
  simp [hs y x, hx, hy, hxy] at hpos
  nlinarith only [hpos]

/-- A curve whose radial norm and image speed agree with those of a straight line
agrees locally with that line in exponential coordinates. -/
theorem radial_rigidity {t K : ℝ} {q v : E} {w : ℝ → E}
    (ht : 0 ≤ t) (hq : unitSphereProduct q)
    (hw : w 0 = 0) (hd : HasDerivAt w v 0)
    (hu : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ w r ∧ tangentAt q (w r) ∧
      tangentAt q (deriv w r))
    (hr : ∀ᶠ r in 𝓝 (0 : ℝ), metric t q (w r) (w r) = r ^ 2 * K)
    (hs : ∀ᶠ r in 𝓝 (0 : ℝ),
      let y := fderiv ℝ (shoot t q) (w r) (deriv w r)
      metric t (shoot t q (w r)) y y = K) :
    ∀ᶠ r in 𝓝 (0 : ℝ), w r = r • v := by
  have hf : ContDiffAt ℝ ∞ (shoot t q) 0 := shoot_smooth ht contDiffAt_const contDiffAt_id
  have hi : (fderiv ℝ (shoot t q) 0).IsInvertible := by
    rw [shoot_deriv_zero ht hq]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  have hlim : Tendsto w (𝓝 0) (𝓝 0) := hw ▸ hd.continuousAt
  have hinv := ((hf.continuousAt_fderiv (by simp)).tendsto.comp hlim).eventually
    hi.eventually_nhds
  have eq : (fun r ↦ metric t q (w r) (w r)) =ᶠ[𝓝 0] (fun r ↦ r ^ 2 * K) := hr
  apply radial_line hw hd
  filter_upwards [hu, hr, hs, eq.deriv, hinv] with r hu hr hs de inv
  obtain ⟨dw, u, du⟩ := hu
  refine ⟨dw, ?_⟩
  have d := ((metric t q).hasFDerivAt.comp_hasDerivAt r dw.hasDerivAt).clm_apply dw.hasDerivAt
  have d' := ((hasDerivAt_id' r).pow 2).mul_const K
  have pair : metric t q (w r) (deriv w r) = r * K := by
    have e := d.deriv.symm.trans (de.trans d'.deriv)
    simp only [Function.comp_apply, metric_symm ht q (deriv w r) (w r), Nat.cast_ofNat,
      Nat.reduceSub, pow_one, mul_one] at e
    linarith only [e]
  let L := fderiv ℝ (shoot t q) (w r)
  have e := radial_difference (metric_symm ht _) (metric_pos ht _)
    ((shoot_gauss ht hq u u).trans hr) hs ((shoot_gauss ht hq u du).trans pair)
  have image : L (r • deriv w r) = L (w r) := by rwa [map_smul]
  obtain ⟨A, hA⟩ := inv
  apply A.injective
  change (A : E →L[ℝ] E) _ = (A : E →L[ℝ] E) _
  rw [hA]
  exact image

end Hopf.Ambient.Cheeger.Parametric.Comparison
