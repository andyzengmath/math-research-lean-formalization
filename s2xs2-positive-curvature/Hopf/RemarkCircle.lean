import Hopf.RemarkAngular
import Hopf.SurfaceChart
import Hopf.SurfaceChain
import Hopf.Reflection

/-!
# Centered coordinates for the common great-circle torus
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Surface

def circle (z : Anchor) (y : Param) : E :=
  (advance z.2 z.1.1 y.1, advance z.2 z.1.2 y.2)

def torusChart (z : Anchor) : Param → E := Surface.centered (circle z) 0

@[simp] theorem circle_zero (z : Anchor) : circle z 0 = z.1 := by
  simp [circle, advance]

theorem circle_smooth (z : Anchor) : ContDiff ℝ ∞ (circle z) := by
  unfold circle advance
  fun_prop

theorem circle_mem {z : Anchor} (hz : z ∈ anchors) (y : Param) :
    (circle z y, z.2) ∈ anchors :=
  ⟨⟨(advance_mem hz y.1).1.1, (advance_mem hz y.2).1.2⟩, hz.2.1,
    (advance_mem hz y.1).2.2.1, (advance_mem hz y.2).2.2.2⟩

private def speed (m x : Vec) (s : ℝ) : Vec :=
  (-Real.sin s) • x + Real.cos s • cross m x

private theorem advance_deriv (m x : Vec) (s : ℝ) :
    HasDerivAt (advance m x) (speed m x s) s :=
  ((Real.hasDerivAt_cos s).smul_const x).add ((Real.hasDerivAt_sin s).smul_const _)

private theorem speed_deriv (m x : Vec) (s : ℝ) :
    HasDerivAt (speed m x) (-advance m x s) s := by
  unfold speed
  simpa [advance, neg_add_rev, add_comm, Pi.neg_def, Pi.add_def] using
    (((Real.hasDerivAt_sin s).neg.smul_const x).add ((Real.hasDerivAt_cos s).smul_const
      (cross m x)))

private theorem cross_advance {m x : Vec} (hm : dot m m = 1) (hx : dot m x = 0)
    (s : ℝ) : cross m (advance m x s) = speed m x s := by
  have ht : cross m (cross m x) = dot m x • m - dot m m • x := by
    ext <;> dsimp [cross, dot] <;> ring
  have hl (a b : ℝ) (u v : Vec) :
      cross m (a • u + b • v) = a • cross m u + b • cross m v := by
    ext <;> dsimp [cross] <;> ring
  simp [advance, speed, hl, ht, hm, hx, add_comm]

private theorem d_circle_speed (z : Anchor) (i y : Param) :
    d i (circle z) y = (i.1 • speed z.2 z.1.1 y.1, i.2 • speed z.2 z.1.2 y.2) := by
  have hx := (advance_deriv z.2 z.1.1 y.1).hasFDerivAt.comp y
    (hasFDerivAt_fst (𝕜 := ℝ) (p := y))
  have hy := (advance_deriv z.2 z.1.2 y.2).hasFDerivAt.comp y
    (hasFDerivAt_snd (𝕜 := ℝ) (p := y))
  rw [d, show fderiv ℝ (circle z) y = _ from (hx.prodMk hy).fderiv]
  simp

theorem d_circle {z : Anchor} (hz : z ∈ anchors) (i y : Param) :
    d i (circle z) y = angularVector (circle z y, z.2) i := by
  rw [d_circle_speed]
  change _ = (i.1 • cross _ (advance _ _ _), i.2 • cross _ (advance _ _ _))
  rw [cross_advance hz.2.1 hz.2.2.1, cross_advance hz.2.1 hz.2.2.2]

private theorem dd_circle (z : Anchor) (i j y : Param) :
    d i (d j (circle z)) y = (-(i.1 * j.1) • (circle z y).1, -(i.2 * j.2) • (circle z y).2) := by
  have hx := ((speed_deriv z.2 z.1.1 y.1).const_smul j.1).hasFDerivAt.comp y
    (hasFDerivAt_fst (𝕜 := ℝ) (p := y))
  have hy := ((speed_deriv z.2 z.1.2 y.2).const_smul j.2).hasFDerivAt.comp y
    (hasFDerivAt_snd (𝕜 := ℝ) (p := y))
  have h := (hx.prodMk hy).fderiv
  simp only [Function.comp_apply, Pi.smul_apply] at h
  rw [show d j (circle z) = _ from funext (d_circle_speed z j), d, h]
  simp [circle, smul_smul]

theorem torusChart_zero {z : Anchor} (hz : z ∈ anchors) : torusChart z 0 = 0 :=
  Surface.centered_value (by simpa using hz.1)

theorem torusChart_smooth {z : Anchor} (hz : z ∈ anchors) :
    ContDiffAt ℝ ∞ (torusChart z) 0 :=
  Surface.centered_smooth (circle_smooth z).contDiffAt (by simpa using hz.1)

theorem d_torusChart {z : Anchor} (hz : z ∈ anchors) (i : Param) :
    d i (torusChart z) 0 = angularVector z i := by
  rw [torusChart, Surface.centered_d (circle_smooth z) (fun y ↦ (circle_mem hz y).1),
    d_circle hz, circle_zero]

theorem dd_torusChart {z : Anchor} (hz : z ∈ anchors) (i j : Param) :
    d i (d j (torusChart z)) 0 = 0 := by
  rw [torusChart, Surface.centered_dd (circle_smooth z) (fun y ↦ (circle_mem hz y).1),
    dd_circle, circle_zero, proj_apply, sub_eq_zero]
  change _ = (dot z.1.1 (scale3 _ z.1.1) • z.1.1, dot z.1.2 (scale3 _ z.1.2) • z.1.2)
  rw [dot_scale_right, dot_scale_right, hz.1.1, hz.1.2, mul_one, mul_one]

private theorem position_hasFDerivAt (p u : E) : HasFDerivAt (position p) (velocity p u) u := by
  have hc : ContDiffAt ℝ ∞ (chart p) (proj p u) :=
    smooth_chart (p := fun _ ↦ p) contDiffAt_const (z := id) contDiffAt_id
  exact (hc.differentiableAt (by simp)).hasFDerivAt.comp u (proj p).hasFDerivAt

/-- The same neighborhood works for every value of the metric parameter. -/
theorem torusChart_entry (g : Field) {z : Anchor} (hz : z ∈ anchors) (i j : Param) :
    ∀ᶠ y in 𝓝 (0 : Param), ∀ t : ℝ,
      chartOf g t z.1 (torusChart z y) (d i (torusChart z) y) (d j (torusChart z) y) =
        g t (circle z y) (angularVector (circle z y, z.2) i)
          (angularVector (circle z y, z.2) j) := by
  have ht (y : Param) : tangentAt z.1 (torusChart z y) := by
    simpa only [torusChart, Surface.centered, circle_zero] using
      chartInv_tangent z.1 (circle z y) hz.1
  have hp : chartPatch z.1 (circle z 0) := by
    rw [circle_zero]
    exact ⟨by norm_num [hz.1.1], by norm_num [hz.1.2]⟩
  have he : position z.1 ∘ torusChart z =ᶠ[𝓝 0] circle z := by
    have hn := (isOpen_chartPatch z.1).mem_nhds hp
    filter_upwards [(circle_smooth z).continuous.continuousAt.preimage_mem_nhds hn] with y hy
    change chart z.1 (proj z.1 (torusChart z y)) = circle z y
    rw [proj_eq (ht y)]
    simpa only [torusChart, Surface.centered, circle_zero] using
      chart_chartInv z.1 (circle z y) hz.1 (circle_mem hz y).1 hy
  have hr : radial z.1 ∘ torusChart z = fun _ ↦ 0 := funext fun y ↦ radial_zero (ht y)
  filter_upwards [he, he.fderiv (𝕜 := ℝ), eventually_diff (torusChart_smooth hz)] with y h h' hy
  have hv (k : Param) : velocity z.1 (torusChart z y) (d k (torusChart z) y) =
      angularVector (circle z y, z.2) k := by
    have hd := (position_hasFDerivAt z.1 (torusChart z y)).comp y hy.hasFDerivAt
    exact ((DFunLike.congr_fun hd.fderiv.symm k).trans (DFunLike.congr_fun h' k)).trans
      (d_circle hz k y)
  have hd := (radial z.1).fderiv_comp_left hy
  rw [hr, fderiv_const_apply] at hd
  have hi : radial z.1 (d i (torusChart z) y) = 0 := (DFunLike.congr_fun hd i).symm
  intro t
  change g t (position z.1 (torusChart z y)) (velocity _ _ _) (velocity _ _ _) +
    1/3 * dot6 (radial z.1 _) (radial z.1 _) = _
  change position z.1 (torusChart z y) = circle z y at h
  rw [h, hv, hv, hi]
  simp [dot6, dot]

theorem mirror_torusChart {z : Anchor} (hz : z ∈ anchors) (hm : z.2 = eC) (y : Param) :
    mirror (torusChart z y) = torusChart z y := by
  have height {p : E} (h : (p, z.2) ∈ anchors) : p.1.2.2 = 0 ∧ p.2.2.2 = 0 := by
    have ⟨hx, hy⟩ := h.2.2
    simpa [hm, dot, eC] using And.intro hx hy
  have ha := height (p := z.1) hz
  have hb := height (circle_mem hz y)
  apply (mirror_fixed_iff _).2
  simp [torusChart, Surface.centered, chartInv, chartInv3, zs, zt, dot, eC, ha.1, ha.2, hb.1, hb.2]

end Hopf.Ambient.Reduction.Auxiliary
