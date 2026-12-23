import Hopf.CoeffFields
import Hopf.CoeffSurfaceChart

/-!
# Gauss data for the tilted torus with the actual metric area
-/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope Surface
open Cheeger.Parametric

private def rotated (x : Frame ℝ) : Frame ℝ where
  p := x.p
  u := x.v
  v := -x.u
  hp := x.hp
  hu := x.hv
  hv := by
    have h (p u : Vec) : dot p (-u) = -dot p u := by dsimp [dot]; ring
    exact ⟨(h _ _).trans (by rw [x.hu.1, neg_zero]),
      (h _ _).trans (by rw [x.hu.2, neg_zero])⟩
  independent := by
    intro a b h
    change a • x.v + b • -x.u = 0 at h
    obtain ⟨hb,ha⟩ := x.independent (-b) a (by
      change (-b) • x.u + a • x.v = 0
      simpa only [add_comm, neg_smul, smul_neg] using h)
    exact ⟨ha,neg_eq_zero.mp hb⟩

private theorem rotated_plane (x : Frame ℝ) : plane (rotated x) = plane x := by
  apply plane_eq_iff.mpr
  exact ⟨rfl,0,1,-1,0,by norm_num,by simp [rotated],by simp [rotated]⟩

private theorem ray_section_ratio {g : Field} (h : Regular g) (z : Axes) (v : Four)
    (p : Param) :
    raySection g z v p = ratio (chartOf g p.1 z.val.1)
      (graphColumn z.val v p.2 eU) (graphColumn z.val v p.2 eV) := by
  rw [raySection, ← rotated_plane, h.frame, graphColumn_sum, graphColumn_difference]
  rfl

private theorem ray_area_zero {g : Field} (h : Regular g) (z : Axes) (v : Four) :
    rayArea g z.val v 0 = 1/3 := by
  have he (a b : Param) : chartOf g 0 z.val.1 0 (along z.val a) (along z.val b) =
      angularBase (splitPair a) (splitPair b) := by
    have hc := (torusChart_entry g z.property (splitPair a) (splitPair b)).self_of_nhds 0
    rw [torusChart_zero z.property, d_torusChart z.property, d_torusChart z.property,
      circle_zero, h.zero, half_angular z.property] at hc
    exact hc
  change areaSq (chartOf g 0 z.val.1 0)
    (graphColumn z.val v 0 eU) (graphColumn z.val v 0 eV) = _
  rw [graphColumn_zero, graphColumn_zero, areaSq, he, he, he]
  norm_num [angularBase,splitPair,eU,eV]

private theorem ray_accel_zero {g : Field} (h : Regular g) (z : Axes) (v : Four)
    (i j : Param) : rayAccel g z.val v 0 i j = 0 := by
  have ha := (h.initial_geodesic z.property).2 (splitPair i) (splitPair j)
  rw [accel, dd_torusChart z.property, zero_add, torusChart_zero z.property,
    d_torusChart z.property, d_torusChart z.property] at ha
  change gamma (chartOf g 0 z.val.1) 0 (graphColumn z.val v 0 i) (graphColumn z.val v 0 j) = 0
  simpa only [graphColumn_zero, along] using ha

private theorem ray_entry_smooth {g : Field} (h : Regular g) (z : Axes) (v : Four)
    (i j : Param) :
    ContDiffAt ℝ ∞ (fun q : Param × Param ↦ rayEntry g z.val v q.1 i j q.2) (0,0) := by
  let P (p : Param) := graphPoint z.val v p.2
  have hP : ContDiffAt ℝ ∞ (Function.uncurry P) (0,0) :=
    (graphPoint_smooth z.val v).contDiffAt.comp (0,0)
      (f := fun q : Param × Param ↦ (q.1.2,q.2)) (by fun_prop)
  have hm := (h.smooth 0 (P 0 0) (graphPoint_unit z.property v 0 0)).comp (0,0)
    (f := fun q : Param × Param ↦ (q.1.1,P q.1 q.2)) (contDiffAt_fst.fst.prodMk hP)
  exact (hm.clm_apply (smooth_d_right hP i)).clm_apply (smooth_d_right hP j)

private theorem graph_columns_independent (z : Axes) (v : Four) (s : ℝ) :
    Independent (graphColumn z.val v s eU) (graphColumn z.val v s eV) := by
  rw [graphColumn_sum,graphColumn_difference]
  exact (rotated (slopeRay z v s)).independent

private theorem ray_gauss_at {g : Field} (h : Regular g) (z : Axes) (v : Four) (p : Param)
    (hpos : Positive (rayMetric g z.val p)) :
    raySection g z v p * rayArea g z.val v p =
      -curl eU eV (rayEntry g z.val v p) 0 / 2 +
      bend (rayMetric g z.val p) (rayAccel g z.val v p) eU eV := by
  let P := graphPoint z.val v p.2
  let Q := Surface.centered P 0
  let H := chartOf g p.1 z.val.1
  have hu : ∀ y, unitSphereProduct (P y) := graphPoint_unit z.property v p.2
  have hP : ContDiff ℝ ∞ P := (graphPoint_smooth z.val v).comp
    (f := fun y : Param ↦ (p.2,y)) (contDiff_const.prodMk contDiff_id)
  have hb : P 0 = z.val.1 := graphPoint_base z.val v p.2
  have hQ : Q 0 = 0 := centered_value (hu 0)
  have hd (a : Param) : d a Q 0 = graphColumn z.val v p.2 a :=
    (centered_d hP hu a).trans (graphPoint_d z.val v p.2 a)
  have hdd (i j : Param) : d i (d j Q) 0 = 0 := by
    rw [show d i (d j Q) 0 = _ from centered_dd hP hu i j, hb]
    exact graphPoint_dd z.property v p.2 i j
  have he (a b i j : Param) :
      d a (d b (entry (H ∘ Q) Q i j)) 0 = d a (d b (rayEntry g z.val v p i j)) 0 := by
    apply dd_congr
    filter_upwards [centered_field_entry g hP hu i j (x := 0)] with y hy
    change chartOf g p.1 z.val.1 (Q y) (d i Q y) (d j Q y) = g p.1 (P y) (d i P y) (d j P y)
    simpa only [hb] using hy p.1
  have hA : Symmetric (H 0) := h.chart_symm _ _ z.property.1 _
  have ha := areaSq_pos (H 0) hA hpos _ _ (graph_columns_independent z v p.2)
  have ha' (i j : Param) : accel H Q 0 i j = rayAccel g z.val v p i j := by
    rw [accel, hdd, zero_add, hQ, hd, hd]
    rfl
  have hs : ContDiffAt ℝ ∞ H (Q 0) := (h.chart_smooth p.1 _ z.property.1).contDiffAt
  have hi : (H (Q 0)).IsInvertible := hQ ▸ hpos.invertible
  have hg := gauss hs (h.chart_symm _ _ z.property.1) hi (centered_smooth hP.contDiffAt (hu 0))
    eU eV
  change curvNum (H (Q 0)) _ (gamma H (Q 0)) (d eU Q 0) (d eV Q 0) =
    -curl eU eV (entry (H ∘ Q) Q) 0 / 2 + bend (H (Q 0)) (accel H Q 0) eU eV at hg
  rw [ray_section_ratio h, ratio, rayArea, rayMetric, div_mul_cancel₀ _ ha.ne']
  simpa only [hQ, hd, Surface.curl, he, bend, ha'] using hg

/-- The time and slope parameters give Gauss data with the actual squared Gram area. -/
theorem TorusPath.rayGauss {g : Field} (h : TorusPath g) (z : Axes) (v : Four) :
    RayGauss (raySection g z v) (rayArea g z.val v) (rayMetric g z.val)
      (rayAccel g z.val v) (rayEntry g z.val v) := by
  obtain ⟨b,hb,hv⟩ := h.regular.positive
  have hv₀ : |(0 : ℝ)| < b := by simpa using hb
  have hpos := hv 0 hv₀ z.val.1 z.property.1
  let H (p : Param) := chartOf g p.1 z.val.1
  have hh : ContDiffAt ℝ ∞ (Function.uncurry H) (0,0) :=
    h.regular.joint contDiffAt_fst contDiffAt_const z.property.1
  have hc (i : Param) : ContDiffAt ℝ ∞ (fun p : Param ↦ graphColumn z.val v p.2 i) 0 :=
    contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_const)
  have hs := h.regular.chart_symm 0 z.val.1 z.property.1 0
  have hF : ContDiffAt ℝ ∞ (raySection g z v) 0 := by
    rw [show raySection g z v = _ from funext (ray_section_ratio h.regular z v)]
    exact smooth_ratio hh (hc eU) (hc eV) hs hpos (graph_columns_independent z v 0)
  have hdiff := hF.differentiableAt (by simp)
  have ht := h.first_sec (b := b) hv hb z
  have hline (s : ℝ) : raySection g z v (s,0) = secOf g (anchorPlane z) s := by
    rw [raySection,slopeRay_zero,anchorPlane]
  have hz : raySection g z v 0 = 0 := (hline 0).trans ht.1
  refine ⟨hF,hz,?_,?_,smooth_area hh (hc eU) (hc eV),ray_area_zero h.regular z v,
    h.regular.smooth_chart contDiffAt_fst contDiffAt_const contDiffAt_const z.property.1,
    hs,?_,ray_accel_zero h.regular z v,ray_entry_smooth h.regular z v,?_⟩
  · have ht' : HasDerivAt (fun s : ℝ ↦ raySection g z v (s,0)) (d eU (raySection g z v) 0) 0 :=
      (hdiff.hasFDerivAt.comp (f := fun s : ℝ ↦ (s,(0 : ℝ))) 0
        (hasFDerivAt_prodMk_left 0 0)).hasDerivAt
    rw [funext hline] at ht'
    exact ht'.unique ht.2
  · have hm : IsLocalMin (fun s : ℝ ↦ raySection g z v (0,s)) 0 := by
      filter_upwards with s
      change raySection g z v 0 ≤ secOf g (plane (slopeRay z v s)) 0
      rw [hz,h.regular.initial_sec]
      exact plane_nonneg zero_lt_one _
    exact (partialV hdiff).trans hm.deriv_eq_zero
  · intro i j
    exact ((smooth_symbol hh hpos).clm_apply (hc i)).clm_apply (hc j)
  · have hn : ∀ᶠ p in 𝓝 (0 : Param), |p.1| < b :=
      continuousAt_fst.abs.eventually_lt continuousAt_const hv₀
    exact hn.mono fun p hp ↦ ray_gauss_at h.regular z v p (hv p.1 hp _ z.property.1)

end Hopf.Ambient.Reduction.Auxiliary
