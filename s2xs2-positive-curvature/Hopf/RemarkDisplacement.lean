import Hopf.RemarkFirst
import Hopf.RemarkGraph

/-!
# The Gauss variation for a displaced angular frame
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

variable {g : Auxiliary.Field} {b t : ℝ}

attribute [local irreducible] fixedArea chartOf displace

/-- The surface and the varying center use the same frame. In particular, the two
slopes of each normal coordinate vary independently of the displacement of the base. -/
theorem TorusPath.graph_variation (h : TorusPath g) (hv : Valid g b) (ht : |t| < b)
    (z : Axes) (hm : z.val.2 = eC) {q : ℝ → Columns}
    (hq : ContDiffAt ℝ ∞ q 0) (h₀ : q 0 = columns (angularFrame z.val z.property))
    (hr : ∀ s, q (-s) = reflectColumns (q s))
    (ha : ∀ᶠ s in 𝓝 (0:ℝ), ∃ x : Frame ℝ, q s = columns x)
    (G : Columns → ℝ) (he : ∀ x : Frame ℝ, G (columns x) = fixedArea g (plane x) t) :
    GaussVariation (fun s ↦ G (q s)) := by
  let H (s : ℝ) := chartOf g t (q s).1
  let Q := graphSurface z.val q
  let D (s : ℝ) := frameArea g 0 (q s)
  have hp : unitSphereProduct (q 0).1 := by rw [h₀]; exact z.property.1
  have hh : ContDiffAt ℝ ∞ (Function.uncurry H) (0,(0:E)) :=
    h.regular.joint contDiffAt_const hq.fst hp
  have hD : ContDiffAt ℝ ∞ D 0 :=
    smooth_area (h.regular.joint contDiffAt_const hq.fst hp) hq.snd.fst hq.snd.snd
  have hd : D 0 ≠ 0 := by
    unfold D
    rw [h₀]
    exact (h.regular.initial_area _).ne'
  have geo := h.equator hv ht z.property hm
  have hc : H 0 = chartOf g t z.val.1 := by unfold H; rw [h₀]; rfl
  have hs : Q 0 = torusChart z.val := graphSurface_at_zero _ _
  refine gauss_variation (Q := Q) hh (graphSurface_smooth_joint z.property hq)
    (graphSurface_zero z.property q) ?_ hD hd ?_ ?_ ?_ ?_
  · filter_upwards [ha] with s hq'
    obtain ⟨x,hx⟩ := hq'
    have hu : unitSphereProduct (q s).1 := by rw [hx]; exact x.hp
    exact ⟨(h.regular.chart_smooth _ _ hu).contDiffAt,h.regular.chart_symm _ _ hu,
      hv _ ht _ hu,graphSurface_smooth z.property _ _⟩
  · filter_upwards [ha] with s hq'
    obtain ⟨x,hx⟩ := hq'
    unfold Q
    rw [graphNum,graphSurface_dU z.property h₀,graphSurface_dV z.property h₀]
    unfold H D
    rw [hx,he,fixedArea_frame h.regular h.regular.chart_symm
      (h.regular.chart_smooth t) (hv t ht)]
    exact div_mul_cancel₀ _ (h.regular.initial_area x).ne'
  · rw [hc,hs]
    exact geo.2
  · unfold induced
    rw [hc,hs]
    exact geo.1.constant
  · exact fun i j ↦ Eventually.of_forall fun y ↦ graph_rate (h.invariant t) z.property hm hr i j y

theorem TorusPath.normal_test (h : TorusPath g) (hv : Valid g b) (ht : |t| < b) :
    NormalTest (fun P ↦ fixedArea g P t) := by
  intro z hm w hw G he
  let x := angularFrame z.val z.property
  let q (s : ℝ) := displace (columns x) (s • w)
  have ha : ContDiffAt ℝ ∞ (fun s : ℝ ↦ s • w) 0 := by fun_prop
  have hq : ContDiffAt ℝ ∞ q 0 :=
    smooth_displace contDiffAt_const ha (by simpa using (center_usable x).1)
  have h₀ : q 0 = columns x := by simp [q,displace_zero]
  have hc : reflectColumns (columns x) = columns x := by
    have ht' : tiltSq z.val = 0 := by simp [tiltSq,hm,dot,eA,eB,eC]
    apply fixed_columns.mpr
    apply (equatorial_iff _).mp
    change Equatorial (plane (angularFrame z.val z.property))
    rw [← angular_plane]
    exact (equatorial_iff _).mpr (anchor_height z.property ht')
  have hr (s : ℝ) : q (-s) = reflectColumns (q s) := by
    unfold q
    rw [← reflect_displace,hc,map_smul,hw,smul_neg,neg_smul]
  have hu : ∀ᶠ s in 𝓝 (0:ℝ), ∃ y : Frame ℝ, q s = columns y := by
    have hlim : Tendsto (fun s : ℝ ↦ (columns x,s • w)) (𝓝 0) (𝓝 (columns x,0)) :=
      by simpa using ((continuousAt_const (y := columns x)).prodMk ha.continuousAt).tendsto
    exact (hlim.eventually (usable_near x)).mono fun _ hv' ↦
      displace_frame (q := columns x) x.hp hv'
  exact (h.graph_variation hv ht z hm hq h₀ hr hu G he).stationary.2

theorem TorusPath.fixed_stationary (h : TorusPath g) (hb : Window directions b)
    (hv : Valid g b) : Stationary hb (fixedArea g) := by
  intro t ht
  let K (P : Plane) := fixedArea g P t
  have hf (P : Plane) (hp : Equatorial P) : K P = 0 := by
    unfold K
    rw [fixedArea,h.zero hv ht P hp,mul_zero]
  have hs := (h.regular.fixed hv hb.size).1.smooth.slice ht
  exact ⟨hf,fun _ he _ hx hz ↦ critical_of_normal K hf hs (h.normal_test hv ht) hb he hx hz⟩

end Hopf.Ambient.Reduction.Auxiliary
