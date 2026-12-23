import Hopf.FrameSlice
import Hopf.InteriorGraph
import Hopf.InteriorAxis
import Hopf.SlopeCoverage

/-!
# The first deformation over a closed interior interval of cosines

At a flat limit over a noncollinear pair the common normal line is unique.
A nearby frame with an anchor can therefore use the small graph estimate.
Compactness gives a common time interval for all planes over this part of
the base, without a restriction on their initial curvature.
-/

noncomputable section
open Filter
open scoped Topology
namespace Hopf.Ambient.Deformation
open Cheeger

attribute [local irreducible] sectionValue sec tiltSq

theorem interior_compare {c : ℝ} (hc : 0 ≤ c) (hu : c < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → Admissible t 0 ∧
      ∀ (x : Frame ℝ) (m : Vec), (x.p,m) ∈ anchors → |dot x.p.1 x.p.2| ≤ c →
        18 * sec 0 0 x / 2048 + t^4 * tiltSq (x.p,m) / 4 ≤ 18 * sec t 0 x := by
  obtain ⟨b, d, _, hd, g⟩ := interior_graph_estimate hc hu
  apply interior_from_flat
  intro p hp he
  let x : Frame ℝ := ⟨p.1.1, p.2.1, p.2.2, hp.1.1, hp.2.2.2.1, hp.2.2.2.2.1,
    normal_frame _ hp.2.2⟩
  have zero : sec 0 0 x = 0 := by rw [sec]; exact he
  obtain ⟨a, f⟩ := aligned_of_interior (x := x) (m := p.1.2) hp.1
    (hp.2.1.trans_lt hu) (torus_of_zero x zero)
  have cover := graph_coverage (z := p.1) hp.1 x.hu x.hv x.independent a f (sq_pos_of_pos hd)
  have tcont : ContinuousAt (fun q : ℝ × AnchorFrame ↦ |q.1|) (0,p) :=
    continuousAt_fst.abs
  have hsmall := tcont.eventually_lt continuousAt_const (show |(0 : ℝ)| < d by rwa [abs_zero])
  filter_upwards [continuousAt_snd.eventually cover, hsmall] with q hq ht
  intro h
  obtain ⟨w, hw, e⟩ := hq h.1 h.2.2.2.1 h.2.2.2.2.1
  rw [sliceBound, e 0, e q.1]
  exact ((g q.1 ht).2 q.2.1 h.1 h.2.1 w hw).2.1

theorem aligned_of_zero_tilt {m : Vec} {p u : E} (hm : dot m m = 1) (he : tiltSq (p,m) = 0)
    (ha : aligned m u) : aligned eC u := by
  obtain ⟨a, b⟩ := tilt_zero he
  simp only [eA, eB, dot, one_mul, zero_mul, add_zero, zero_add] at a b
  simp [dot, a, b] at hm
  have h : m.2.2 ≠ 0 := by intro e; simp [e] at hm
  simpa [aligned, dot, a, b, h, eC] using ha

private theorem interior_zeros {x : Frame ℝ} {t : ℝ} (ht : Admissible t 0)
    (h : sec t 0 x = 0 → sec 0 0 x = 0)
    (hh : ∀ m : Vec, (x.p,m) ∈ anchors →
      18 * sec 0 0 x / 2048 + t^4 * tiltSq (x.p,m) / 4 ≤ 18 * sec t 0 x) :
    sec t 0 x = 0 ↔ (t = 0 ∧ OnTorus x) ∨
      (aligned eC x.p ∧ aligned eC x.u ∧ aligned eC x.v) := by
  constructor
  · intro e
    have tor := torus_of_zero x (h e)
    by_cases zero : t = 0
    · exact Or.inl ⟨zero, tor⟩
    obtain ⟨m, hm, hp, hu, hv⟩ := tor
    have k := hh m ⟨x.hp, hm, hp⟩
    rw [e, h e] at k
    have L : tiltSq (x.p,m) = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right (a := t^4) (by linarith only [k]) (by positivity))
      (tilt_nonneg _)
    exact Or.inr ⟨aligned_of_zero_tilt hm L hp, aligned_of_zero_tilt hm L hu,
      aligned_of_zero_tilt hm L hv⟩
  · rintro (⟨rfl, tor⟩ | ⟨p, u, v⟩)
    · exact (background_zero_iff_torus x).mpr tor
    have hc : dot (eC : Vec) eC = 1 := by norm_num [eC, dot]
    have he : tiltSq (x.p, eC) = 0 := by simp [tiltSq, dot, eA, eB, eC]
    have eq := torus_factor t hc p u v
    rw [(fixedFactor_equator (z := (x.p, eC)) ht ⟨x.hp, hc, p⟩ he).1, mul_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left (by norm_num)

/-- Nonnegativity on all planes of the interior band. At nonzero time the
zero planes are exactly the tangent planes of the distinguished torus. -/
theorem interior_curvature {c : ℝ} (hc : 0 ≤ c) (hu : c < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → Admissible t 0 ∧
      ∀ x : Frame ℝ, |dot x.p.1 x.p.2| ≤ c →
        0 ≤ sec t 0 x ∧ (sec t 0 x = 0 ↔ (t = 0 ∧ OnTorus x) ∨
          (aligned eC x.p ∧ aligned eC x.u ∧ aligned eC x.v)) := by
  obtain ⟨δ, hd, bound⟩ := interior_compare hc hu
  refine ⟨δ, hd, fun t ht ↦ ?_⟩
  obtain ⟨ha, step⟩ := bound t ht
  refine ⟨ha, fun x hC ↦ ?_⟩
  obtain ⟨m, hm⟩ := interior_anchor x.hp (hC.trans_lt hu)
  have estimate := step x m hm hC
  have n := mul_nonneg (show 0 ≤ t^4 by positivity) (tilt_nonneg (x.p,m))
  have base := background_nonneg x
  refine ⟨by linarith only [estimate, n, base], interior_zeros ha ?_ (fun u e ↦ step x u e hC)⟩
  intro zero
  linarith only [estimate, n, base, zero]

end Hopf.Ambient.Deformation
