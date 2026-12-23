import Hopf.EquatorDistance
import Hopf.BackgroundCurvature

/-!
# Compactness for planes over a closed range of angular cosines

Keep the unit normal as part of the data. On the compact slice of
orthonormal frames it suffices to check a comparison locally at flat
limits. A change of basis then removes the orthonormality condition.
-/

noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace Hopf.Ambient.Deformation
open Cheeger

abbrev AnchorFrame := Anchor × E × E

def anchorSlice (c : ℝ) : Set AnchorFrame :=
  {p | p.1 ∈ anchors ∧ |dot p.1.1.1 p.1.1.2| ≤ c ∧ (p.1.1, p.2) ∈ normalFrames}

def sliceBound (t : ℝ) (p : AnchorFrame) : Prop :=
  18 * sectionValue 0 0 p.1.1 p.2.1 p.2.2 / 2048 + t^4 * tiltSq p.1 / 4 ≤
    18 * sectionValue t 0 p.1.1 p.2.1 p.2.2

theorem compact_anchorSlice (c : ℝ) : IsCompact (anchorSlice c) := by
  let f : Anchor × (E × E × E) → AnchorFrame := fun q ↦ (q.1, q.2.2)
  have h := (compact_anchors.prod compact_normalFrames).image
    (show Continuous f from continuous_fst.prodMk continuous_snd.snd)
  apply h.of_isClosed_subset
  · have ha : IsClosed {p : AnchorFrame | p.1 ∈ anchors} :=
      compact_anchors.isClosed.preimage continuous_fst
    have hb : IsClosed {p : AnchorFrame | (p.1.1, p.2) ∈ normalFrames} :=
      compact_normalFrames.isClosed.preimage (continuous_fst.fst.prodMk continuous_snd)
    have hc : IsClosed {p : AnchorFrame | |dot p.1.1.1 p.1.1.2| ≤ c} :=
      isClosed_le (by unfold dot; fun_prop) continuous_const
    exact ha.inter (hc.inter hb)
  · exact fun p hp ↦ ⟨(p.1, p.1.1, p.2), ⟨hp.1, hp.2.2⟩, rfl⟩

attribute [local irreducible] sectionValue Admissible

private theorem positive_near {c : ℝ} {x : AnchorFrame} (hx : x ∈ anchorSlice c)
    (hp : 0 < sectionValue 0 0 x.1.1 x.2.1 x.2.2) :
    ∀ᶠ p : ℝ × AnchorFrame in 𝓝 (0,x), sliceBound p.1 p.2 := by
  have hs {t : ℝ × AnchorFrame → ℝ} (ht : ContDiffAt ℝ ∞ t (0,x)) (he : t (0,x) = 0) :
      ContinuousAt (fun p ↦ 18 * sectionValue (t p) 0 p.2.1.1 p.2.2.1 p.2.2.2) (0,x) := by
    have ha : Admissible (t (0,x)) 0 := by rw [he]; exact admissible_zero
    exact continuousAt_const.mul (smooth_sectionValue ht contDiffAt_const
      contDiffAt_snd.fst.fst contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd ha hx.1.1
      (normal_frame _ hx.2.2)).continuousAt
  have ht : ContinuousAt (fun p : ℝ × AnchorFrame ↦ tiltSq p.2.1) (0,x) :=
    ((tilt_smooth x.1).comp (0,x) (f := fun p : ℝ × AnchorFrame ↦ p.2.1)
      contDiffAt_snd.fst).continuousAt
  have base := hs (t := fun _ ↦ 0) contDiffAt_const rfl
  have a := (base.div_const 2048).add
    (((continuousAt_fst.pow 4).mul ht).div_const 4)
  have b := hs (t := Prod.fst) contDiffAt_fst rfl
  have lt : 18 * sectionValue 0 0 x.1.1 x.2.1 x.2.2 / 2048 +
      (0 : ℝ)^4 * tiltSq x.1 / 4 < 18 * sectionValue 0 0 x.1.1 x.2.1 x.2.2 := by
    linarith only [hp]
  exact (a.eventually_lt b lt).mono fun _ e ↦ e.le

private theorem slice_basis {t : ℝ} (x : Frame ℝ) (m : Vec) (a b d : ℝ)
    (ha : a ≠ 0) (hd : d ≠ 0)
    (h : sliceBound t ((x.p,m), a • x.u, b • x.u + d • x.v)) :
    18 * sec 0 0 x / 2048 + t^4 * tiltSq (x.p,m) / 4 ≤ 18 * sec t 0 x := by
  have e (s : ℝ) : sectionValue s 0 x.p (a • x.u) (b • x.u + d • x.v) = sec s 0 x := by
    simpa only [sec, zero_smul, add_zero] using
      sectionValue_basis s 0 x.hp x.u x.v a 0 b d (by simpa using mul_ne_zero ha hd)
  simpa only [sliceBound, e] using h

theorem interior_from_flat {c : ℝ}
    (flat : ∀ x ∈ anchorSlice c, sectionValue 0 0 x.1.1 x.2.1 x.2.2 = 0 →
      ∀ᶠ p : ℝ × AnchorFrame in 𝓝 (0,x), p.2 ∈ anchorSlice c → sliceBound p.1 p.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → Admissible t 0 ∧
      ∀ (x : Frame ℝ) (m : Vec), (x.p,m) ∈ anchors → |dot x.p.1 x.p.2| ≤ c →
        18 * sec 0 0 x / 2048 + t^4 * tiltSq (x.p,m) / 4 ≤ 18 * sec t 0 x := by
  have near (x : AnchorFrame) (hx : x ∈ anchorSlice c) :
      ∀ᶠ p : ℝ × AnchorFrame in 𝓝 (0,x), p.2 ∈ anchorSlice c → sliceBound p.1 p.2 := by
    let y : Frame ℝ := ⟨x.1.1, x.2.1, x.2.2, hx.1.1, hx.2.2.2.1, hx.2.2.2.2.1,
      normal_frame _ hx.2.2⟩
    have h : 0 ≤ sectionValue 0 0 x.1.1 x.2.1 x.2.2 := background_nonneg y
    rcases h.eq_or_lt with e | e
    · exact flat x hx e.symm
    · exact (positive_near hx e).mono fun _ hp _ ↦ hp
  have uniform := (compact_anchorSlice c).eventually_forall_of_forall_eventually
    (P := fun t x ↦ x ∈ anchorSlice c → sliceBound t x) near
  obtain ⟨d, hd, k⟩ := Metric.eventually_nhds_iff.mp uniform
  obtain ⟨r, hr, box⟩ := admissible_box
  refine ⟨min d r, lt_min hd hr, fun t ht ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp ht
  refine ⟨box t 0 h₂ (by rwa [abs_zero]), fun x m hm hC ↦ ?_⟩
  obtain ⟨a, b, e, ha, he, hw⟩ := normalize_frame x
  have hy : ((x.p,m), a • x.u, b • x.u + e • x.v) ∈ anchorSlice c := ⟨hm, hC, hw⟩
  exact slice_basis x m a b e ha he (k (by simpa only [Real.dist_eq, sub_zero] using h₁) _ hy hy)

end Hopf.Ambient.Deformation
