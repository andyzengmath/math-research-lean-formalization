import Hopf.VerticalError
import Hopf.InteriorCurvature
import Hopf.TorusBound

/-!
# Curvature comparison from a local height estimate

A joint neighborhood in time and the height coefficient gives a single positive coefficient on
the compact slice of normalized frames. Basis invariance transfers the resulting background
curvature bound to every independent pair. The fixed-torus estimate identifies the zero planes.
-/

noncomputable section

namespace Hopf.Ambient.Deformation

open Cheeger Filter
open scoped Topology ContDiff

/-- The height-weighted comparison on one frame. -/
def heightBound (t β : ℝ) (x : Frame ℝ) : Prop :=
  18 * sec 0 0 x / 4096 + β * t^4 * heightSq (columns x) ≤ 18 * sec t 0 x

/-- One positive height coefficient and time window for all normalized frames. -/
def HeightComparison : Prop :=
  ∃ β δ : ℝ, 0 < β ∧ 0 < δ ∧ ∀ t, |t| < δ → Admissible t 0 ∧
    ∀ x : Frame ℝ, columns x ∈ normalFrames → heightBound t β x

/-- The comparison near each normalized background-flat frame, jointly in time and coefficient. -/
def HeightLocal : Prop :=
  ∀ z : Frame ℝ, columns z ∈ normalFrames → OnTorus z →
    ∀ᶠ p : (ℝ × ℝ) × Columns in 𝓝 ((0,0),columns z),
      0 < p.1.2 → p.2 ∈ normalFrames → ∀ x : Frame ℝ, columns x = p.2 →
        heightBound p.1.1 p.1.2 x

attribute [local irreducible] sectionValue Admissible

private theorem height_near_positive {z : Columns} (hz : z ∈ normalFrames)
    (hp : 0 < sectionValue 0 0 z.1 z.2.1 z.2.2) :
    ∀ᶠ p : (ℝ × ℝ) × Columns in 𝓝 ((0, 0), z),
      ∀ x : Frame ℝ, columns x = p.2 → heightBound p.1.1 p.1.2 x := by
  have hs {f : (ℝ × ℝ) × Columns → ℝ} (hf : ContDiffAt ℝ ∞ f ((0, 0), z))
      (he : f ((0, 0), z) = 0) :
      ContinuousAt (fun p ↦ 18 * sectionValue (f p) 0 p.2.1 p.2.2.1 p.2.2.2) ((0, 0), z) := by
    have ha : Admissible (f ((0, 0), z)) 0 := by rw [he]; exact admissible_zero
    exact continuousAt_const.mul (smooth_sectionValue hf contDiffAt_const contDiffAt_snd.fst
      contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd ha hz.1 (normal_frame z hz)).continuousAt
  have extra : Continuous (fun p : (ℝ × ℝ) × Columns ↦ p.1.2 * p.1.1^4 * heightSq p.2) :=
    (continuous_fst.snd.mul (continuous_fst.fst.pow 4)).mul
      (heightSq_continuous.comp continuous_snd)
  have lhs := ((hs (f := fun _ ↦ 0) contDiffAt_const rfl).div_const 4096).add extra.continuousAt
  have rhs := hs (f := fun p ↦ p.1.1) contDiffAt_fst.fst rfl
  have margin : 18 * sectionValue 0 0 z.1 z.2.1 z.2.2 / 4096 + 0 * 0^4 * heightSq z <
      18 * sectionValue 0 0 z.1 z.2.1 z.2.2 := by linarith only [hp]
  filter_upwards [lhs.eventually_lt rhs margin] with p e
  intro x hx
  change 18 * sectionValue 0 0 p.2.1 p.2.2.1 p.2.2.2 / 4096 + p.1.2 * p.1.1^4 * heightSq p.2 <
    18 * sectionValue p.1.1 0 p.2.1 p.2.2.1 p.2.2.2 at e
  rw [← hx] at e
  exact e.le

/-- Compactness makes the joint local estimates uniform in the frame. -/
theorem height_of_local (h : HeightLocal) : HeightComparison := by
  let P (s : ℝ × ℝ) (q : Columns) :=
    0 < s.2 → q ∈ normalFrames → ∀ x : Frame ℝ, columns x = q → heightBound s.1 s.2 x
  have near (q : Columns) (hq : q ∈ normalFrames) :
      ∀ᶠ p : (ℝ × ℝ) × Columns in 𝓝 ((0, 0), q), P p.1 p.2 := by
    let x : Frame ℝ := ⟨q.1, q.2.1, q.2.2, hq.1, hq.2.1, hq.2.2.1, normal_frame q hq⟩
    by_cases tor : OnTorus x
    · exact h x hq tor
    · have hp := (background_positive_iff x).mpr tor
      exact (height_near_positive hq hp).mono fun _ e _ _ ↦ e
  have uniform := compact_normalFrames.eventually_forall_of_forall_eventually (P := P) near
  obtain ⟨d, hd, hull⟩ := Metric.eventually_nhds_iff.mp uniform
  obtain ⟨r, hr, box⟩ := admissible_box
  refine ⟨d / 2, min d r, half_pos hd, lt_min hd hr, fun t ht ↦ ?_⟩
  obtain ⟨htd, htr⟩ := lt_min_iff.mp ht
  have inside : dist (t, d / 2) (0, 0) < d := by
    simpa only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_of_pos (half_pos hd)] using
      And.intro htd (half_lt_self hd)
  exact ⟨box t 0 htr (by rwa [abs_zero]), fun x hx ↦ hull inside _ hx (half_pos hd) hx x rfl⟩

private theorem compare_frame {t β : ℝ} (hβ : 0 < β)
    (h : ∀ y : Frame ℝ, columns y ∈ normalFrames → heightBound t β y) (x : Frame ℝ) :
    sec 0 0 x / 4096 ≤ sec t 0 x := by
  obtain ⟨a, b, c, ha, hc, hq⟩ := normalize_frame x
  let q : Columns := (x.p, a • x.u, b • x.u + c • x.v)
  let y : Frame ℝ := ⟨q.1, q.2.1, q.2.2, hq.1, hq.2.1, hq.2.2.1, normal_frame q hq⟩
  have eq (s : ℝ) : sec s 0 y = sec s 0 x := by
    simpa only [sec, y, q, zero_smul, add_zero] using
      sectionValue_basis s 0 x.hp x.u x.v a 0 b c (by simpa using mul_ne_zero ha hc)
  have bound := h y hq
  unfold heightBound at bound
  rw [eq 0, eq t] at bound
  have extra := mul_nonneg (mul_nonneg hβ.le (by positivity : 0 ≤ t^4))
    (heightSq_nonneg (columns y))
  linarith only [bound, extra]

/-- The background comparison and exact zero set for arbitrary independent tangent pairs. -/
theorem curvature_of_height (h : HeightComparison) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → Admissible t 0 ∧
      ∀ x : Frame ℝ, sec 0 0 x / 4096 ≤ sec t 0 x ∧ 0 ≤ sec t 0 x ∧
        (sec t 0 x = 0 ↔ (t = 0 ∧ OnTorus x) ∨
          (aligned eC x.p ∧ aligned eC x.u ∧ aligned eC x.v)) := by
  obtain ⟨β, d, hβ, hd, est⟩ := h
  obtain ⟨r, hr, torus⟩ := torus_lower
  refine ⟨min d r, lt_min hd hr, fun t ht ↦ ?_⟩
  obtain ⟨htd, htr⟩ := lt_min_iff.mp ht
  obtain ⟨ha, bounds⟩ := est t htd
  have zeros := (torus t htr).2
  refine ⟨ha, fun x ↦ ?_⟩
  have bound := compare_frame hβ bounds x
  have base := background_nonneg x
  refine ⟨bound, (div_nonneg base (by norm_num)).trans bound, ?_⟩
  constructor
  · intro zero
    have flat : sec 0 0 x = 0 := by linarith only [base, bound, zero]
    have onTorus := torus_of_zero x flat
    by_cases ht0 : t = 0
    · exact Or.inl ⟨ht0, onTorus⟩
    obtain ⟨m, hm, hp, hu, hv⟩ := onTorus
    have he := ((zeros x m hm hp hu hv).2.mp zero).resolve_left ht0
    exact Or.inr ⟨aligned_of_zero_tilt hm he hp, aligned_of_zero_tilt hm he hu,
      aligned_of_zero_tilt hm he hv⟩
  · rintro (⟨rfl, tor⟩ | ⟨hp, hu, hv⟩)
    · exact (background_zero_iff_torus x).mpr tor
    have hc : dot (eC : Vec) eC = 1 := by norm_num [eC, dot]
    exact (zeros x eC hc hp hu hv).2.mpr (Or.inr (by simp [tiltSq, dot, eA, eB, eC]))

end Hopf.Ambient.Deformation
