import Hopf.Scaled
import Hopf.Sheared

/-!
# The three curvature coefficients on the normalized frame space

Use the ambient triple of vectors for the local topology. At a normalized
frame these functions are ordinary derivatives of the sheared section.
Their joint regularity allows limits at either collinear base locus.
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient

abbrev FrameData := E × E × E

def baseValue (t : ℝ) (z : FrameData) := sheared t 0 z
def linearValue (t : ℝ) (z : FrameData) := deriv (fun r ↦ sheared t r z) 0
def quadraticValue (t : ℝ) (z : FrameData) := deriv (deriv (fun r ↦ sheared t r z)) 0 / 2

def scaledAt (M t : ℝ) (z : FrameData) : Prop :=
  Scaled M t (baseValue t z) (linearValue t z) (quadraticValue t z)

attribute [local irreducible] sectionValue chartMetric

/-- Simultaneous normalization leaves all three coefficients unchanged. -/
theorem normalize_coefficients (x : Frame ℝ) :
    ∃ z ∈ normalFrames, ∀ t : ℝ, baseValue t z = 18 * sec t 0 x ∧
      linearValue t z = firstCoeff t x ∧ quadraticValue t z = secondCoeff t x := by
  obtain ⟨a, b, c, ha, hc, hz⟩ := normalize_frame x
  refine ⟨_, hz, fun t ↦ ?_⟩
  rw [← curve_zero, firstCoeff, secondCoeff, curve_normalize t x a b c ha hc]
  exact ⟨rfl, rfl, rfl⟩

theorem coefficients_smooth {t : ℝ} (ha : Admissible t 0) {z : FrameData}
    (hz : z ∈ normalFrames) :
    ContDiffAt ℝ ∞ (fun p : ℝ × FrameData ↦ baseValue p.1 p.2) (t, z) ∧
    ContDiffAt ℝ ∞ (fun p : ℝ × FrameData ↦ linearValue p.1 p.2) (t, z) ∧
    ContDiffAt ℝ ∞ (fun p : ℝ × FrameData ↦ quadraticValue p.1 p.2) (t, z) := by
  let G := fun y : (ℝ × ℝ) × FrameData ↦ sheared y.1.1 y.1.2 y.2
  have h : ContDiffAt ℝ ∞ G ((t, 0), z) := smooth_sheared_at ha z hz
  have sub {f : (ℝ × ℝ) × FrameData → ℝ} (hf : ContDiffAt ℝ ∞ f ((t, 0), z)) :
      ContDiffAt ℝ ∞ (fun w : ℝ × FrameData ↦ f ((w.1, 0), w.2)) (t, z) :=
    hf.comp (t, z) (f := fun w : ℝ × FrameData ↦ ((w.1, 0), w.2)) (by fun_prop)
  have h₁ := smooth_rDeriv h
  exact ⟨sub h, sub h₁, (sub (smooth_rDeriv h₁)).div_const 2⟩

attribute [local irreducible] baseValue linearValue quadraticValue

private def linearMargin (M : ℝ) (p : ℝ × FrameData) : ℝ :=
  M * baseValue p.1 p.2 * (2*p.1^12 + baseValue p.1 p.2) - p.1^8 * (linearValue p.1 p.2)^2

private def quadraticMargin (M : ℝ) (p : ℝ × FrameData) : ℝ :=
  M * (p.1^12 + baseValue p.1 p.2) - p.1^4 * (quadraticValue p.1 p.2 - 16*p.1^3)^2

private theorem margins (M t : ℝ) (z : FrameData) :
    scaledAt M t z ↔ 0 ≤ linearMargin M (t, z) ∧ 0 ≤ quadraticMargin M (t, z) := by
  simp only [scaledAt, Scaled, linearMargin, quadraticMargin, sub_nonneg]

private theorem margins_continuous (M : ℝ) {t : ℝ} (ha : Admissible t 0) {z : FrameData}
    (hz : z ∈ normalFrames) :
    ContinuousAt (linearMargin M) (t, z) ∧ ContinuousAt (quadraticMargin M) (t, z) := by
  obtain ⟨h, h₁, h₂⟩ := @coefficients_smooth t ha z hz
  have hb := h.continuousAt
  have hl := h₁.continuousAt
  have hi := h₂.continuousAt
  have c (a : ℝ) : ContinuousAt (fun _ : ℝ × FrameData ↦ a) (t, z) := continuousAt_const
  have x : ContinuousAt (fun p : ℝ × FrameData ↦ p.1) (t, z) := continuousAt_fst
  exact ⟨(((c M).mul hb).mul (((c 2).mul (x.pow 12)).add hb)).sub
    ((x.pow 8).mul (hl.pow 2)), ((c M).mul ((x.pow 12).add hb)).sub
      ((x.pow 4).mul ((hi.sub ((c 16).mul (x.pow 3))).pow 2))⟩

/-- Strictly positive background frames automatically satisfy both inequalities
in a full neighborhood of zero time, with multiplier one. -/
theorem scaled_near_positive {z : FrameData} (hz : z ∈ normalFrames) (hp : 0 < baseValue 0 z) :
    ∀ᶠ p : ℝ × FrameData in 𝓝 (0, z), scaledAt 1 p.1 p.2 := by
  obtain ⟨hl, hi⟩ := @margins_continuous 1 0 admissible_zero z hz
  have e : 0 < linearMargin 1 (0, z) := by
    simpa [linearMargin] using mul_pos hp hp
  have f : 0 < quadraticMargin 1 (0, z) := by simpa [quadraticMargin] using hp
  filter_upwards [continuousAt_const.eventually_lt hl e,
    continuousAt_const.eventually_lt hi f] with p a b
  exact (margins _ _ _).mpr ⟨le_of_lt a, le_of_lt b⟩

/-- At fixed admissible time the two inequalities pass to limits of frames. -/
theorem scaled_of_closure {M t : ℝ} (ha : Admissible t 0) {z : FrameData}
    (hz : z ∈ normalFrames) {S : Set FrameData} (hs : z ∈ closure S)
    (h : ∀ w ∈ S, scaledAt M t w) : scaledAt M t z := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hs
  have ext (f : ℝ × FrameData → ℝ) (hf : ContinuousAt f (t, z))
      (pos : ∀ w ∈ S, 0 ≤ f (t, w)) : 0 ≤ f (t, z) := by
    have cont : ContinuousAt (fun w ↦ f (t, w)) z :=
      hf.comp (continuousAt_const.prodMk continuousAt_id)
    exact ge_of_tendsto cont.continuousWithinAt (mem_of_superset self_mem_nhdsWithin pos)
  obtain ⟨h₁, h₂⟩ := @margins_continuous M t ha z hz
  exact (margins _ _ _).mpr
    ⟨ext _ h₁ (fun w hw ↦ ((margins _ _ _).mp (h w hw)).1),
     ext _ h₂ (fun w hw ↦ ((margins _ _ _).mp (h w hw)).2)⟩

end Hopf.Ambient
