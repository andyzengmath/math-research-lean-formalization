import Hopf.Sheared
import Hopf.Angles

/-!
# Uniform comparison for the concrete metric

The two coefficient estimates below concern only the r = 0 family. The
Taylor remainder, the exterior variation bound, existence of a common
metric window and attainment of a minimum follow from the real geometry.
-/

noncomputable section
namespace Hopf.Ambient

attribute [local irreducible] sec curve firstCoeff secondCoeff

/-- The geometric estimates still needed in and outside the tube.
The initial value and both derivatives refer to the actual metric. -/
def SpatialBounds (a m δ : ℝ) : Prop :=
  ∀ t, 0 < t → t < δ → ∀ x : Frame ℝ,
    a * t^4 ≤ 18 * sec t 0 x ∨
      Local a m t (18 * sec t 0 x) (firstCoeff t x) (secondCoeff t x)

/-- The only coefficient needed for the upper estimate at a fixed frame. -/
def CenterBound (m δ : ℝ) (x : Frame ℝ) : Prop :=
  ∀ t, 0 < t → t < δ → |secondCoeff t x - 16*t^3| ≤ m*t^4

/-- Positivity of the metric, strict positivity in every plane, attainment
and the uniform error for the least sectional curvature. -/
def CurvatureConclusion : Prop :=
  ∃ ε c k : ℝ, 0 < ε ∧ 0 < c ∧ 0 < k ∧
    ∀ t r : ℝ, 0 < t → t < ε → 0 < |r| → |r| ≤ c*t^4 →
      Admissible t r ∧ (∀ y, 0 < sec t r y) ∧
      ∃ x, (∀ y, sec t r x ≤ sec t r y) ∧
        |sec t r x - (8/9)*r^2*t^3| ≤ k*r^2*t^4

private theorem within_of_abs {x y d : ℝ} (h : |x - y| ≤ d) : Within x y d := by
  obtain ⟨lo, hi⟩ := abs_le.mp h
  constructor <;> linarith

private theorem enlarge {x y d e : ℝ} (h : Within x y d) (hle : d ≤ e) : Within x y e :=
  ⟨(sub_le_sub_left hle y).trans h.1, h.2.trans (add_le_add_right hle y)⟩

private theorem local_mono {a m M t base l i : ℝ} (ht : 0 < t) (hm : m ≤ M)
    (h : Local a m t base l i) : Local a M t base l i := by
  obtain ⟨z, w, d, μ, ν, hw, hd, lo, hi, ⟨hn, hred⟩, hl, hi₂⟩ := h
  refine ⟨z, w, d, μ, ν, hw, hd, lo, hi, ⟨hn, ?_⟩, enlarge hl ?_, enlarge hi₂ ?_⟩
  · exact le_trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity))
        (by positivity)) _) hred
  · exact mul_le_mul_of_nonneg_right hm (by positivity)
  · exact mul_le_mul_of_nonneg_right hm (by positivity)

private theorem magnitude_abs {r q : ℝ} (h : Magnitude r q) : |r| = q := by
  rcases h with ⟨hq, rfl | rfl⟩
  · exact abs_of_pos hq
  · rw [abs_neg, abs_of_pos hq]

/-- All remainders and all quantifiers of the comparison are discharged by
the compact real frame calculation. -/
theorem uniform_of_coefficients {a m δ : ℝ} {x₀ : Frame ℝ} (c : Constants a m) (hd : 0 < δ)
    (spatial : SpatialBounds a m δ) (center : CenterBound m δ x₀)
    (zero : ∀ t, 0 < t → t < δ → sec t 0 x₀ = 0 ∧ firstCoeff t x₀ = 0) :
    Uniform sec := by
  obtain ⟨M, D, _, hD, bound⟩ := curvature_taylor
  let b := min δ (min D 1)
  let L := max m M
  have hb : 0 < b := lt_min hd (lt_min hD zero_lt_one)
  have hδ : b ≤ δ := min_le_left _ _
  have hbD : b ≤ D := (min_le_right _ _).trans (min_le_left _ _)
  have hb1 : b ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hm : m ≤ L := le_max_left _ _
  have hML : M ≤ L := le_max_right _ _
  have tay (t : ℝ) (ht : 0 < t) (htb : t < b) (x : Frame ℝ) :
      Taylor (fun r ↦ 18 * sec t r (phi r x)) L b
        (18 * sec t 0 x) (firstCoeff t x) (secondCoeff t x) := by
    intro r q hr hq
    have he := (magnitude_abs hr).trans_lt hq
    dsimp only
    rw [← curve_eq t x (he.trans_le hb1)]
    have hu := (bound t r ((abs_of_pos ht).trans_lt (htb.trans_le hbD))
      (he.trans_le hbD) x).2
    rw [magnitude_abs hr] at hu
    exact enlarge (within_of_abs hu) (mul_le_mul_of_nonneg_right hML (pow_nonneg hr.1.le _))
  apply frame_comparison sec (a := a) (m := L) ⟨c.pos, c.small, c.large.trans hm⟩ hb hb1
  constructor
  · intro t ht hb' x
    rcases spatial t ht (hb'.trans_le hδ) x with away | near
    · refine Or.inl ⟨away, ?_⟩
      intro r q hr hq
      have he := (magnitude_abs hr).trans_lt hq
      have htD : |t| < D := (abs_of_pos ht).trans_lt (hb'.trans_le hbD)
      have hu := (bound t r htD (he.trans_le hbD) x).1
      rw [curve_eq t x (he.trans_le hb1), magnitude_abs hr] at hu
      exact (enlarge (within_of_abs hu) (mul_le_mul_of_nonneg_right hML hr.1.le)).1
    exact Or.inr ⟨_, _, local_mono ht hm near, tay t ht hb' x⟩
  · refine ⟨x₀, ?_⟩
    intro t ht hb'
    have htδ := hb'.trans_le hδ
    obtain ⟨h₀, h₁⟩ := zero t ht htδ
    refine ⟨by rw [h₀, mul_zero], angles 0 0, secondCoeff t x₀, ?_, ?_⟩
    · rw [Phase.scalarTerm_eq]
      exact enlarge (within_of_abs (center t ht htδ)) (mul_le_mul_of_nonneg_right hm
        (by positivity))
    · have htay := tay t ht hb' x₀
      rw [h₁] at htay
      exact htay

theorem conclusion_of_uniform (h : Uniform sec) : CurvatureConclusion := by
  obtain ⟨ε, c, k, he, hc, hk, hbr⟩ := h
  obtain ⟨δ, hd, hadm⟩ := admissible_box
  refine ⟨min ε (min δ 1), min c 1, k, lt_min he (lt_min hd zero_lt_one),
    lt_min hc zero_lt_one, hk, ?_⟩
  intro t r ht hte hr hrb
  obtain ⟨htε, htd⟩ := lt_min_iff.mp hte
  obtain ⟨htδ, ht1⟩ := lt_min_iff.mp htd
  have hsub : |r| ≤ c*t^4 :=
    hrb.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hrt : |r| ≤ t := by
    have hp : t^4 ≤ t^1 := pow_le_pow_of_le_one ht.le ht1.le (by decide)
    rw [pow_one] at hp
    have hm := mul_le_mul_of_nonneg_right (min_le_right c 1) (by positivity : 0 ≤ t^4)
    exact hrb.trans (hm.trans (by simpa using hp))
  have good := hadm t r ((abs_of_pos ht).trans_lt htδ) (hrt.trans_lt htδ)
  have b := hbr t r ht htε (abs_pos.mp hr) (abs_le.mp hsub).1 (abs_le.mp hsub).2
  obtain ⟨x, hx⟩ := sec_minimum good
  refine ⟨good, fun y ↦ (b.1 y).1, x, hx, ?_⟩
  have hi := (b.minimum hx).2
  rw [abs_le]
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

end Hopf.Ambient
