import Hopf.ProfileMoving
import Hopf.ProfileDisk

/-!
# A common time and uniform constants on the actual normal disk
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Tube
open Cheeger.Parametric hiding curvature curvature_continuous

variable {b r d t : ℝ} {hb : Window directions b} {s : Motion}

theorem short_time (hm : Minimizer (data directions_normal hb) r d s)
    {a : ℝ} (ha : 0 < a) (hs : a ≤ d) :
    Minimizer (data directions_normal hb) r a s :=
  ⟨ha, hs.trans hm.size, hm.control, fun z t ht ↦ hm.root z t (ht.trans_le hs),
    hm.center, fun c hc x hx t ht ↦ hm.smooth c hc x hx t (ht.trans_le hs)⟩

/-- Pointwise estimates use one pair of constants at all longitudes and axes. -/
structure Bounds (hb : Window directions b) (s : Motion) (r C t : ℝ) : Prop where
  metric : Admissible t 0
  order : ∀ z : Axes, ‖s z t‖ ≤ C * |t|^2
  uniform : ∀ P : FlatLocus, |remainderOn hb s P t| ≤ C * |t|^5
  weighted : ∀ z : Axes, |remainderOn hb s (onFlat z) t| ≤ C * |t|^5 * tiltSq z.val
  lower : ∀ z : Axes, 4/63 * (t^4 * tiltSq z.val) ≤ reduced (family directions) s z t
  exterior : ∀ P ∉ domainTube hb r, 1 / C ≤ curvature P t

private theorem make_bounds (hd : NormalDisk hb r)
    (hm : Minimizer (data directions_normal hb) r d s)
    {a C : ℝ} (ha : 0 < a) (hac : 1/a ≤ C)
    (ext : ∀ P ∉ domainTube hb r, ∀ t : ℝ, |t| < a → a ≤ curvature P t)
    (u : ∀ z, ‖s z t‖ ≤ C * |t|^2 ∧ |error directions s z t| ≤ C * |t|^5)
    (w : ∀ z : Axes, |error directions s z t| ≤ C * |t|^5 * tiltSq z.val)
    (ht : |t| < d) (ht' : |t| < a) (hc : C * |t| ≤ 4/63) :
    Bounds hb s r C t := by
  have had : Admissible t 0 := hb.metric t (ht.trans_le (hm.size.trans hd.bound))
  refine ⟨had,fun z ↦ (u z).1,?_,?_,fun z ↦ reduced_lower z (w z) hc,?_⟩
  · intro P
    have h := (u (orient P)).2
    rw [error, at_minimum hm ht] at h
    exact h
  · intro z
    unfold remainderOn
    rw [reduced_eq hm ht]
    exact w z
  intro P hp
  exact (one_div_le_one_div_of_le (by positivity) hac).trans
    (by rw [one_div_one_div]; exact ext P hp t ht')

theorem common_time (hd : NormalDisk hb r)
    (hm : Minimizer (data directions_normal hb) r d s) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ d/2 ∧ ∀ t : ℝ, |t| ≤ δ → Bounds hb s r C t := by
  obtain ⟨a,ha,he⟩ := outside_tube hb hd.size hd.open_image
  obtain ⟨B,hB,hu⟩ := reduced_uniform hm
  obtain ⟨M,ρ,hM,hρ,hw⟩ := weighted_remainder hm
  let C := max (max B M) (1/a)
  have hC : 0 < C := hB.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  let δ := min (min (d/2) ((4/63)/C)) (min (a/2) (ρ/2))
  have hδ : 0 < δ := lt_min (lt_min (half_pos hm.time) (by positivity))
    (lt_min (half_pos ha) (half_pos hρ))
  have hd' : δ ≤ d/2 := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨C,δ,hC,hδ,hd',?_⟩
  intro t ht
  obtain ⟨⟨hd₂,hc⟩,⟨ha',hρ'⟩⟩ :=
    (show (|t| ≤ d/2 ∧ |t| ≤ (4/63)/C) ∧ (|t| ≤ a/2 ∧ |t| ≤ ρ/2) by
      simpa only [δ, le_min_iff] using ht)
  have hbC : B ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hmC : M ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  apply make_bounds hd hm ha (le_max_right _ _) he _ _
    (hd₂.trans_lt (half_lt_self hm.time)) (ha'.trans_lt (half_lt_self ha))
  · rw [mul_comm]
    exact (le_div_iff₀ hC).mp hc
  · intro z
    obtain ⟨h₁,h₂⟩ := hu z t hd₂
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hbC (by positivity)),
      h₂.trans (mul_le_mul_of_nonneg_right hbC (by positivity))⟩
  · intro z
    exact (hw z t (hρ'.trans_lt (half_lt_self hρ))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmC (by positivity))
        (tilt_nonneg z.val))

end Hopf.Ambient.Reduction
