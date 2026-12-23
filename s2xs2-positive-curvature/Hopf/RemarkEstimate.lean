import Hopf.RemarkError

/-!
# A common time interval for the reduced and ambient estimates
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Tube Cheeger Deformation Slope
open Cheeger.Parametric

variable {K : Path} {b r d t a : ℝ} {hb : Window directions b}
  {Q : Axes → ℝ} {s : Motion} {e : OpenPartialHomeomorph Axes Four} {x : Four}

/-- The controlled time lies inside the smooth implicit branch. Both signs are included. -/
structure Estimate (hb : Window directions b) (K : Path) (Q : Axes → ℝ)
    (a r d C β : ℝ) (s : Motion) : Prop where
  input : Data hb K Q a
  disk : NormalDisk hb r
  time : 0 < d
  constant : 0 < C
  positive : 0 < β
  section_min : Minimizer (bundle hb input.start) r (2*d) s
  exterior : ∀ P ∉ domainTube hb r, ∀ t : ℝ, |t| ≤ d → β ≤ K P t
  weighted : ∀ z : Axes, ∀ t : ℝ, |t| ≤ d → |err hb K Q s z t| ≤ C * |t|^3 * tiltSq z.val
  small : C * d ≤ a/2

theorem Data.estimate (h : Data hb K Q a) :
    ∃ r d C β s, Estimate hb K Q a r d C β s := by
  obtain ⟨r,d,s,hd,hm⟩ := h.start.minimum hb
  obtain ⟨β,hβ,he⟩ := h.start.exterior hd
  obtain ⟨C,ρ,hC,hρ,hw⟩ := h.weighted hm
  let δ := min (min (d/2) ((a/2)/C)) (min (β/2) (ρ/2))
  have ha := h.pos
  have hδ : 0 < δ := lt_min (lt_min (half_pos hm.time) (by positivity))
    (lt_min (half_pos hβ) (half_pos hρ))
  have hl : δ ≤ d/2 ∧ δ ≤ (a/2)/C := le_min_iff.mp (min_le_left _ _)
  have hr : δ ≤ β/2 ∧ δ ≤ ρ/2 := le_min_iff.mp (min_le_right _ _)
  have hs : 2*δ ≤ d := by linarith only [hl.1]
  refine ⟨r,δ,C,β,s,h,hd,hδ,hC,hβ,?_,?_,?_,?_⟩
  · exact ⟨by positivity,hs.trans hm.size,hm.control,
      fun z t ht ↦ hm.root z t (ht.trans_le hs),hm.center,
      fun c hc x hx t ht ↦ hm.smooth c hc x hx t (ht.trans_le hs)⟩
  · exact fun P hp t ht ↦ he P hp t ((ht.trans hr.1).trans_lt (half_lt_self hβ))
  · exact fun z t ht ↦ hw z t ((ht.trans hr.2).trans_lt (half_lt_self hρ))
  · rw [mul_comm]
    exact (le_div_iff₀ hC).mp hl.2

namespace Estimate

variable {C β : ℝ} (h : Estimate hb K Q a r d C β s)

include h

theorem inside (ht : |t| ≤ d) : |t| < 2*d := by linarith only [ht,h.time]

theorem expansion (ht : |t| ≤ d) (z : Axes) :
    |K (project hb (z,s z t)) t - t^2 * Q z| ≤ C * |t|^3 * tiltSq z.val :=
  h.weighted z t ht

theorem derivatives (he : AxisChart e) {U : Set Four} (hu : IsCompact U)
    (hs : U ⊆ e.target) :
    BaseEstimate (fun p ↦ err hb K Q s (e.symm p.1) p.2) 3 U d := by
  simpa only [mul_div_cancel_left₀ d (two_ne_zero : (2 : ℝ) ≠ 0)] using
    h.input.derivatives h.section_min he hu hs

theorem reduced_lower (ht : |t| ≤ d) (z : Axes) :
    a/2 * (t^2 * tiltSq z.val) ≤ reduced (normal hb K) s z t := by
  have hc : C * |t| ≤ a/2 := (mul_le_mul_of_nonneg_left ht h.constant.le).trans h.small
  have hn := tilt_nonneg z.val
  have hu : C * |t|^3 * tiltSq z.val ≤ a/2 * (t^2 * tiltSq z.val) := calc
    _ = C * |t| * (|t|^2 * tiltSq z.val) := by ring
    _ ≤ a/2 * (|t|^2 * tiltSq z.val) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [sq_abs]
  have he := (abs_le.mp ((h.weighted z t ht).trans hu)).1
  unfold err at he
  linarith only [he,mul_le_mul_of_nonneg_left (h.input.bound z) (sq_nonneg t)]

theorem lower (ht : |t| ≤ d) (z : Axes) {v : Four} (hv : ‖v‖ < r) :
    min r (a/2) * (‖v - s z t‖^2 + t^2 * tiltSq z.val) ≤ K (project hb (z,v)) t := by
  rw [mul_add,add_comm]
  exact (add_le_add ((mul_le_mul_of_nonneg_right (min_le_right _ _)
    (mul_nonneg (sq_nonneg t) (tilt_nonneg _))).trans (h.reduced_lower ht z))
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))).trans
      (h.section_min.growth z (h.inside ht) hv)


/-- The two oriented lifts give one minimizing plane. -/
theorem descent (ht : |t| ≤ d) (z : Axes) :
    project hb (reverseAxis z,s (reverseAxis z) t) = project hb (z,s z t) := by
  have hm := h.section_min
  have ht' := h.inside ht
  have ev (w : Axes) (v : Four) :
      normal hb K (reverseAxis w) t (flipFour v) = normal hb K w t v :=
    congrArg (fun P ↦ K P t) (project_flip hb (w,v))
  have hw (y : Axes) : ‖flipFour (s y t)‖ < r :=
    (flipFour_norm _).trans_lt (hm.root y t ht').1
  have h₁ := hm.growth (reverseAxis z) ht' (hw z)
  have h₂ := hm.growth z ht' (hw (reverseAxis z))
  rw [ev] at h₁
  have hf := ev (reverseAxis z) (s (reverseAxis z) t)
  rw [reverse_twice] at hf
  rw [hf] at h₂
  have hr := h.disk.size
  have hl := (le_add_of_nonneg_right (mul_nonneg hr.le (sq_nonneg _))).trans h₂
  have he := nonpos_of_add_le_right (h₁.trans hl)
  have hsol := sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero
    (le_antisymm (nonpos_of_mul_nonpos_right he hr) (sq_nonneg _))))
  rw [← hsol]
  exact project_flip hb (z,s z t)

theorem global (ht : |t| ≤ d) (hne : t ≠ 0) (P : Plane) :
    0 ≤ K P t ∧ (K P t = 0 ↔ Equatorial P) := by
  have ht' := h.inside ht
  have hb' := ht'.trans_le (h.section_min.size.trans h.disk.bound)
  have eq := (h.input.stationary t hb').1 P
  by_cases hp : P ∈ domainTube hb r
  · obtain ⟨z,v,hv,rfl⟩ := hp
    have hl := h.lower ht z hv
    have hr := lt_min h.disk.size (half_pos h.input.pos)
    have hn := mul_nonneg (sq_nonneg t) (tilt_nonneg z.val)
    have hn' := mul_nonneg hr.le (add_nonneg (sq_nonneg ‖v - s z t‖) hn)
    refine ⟨hn'.trans hl,?_,eq⟩
    intro he
    have hz := le_antisymm (hl.trans_eq he) hn'
    rw [mul_eq_zero,or_iff_right hr.ne',add_eq_zero_iff_of_nonneg (sq_nonneg _) hn,
      sq_eq_zero_iff,norm_eq_zero,sub_eq_zero,mul_eq_zero,or_iff_right (pow_ne_zero 2 hne)] at hz
    change Equatorial (project hb (z,v))
    rw [hz.1,(h.input.origin_min h.section_min ht' z hz.2).1,project_zero]
    exact (equatorial_iff _).mpr (anchor_height z.property hz.2)
  have hp' := h.positive.trans_le (h.exterior P hp t ht)
  exact ⟨hp'.le,fun he ↦ (hp'.ne' he).elim,eq⟩

end Estimate

end Hopf.Ambient.Reduction.Auxiliary
