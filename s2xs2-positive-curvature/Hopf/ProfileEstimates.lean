import Hopf.ProfileFamily

/-!
# Uniform estimates on the same normal section
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Tube

abbrev Motion := Axes → ℝ → Four

def error (L : Lifts) (s : Motion) (z : Axes) (t : ℝ) : ℝ :=
  reduced (family L) s z t - t^4 * normalProfile z.val

variable {L : Lifts} {b r d : ℝ} {h : NormalDirections L} {hb : Window L b}
  {s : Motion} {e : OpenPartialHomeomorph Axes Four}

/-- Restrict the same critical section to a smaller radius by making time small. -/
theorem restrict_radius (hm : Minimizer (data h hb) r d s)
    {a : ℝ} (ha : 0 < a) (hr : a ≤ r) :
    ∃ δ : ℝ, δ ≤ d ∧ Minimizer (data h hb) a δ s := by
  let : CompactSpace Axes := axes_compact
  obtain ⟨c,hc,he⟩ := (data h hb).uniform_roots ha
  refine ⟨min d (min a c), min_le_left _ _, lt_min hm.time (lt_min ha hc),
    (min_le_right _ _).trans (min_le_left _ _), fun z ↦ (hm.control z).shrink hr,
    ?_, hm.center, ?_⟩
  · intro z t ht
    obtain ⟨htd,ht'⟩ := lt_min_iff.mp ht
    obtain ⟨w,hw⟩ := he z t (lt_min_iff.mp ht').2
    have eq := hm.unique z htd (w := w) ⟨hw.1.trans_le hr,hw.2⟩
    exact eq ▸ hw
  · exact fun c hi x hx t ht ↦ hm.smooth c hi x hx t (lt_min_iff.mp ht).1

theorem axis_member (h : NormalDirections L) (hb : Window L b) (he : AxisChart e) :
    axisFrame e ∈ (data h hb).charts := ⟨e,he,rfl⟩

theorem fourth_eq (h : NormalDirections L) (hb : Window L b) (z : Axes) :
    fourth (family L) (pullScalar id (normalMap L) secondValue)
      (pullScalar id (normalMap L) fourthValue) z = normalProfile z.val :=
  (presentation h hb).profile z

theorem reduced_factor (hm : Minimizer (data h hb) r d s) (he : AxisChart e)
    {x : Four} (hx : x ∈ e.target) :
    ∃ R : Four × ℝ → ℝ, SmoothNear R (x,0) ∧
      ∀ᶠ p : Four × ℝ in 𝓝 (x,0), error L s (e.symm p.1) p.2 = p.2^5 * R p := by
  have hp := presentation h hb
  have hv := (hm.chart_factors hp.taylor (axis_member h hb he) (x := x) hx).2
  obtain ⟨R,hR,hr⟩ := hv.remainder
  refine ⟨R,hR,?_⟩
  filter_upwards [hr] with p heq
  simp only [errorTerm,Function.comp_apply,fourth_eq h hb,smul_eq_mul] at heq
  exact heq

theorem reduced_uniform (hm : Minimizer (data h hb) r d s) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ∀ t : ℝ, |t| ≤ d/2 →
      ‖s z t‖ ≤ C * |t|^2 ∧ |error L s z t| ≤ C * |t|^5 := by
  let : CompactSpace Axes := axes_compact
  have hp := presentation h hb
  obtain ⟨C,hC,he⟩ := hm.uniform_bounds hp.taylor
  refine ⟨C,hC,fun z t ht ↦ ⟨(he z t ht).1,?_⟩⟩
  have bnd := (he z t ht).2.2
  rw [fourth_eq h hb] at bnd
  exact bnd

theorem reduced_derivatives (hm : Minimizer (data h hb) r d s) (he : AxisChart e)
    {K : Set Four} (hk : IsCompact K) (hs : K ⊆ e.target) :
    BaseEstimate (fun p ↦ error L s (e.symm p.1) p.2) 5 K (d/2) := by
  have hp := presentation h hb
  have ht := (hm.chart_bounds hp.taylor (axis_member h hb he) hk hs).remainder
  simp only [Function.comp_def,fourth_eq h hb] at ht
  exact ht

end Hopf.Ambient.Reduction
