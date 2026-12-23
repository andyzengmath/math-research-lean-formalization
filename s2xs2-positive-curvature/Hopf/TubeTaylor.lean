import Hopf.TubeJets

/-!
# Uniform base derivative estimates for the fourth-order time expansion
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Tube

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {f : B × ℝ → ℝ} {a b c : B → ℝ} {x : B}

/-- Each time coefficient agrees locally with the zero-time slice of a smooth quotient. -/
theorem time_coefficients_smooth (hf : SmoothNear f (x, 0))
    (ht : ∀ᶠ y in 𝓝 x, TimeExpansion (fun t ↦ f (y, t)) (a y) (b y) (c y)) :
    ContDiffAt ℝ ∞ a x ∧ ContDiffAt ℝ ∞ b x ∧ ContDiffAt ℝ ∞ c x := by
  have slice {R : B × ℝ → ℝ} {d : B → ℝ} (hR : SmoothNear R (x, 0))
      (he : ∀ᶠ y in 𝓝 x, R (y, 0) = d y) : ContDiffAt ℝ ∞ d x := by
    have hc : ContDiffAt ℝ ∞ (fun y ↦ R (y, 0)) x :=
      hR.self_of_nhds.comp x (contDiffAt_id.prodMk contDiffAt_const)
    exact hc.congr_of_eventuallyEq (EventuallyEq.symm he)
  have hj := jets_near hf ht
  have h₂ := smooth_timeStep (smooth_timeStep hf)
  have h₃ := smooth_timeStep h₂
  exact ⟨slice h₂ (hj.mono fun _ e ↦ e.2.1), slice h₃ (hj.mono fun _ e ↦ e.2.2.1),
    slice (smooth_timeStep h₃) (hj.mono fun _ e ↦ e.2.2.2)⟩

/-- After subtracting the time polynomial the fifth time quotient is jointly smooth near zero. -/
theorem taylor_remainder_factor (hf : SmoothNear f (x, 0))
    (ht : ∀ᶠ y in 𝓝 x, TimeExpansion (fun t ↦ f (y, t)) (a y) (b y) (c y)) :
    ∃ R : B × ℝ → ℝ, SmoothNear R (x, 0) ∧ ∀ᶠ p : B × ℝ in 𝓝 (x, 0),
      f p - (f (p.1, 0) + p.2 ^ 2 * a p.1 + p.2 ^ 3 * b p.1 + p.2 ^ 4 * c p.1) =
        p.2 ^ 5 • R p := by
  have h₂ := smooth_timeStep (smooth_timeStep hf)
  have h₃ := smooth_timeStep h₂
  have h₄ := smooth_timeStep h₃
  have hj := jets_near hf ht
  refine ⟨_, smooth_timeStep h₄, ?_⟩
  filter_upwards [second_factor hf ht, timeStep_eq h₂, timeStep_eq h₃, timeStep_eq h₄,
    (continuous_fst.tendsto (x, (0 : ℝ))).eventually hj] with p hp h2 h3 h4 hcoeff
  obtain ⟨_, ha, hb, hc⟩ := hcoeff
  rw [hp, h2, h3, h4, ha, hb, hc]
  simp only [smul_eq_mul]
  ring

/-- Uniform fifth-order control of all finite base derivatives on the closed half-radius tube. -/
theorem taylor_base_bounds {K : Set B} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    (hs : ∀ x ∈ K, ∀ t : ℝ, |t| < r → ContDiffAt ℝ ∞ f (x, t))
    (h : ∀ x ∈ K, SmoothNear f (x, 0) ∧
      ∀ᶠ y in 𝓝 x, TimeExpansion (fun t ↦ f (y, t)) (a y) (b y) (c y)) :
    BaseEstimate (fun p ↦ f p -
      (f (p.1, 0) + p.2 ^ 2 * a p.1 + p.2 ^ 3 * b p.1 + p.2 ^ 4 * c p.1)) 5 K (r / 2) := by
  refine fixed_base_bounds (e := fun p ↦ f p -
    (f (p.1, 0) + p.2 ^ 2 * a p.1 + p.2 ^ 3 * b p.1 + p.2 ^ 4 * c p.1)) hK 5 hr ?_ ?_
  · intro x hx t ht
    obtain ⟨hf, he⟩ := h x hx
    obtain ⟨ha, hb, hc⟩ := time_coefficients_smooth hf he
    have hz : ContDiffAt ℝ ∞ (fun p : B × ℝ ↦ f (p.1, 0)) (x, t) :=
      hf.self_of_nhds.comp (f := fun p : B × ℝ ↦ (p.1, (0 : ℝ))) (x, t)
        (contDiffAt_fst.prodMk contDiffAt_const)
    refine (hs x hx t ht).sub (((hz.add ?_).add ?_).add ?_)
    · exact (contDiffAt_snd.pow 2).mul (ha.comp _ contDiffAt_fst)
    · exact (contDiffAt_snd.pow 3).mul (hb.comp _ contDiffAt_fst)
    · exact (contDiffAt_snd.pow 4).mul (hc.comp _ contDiffAt_fst)
  · intro x hx
    exact taylor_remainder_factor (h x hx).1 (h x hx).2

end Hopf.Tube
