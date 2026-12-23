import Hopf.TubeDivision
import Hopf.TubeFixedBounds

/-!
# Smooth leading terms and bounds for every base derivative
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

open Set

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Write the expression as a power of time times a smooth factor.
The coefficient is fixed on a neighborhood in the base, so that it can be differentiated. -/
def Leading (e : B × ℝ → V) (n : ℕ) (a : B → V) (x : B) : Prop :=
  ∃ R : B × ℝ → V, SmoothNear R (x,0) ∧
    (e =ᶠ[𝓝 (x,0)] fun p ↦ p.2 ^ n • R p) ∧
    ∀ᶠ y in 𝓝 x, R (y,0) = a y

def errorTerm (e : B × ℝ → V) (n : ℕ) (a : B → V) (p : B × ℝ) : V :=
  e p - p.2 ^ n • a p.1

def BaseEstimate (e : B × ℝ → V) (n : ℕ) (K : Set B) (δ : ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ t : ℝ, |t| ≤ δ → ∀ j ≤ k,
    ‖iteratedFDeriv ℝ j (fun y ↦ e (y,t)) x‖ ≤ C * |t| ^ n

variable {e : B × ℝ → V} {n : ℕ} {a : B → V} {x : B}

theorem Leading.smooth (h : Leading e n a x) : ContDiffAt ℝ ∞ a x := by
  obtain ⟨R,hR,_,he⟩ := h
  have hc : ContDiffAt ℝ ∞ (fun y ↦ R (y,0)) x :=
    hR.self_of_nhds.comp x (contDiffAt_id.prodMk contDiffAt_const)
  exact hc.congr_of_eventuallyEq (EventuallyEq.symm he)

theorem Leading.remainder [CompleteSpace V] (h : Leading e n a x) :
    ∃ S : B × ℝ → V, SmoothNear S (x,0) ∧
      errorTerm e n a =ᶠ[𝓝 (x,0)] fun p ↦ p.2 ^ (n+1) • S p := by
  obtain ⟨R,hR,he,ha⟩ := h
  refine ⟨timeStep R,smooth_timeStep hR,?_⟩
  have h₁ : ∀ᶠ p : B × ℝ in 𝓝 (x,0), R (p.1,0) = a p.1 :=
    (continuous_fst.tendsto (x,(0 : ℝ))).eventually
      (p := fun y ↦ R (y,0) = a y) ha
  filter_upwards [he,h₁,timeStep_eq hR] with p hp hv hq
  change e p - p.2 ^ n • a p.1 = _
  rw [hp,hq,hv,smul_add,add_sub_cancel_left,pow_succ,mul_smul]

theorem leading_bounds [CompleteSpace V] {r : ℝ} (hr : 0 < r)
    {K : Set B} (hk : IsCompact K) (h : ∀ x ∈ K, Leading e n a x)
    (he : ∀ x ∈ K, ∀ t : ℝ, |t| < r → ContDiffAt ℝ ∞ e (x,t)) :
    BaseEstimate e n K (r/2) ∧ BaseEstimate (errorTerm e n a) (n+1) K (r/2) := by
  constructor
  · apply fixed_base_bounds hk n hr he
    intro x hx
    obtain ⟨R,hs,he',_⟩ := h x hx
    exact ⟨R,hs,he'⟩
  · apply fixed_base_bounds hk (n+1) hr _ (fun x hx ↦ (h x hx).remainder)
    intro x hx t ht
    have hc : ContDiffAt ℝ ∞ (fun p : B × ℝ ↦ a p.1) (x,t) :=
      (h x hx).smooth.comp _ contDiffAt_fst
    exact (he x hx t ht).sub ((contDiffAt_snd.pow n).smul hc)

end Hopf.Tube
