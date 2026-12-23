import Hopf.ShearJets
import Hopf.TimeJetBound
import Hopf.SpatialSlice

/-!
# Bounds for the shear coefficients at a moving equatorial frame

A common neighborhood suffices for the zeroth, second and fourth
orders, since the time estimates are uniform in the direction on
which the spatial differential is evaluated.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
namespace Hopf.Ambient.Deformation
open Cheeger

attribute [local irreducible] linearValue quadraticValue heightSq

theorem slope_time_bound {q : Columns} (hq : q ∈ normalFrames) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ p : ℝ × Columns in 𝓝 (0,q), 0 < p.1 →
      ∀ w : Columns, jetZero n (fun t ↦ fderiv ℝ (linearValue t) p.2 w) →
        |fderiv ℝ (linearValue p.1) p.2 w| ≤ A * p.1^n * ‖w‖ := by
  let F := fun (t : ℝ) (z : Columns) ↦ fderiv ℝ (linearValue t) z
  have h := (coefficients_smooth admissible_zero hq).2.1
  obtain ⟨A,hA,bound⟩ := time_jet_bound (f := F) (spatial_derivative_smooth h) n
  refine ⟨A,hA,?_⟩
  filter_upwards [bound] with p hp
  intro ht w jets
  let L : (Columns →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have hL : ‖L‖ ≤ ‖w‖ := L.opNorm_le_bound (norm_nonneg _) (fun D ↦ by
    rw [mul_comm]
    exact D.le_opNorm w)
  exact (hp ht L jets).trans (mul_le_mul_of_nonneg_left hL (by positivity))

theorem quadratic_time_bound {q : Columns} (hq : q ∈ normalFrames) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ p : ℝ × Columns in 𝓝 (0,q), 0 < p.1 →
      jetZero 4 (fun t ↦ quadraticValue t p.2 - 16*t^3) →
        |quadraticValue p.1 p.2 - 16*p.1^3| ≤ A * p.1^4 := by
  let F := fun (t : ℝ) (z : Columns) ↦ quadraticValue t z - 16*t^3
  have smooth : ContDiffAt ℝ ∞ (fun p : ℝ × Columns ↦ F p.1 p.2) (0,q) :=
    (coefficients_smooth admissible_zero hq).2.2.sub
      (contDiffAt_const.mul (contDiffAt_fst.pow 3))
  obtain ⟨A,hA,bound⟩ := time_jet_bound (f := F) smooth 4
  refine ⟨A,hA,?_⟩
  filter_upwards [bound] with p hp
  intro ht jets
  have k := hp ht (ContinuousLinearMap.id ℝ ℝ) jets
  rw [ContinuousLinearMap.norm_id, mul_one] at k
  exact k

/-- Uniform control at a single time and center, before varying the frame. -/
def CenterJets (A t : ℝ) (e : Frame ℝ) : Prop :=
  linearValue t (columns e) = 0 ∧
  (∀ w, |shearSlope e w t| ≤ A * ‖w‖) ∧
  (∀ w ∈ frameSpace e, |shearSlope e w t| ≤ A * t^2 * ‖w‖) ∧
  (∀ w ∈ torusSpace e, |shearSlope e w t| ≤ A * t^4 * ‖w‖) ∧
  |quadraticValue t (columns e) - 16*t^3| ≤ A * t^4

theorem center_jet_bounds {q : Columns} (hq : q ∈ normalFrames) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ p : ℝ × Columns in 𝓝 (0,q), 0 < p.1 →
      ∀ e : Frame ℝ, columns e = p.2 → heightSq (columns e) = 0 → ShearJets e →
        CenterJets A p.1 e := by
  obtain ⟨a,ha,unif⟩ := slope_time_bound hq 0
  obtain ⟨b,hb,frame⟩ := slope_time_bound hq 2
  obtain ⟨c,hc,flat⟩ := slope_time_bound hq 4
  obtain ⟨d,hd,quad⟩ := quadratic_time_bound hq
  let A := a+b+c+d
  have ct : ContinuousAt (fun p : ℝ × Columns ↦ p.1) (0,q) := continuousAt_fst
  refine ⟨A,by unfold A; positivity,?_⟩
  filter_upwards [ct.eventually equatorial_linear,unif,frame,flat,quad] with p h0 h1 h2 h3 h4
  intro ht e eq he jets
  rw [← eq] at h1 h2 h3 h4
  have bound {k : ℕ} {B : ℝ} (h : B ≤ A) (w : Columns) :
      B * p.1^k * ‖w‖ ≤ A * p.1^k * ‖w‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (norm_nonneg _)
  refine ⟨h0 e he,?_,?_,?_,?_⟩
  · intro w
    have h := h1 ht w (fun k hk ↦ by omega)
    simpa only [pow_zero,mul_one] using! h.trans (bound (by unfold A; linarith) w)
  · exact fun w hw ↦ (h2 ht w (frame_jets he jets hw)).trans (bound (by unfold A; linarith) w)
  · exact fun w hw ↦ (h3 ht w (torus_jets he jets hw)).trans (bound (by unfold A; linarith) w)
  · exact (h4 ht jets.2.2).trans
      (mul_le_mul_of_nonneg_right (by unfold A; linarith) (by positivity))

end Hopf.Ambient.Deformation
