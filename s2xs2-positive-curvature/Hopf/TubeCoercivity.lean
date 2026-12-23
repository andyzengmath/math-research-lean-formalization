import Hopf.TubeDifferential
import Hopf.TubeCompact

/-!
# Uniform lower bounds for nearby fiber Hessians
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

open Set

variable {P V B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

private theorem sphere_bound (A : Form V) (hp : ∀ u, u ≠ 0 → 0 < A u u) :
    ∀ᶠ y : ℝ × Form V in 𝓝 (0,A), ∀ u ∈ Metric.sphere (0 : V) 1, 2 * y.1 < y.2 u u := by
  apply (isCompact_sphere (0 : V) 1).eventually_forall_of_forall_eventually
  intro u hu
  have hn : u ≠ 0 := by
    rw [Metric.mem_sphere, dist_zero_right] at hu
    exact norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hc : Continuous (fun x : (ℝ × Form V) × V ↦ x.1.2 x.2 x.2) := by fun_prop
  have hl : Continuous (fun x : (ℝ × Form V) × V ↦ 2 * x.1.1) := by fun_prop
  exact hl.continuousAt.eventually_lt hc.continuousAt (by simpa using hp u hn)

theorem positive_neighborhood (A : Form V) (hp : ∀ u, u ≠ 0 → 0 < A u u) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ x in 𝓝 A, ∀ u : V, 2 * b * ‖u‖ ^ 2 ≤ x u u := by
  let K := Metric.sphere (0 : V) 1
  have h := sphere_bound A hp
  rw [nhds_prod_eq] at h
  obtain ⟨s,hs,t,ht,he⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hs
  have hm : r / 2 ∈ s := hb (by simp [Metric.mem_ball, abs_of_pos hr, half_lt_self hr])
  refine ⟨r / 2,half_pos hr,?_⟩
  filter_upwards [ht] with x hx
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let u := ‖v‖⁻¹ • v
  have hn := norm_pos_iff.mpr hv
  have hu : u ∈ K := by simp [u, K, norm_smul, hn.ne']
  have huv : ‖v‖ • u = v := smul_inv_smul₀ hn.ne' v
  have h0 : 2 * (r / 2) < x u u :=
    he (show (r / 2,x) ∈ s ×ˢ t from ⟨hm,hx⟩) u hu
  calc
    _ ≤ x u u * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h0.le (sq_nonneg _)
    _ = x (‖v‖ • u) (‖v‖ • u) := by
      rw [map_smul x ‖v‖ u]
      change _ = ‖v‖ • ((x u) (‖v‖ • u))
      rw [map_smul (x u) ‖v‖ u, smul_eq_mul, smul_eq_mul]
      ring
    _ = _ := by rw [huv]

theorem stable_hessian {f : P × V → ℝ} {q : P × V}
    (hf : ContDiffAt ℝ ∞ f q) (hp : PosHess (fun w ↦ f (q.1,w)) q.2) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ x in 𝓝 q, ∀ u : V,
      2 * b * ‖u‖ ^ 2 ≤ fiberHessian f x u u := by
  obtain ⟨b,hb,h⟩ := positive_neighborhood (fiberHessian f q) hp
  exact ⟨b,hb,(smooth_fiberHessian hf).continuousAt.eventually h⟩

/-- A single smaller ball suffices for the time, the normal radius and the growth rate. -/
theorem strong_near {f : (B × ℝ) × V → ℝ} {x : B}
    (hf : SmoothNear f ((x,0),0)) (hp : PosHess (fun w ↦ f ((x,0),w)) 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, ∀ t : ℝ, |t| < r →
      StrongBall r r (fun w ↦ f ((y,t),w)) := by
  obtain ⟨b,hb,he⟩ := stable_hessian hf.self_of_nhds hp
  have hc : ContinuousAt (fun q : B × ℝ × V ↦ ((q.1,q.2.1),q.2.2)) (x,0) := by
    fun_prop
  obtain ⟨s,hs,hg⟩ := prod_radius (hc.eventually (hf.and he))
  refine ⟨min s b,lt_min hs hb,?_⟩
  filter_upwards [hg] with y hy
  intro t ht
  apply StrongBall.shrink (r := s) (b := b) _ (min_le_left s b) (min_le_right s b)
  intro w hw
  have hd : ‖(t,w)‖ < s := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_lt (lt_min_iff.mp ht).1 hw
  exact ⟨fiber_smooth (hy (t,w) hd).1, (hy (t,w) hd).2⟩

end Hopf.Tube
