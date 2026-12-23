import Hopf.Analysis

/-!
# Uniform quadratic transfer

A compact family with a quadratic bound on the distance to its zero set admits a uniform
perturbation estimate for smooth functions whose values and spatial derivatives vanish there.
-/

namespace Hopf.Ambient.Deformation

open Set Metric Filter
open scoped Topology ContDiff

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private noncomputable def spatialDeriv (G : ℝ × X → Y) (w : ℝ × X) : X →L[ℝ] Y :=
  fderiv ℝ (fun x ↦ G (w.1, x)) w.2

private theorem smooth_spatialDeriv {G : ℝ × X → Y} {w : ℝ × X}
    (h : ContDiffAt ℝ ∞ G w) : ContDiffAt ℝ ∞ (spatialDeriv G) w := by
  let H (v : ℝ × X) (x : X) := G (v.1, x)
  have hc : ContDiffAt ℝ ∞ (Function.uncurry H) (w, w.2) :=
    h.comp (w, w.2) (f := fun p : (ℝ × X) × X ↦ (p.1.1, p.2)) (by fun_prop)
  exact hc.fderiv (g := fun v : ℝ × X ↦ v.2) (m := ∞) (by fun_prop) (by simp)

private theorem diff_spatial_slice {G : ℝ × X → Y} {w : ℝ × X} (h : ContDiffAt ℝ 1 G w) :
    DifferentiableAt ℝ (fun x ↦ G (w.1, x)) w.2 :=
  (h.comp w.2 (f := fun x ↦ (w.1, x)) (by fun_prop)).differentiableAt_one

private theorem quadratic_on_ball (f : X → ℝ) (q z : X) {C : ℝ} (hC : 0 ≤ C)
    (fq : f q = 0) (dq : fderiv ℝ f q = 0)
    (hf : ∀ x ∈ closedBall q ‖z - q‖, DifferentiableAt ℝ f x)
    (hd : ∀ x ∈ closedBall q ‖z - q‖, DifferentiableAt ℝ (fderiv ℝ f) x)
    (hb : ∀ x ∈ closedBall q ‖z - q‖, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) :
    |f z| ≤ C * ‖z - q‖^2 := by
  have cv := convex_closedBall q ‖z - q‖
  have hq := mem_closedBall_self (x := q) (norm_nonneg (z - q))
  have hz : z ∈ closedBall q ‖z - q‖ := by simp [mem_closedBall, dist_eq_norm]
  have grad (x) (hx : x ∈ closedBall q ‖z - q‖) : ‖fderiv ℝ f x‖ ≤ C * ‖z - q‖ := by
    have est := cv.norm_image_sub_le_of_norm_fderiv_le hd hb hq hx
    rw [dq, sub_zero] at est
    have hr : ‖x - q‖ ≤ ‖z - q‖ := by simpa [mem_closedBall, dist_eq_norm] using hx
    exact est.trans (mul_le_mul_of_nonneg_left hr hC)
  have est := cv.norm_image_sub_le_of_norm_fderiv_le hf grad hq hz
  simpa only [fq, sub_zero, Real.norm_eq_abs, pow_two, mul_assoc] using est

/-- Smooth perturbations with a vanishing spatial first jet on the zero set are uniformly
small relative to a continuous weight controlling the squared distance to that set. -/
theorem quadratic_transfer {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X) (hK : IsCompact K) (ρ : X → ℝ) (hρ : Continuous ρ)
    (near : ∀ z ∈ K, ∃ q ∈ K, ρ q = 0 ∧ ‖z - q‖^2 ≤ 4 * ρ z)
    (J : ℝ → X → ℝ)
    (hs : ∀ z ∈ K, ContDiffAt ℝ ∞ (fun w : ℝ × X ↦ J w.1 w.2) (0, z))
    {d : ℝ} (hd : 0 < d)
    (h0 : ∀ t, |t| < d → ∀ q ∈ K, ρ q = 0 → J t q = 0 ∧ fderiv ℝ (J t) q = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → ∀ z ∈ K, |J t z - J 0 z| ≤ ε * ρ z := by
  let G (p : ℝ × X) := J p.1 p.2
  let F (p : ℝ × X) := J p.1 p.2 - J 0 p.2
  let D := spatialDeriv F
  let H := spatialDeriv D
  have sF (z) (hz : z ∈ K) : ContDiffAt ℝ ∞ F (0, z) :=
    (hs z hz).sub ((hs z hz).comp (0, z) (f := fun p : ℝ × X ↦ (0, p.2)) (by fun_prop))
  have zeroH (z : X) : H (0, z) = 0 := by simp [H, D, spatialDeriv, F]
  have localBound (a) (ha : a ∈ K) : ∀ᶠ p : ℝ × X in 𝓝 (0, a),
      p.2 ∈ K → |F p| ≤ ε * ρ p.2 := by
    have hweight : ContinuousAt (fun p : ℝ × X ↦ ρ p.2) (0, a) :=
      hρ.continuousAt.comp continuousAt_snd
    by_cases hzero : ρ a = 0
    · have hD := smooth_spatialDeriv (sF a ha)
      have hH := smooth_spatialDeriv hD
      have hHsmall : ‖H (0, a)‖ < ε / 4 := by rw [zeroH, norm_zero]; positivity
      have smoothNear {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : ℝ × X → Y}
          (sg : ContDiffAt ℝ ∞ g (0, a)) : ∀ᶠ p in 𝓝 (0, a), ContDiffAt ℝ 1 g p :=
        (sg.of_le (m := 1) (by simp)).eventually (by simp)
      have ht₀ : |((0, a) : ℝ × X).1| < d := by simpa using hd
      have good : ∀ᶠ p : ℝ × X in 𝓝 (0, a), ContDiffAt ℝ 1 G p ∧
          ContDiffAt ℝ 1 F p ∧ ContDiffAt ℝ 1 D p ∧ ‖H p‖ < ε / 4 ∧ |p.1| < d :=
        (smoothNear (hs a ha)).and ((smoothNear (sF a ha)).and ((smoothNear hD).and
          ((hH.continuousAt.norm.eventually_lt continuousAt_const hHsmall).and
            (continuousAt_fst.abs.eventually_lt continuousAt_const ht₀))))
      obtain ⟨R, hR, hgood⟩ := Metric.eventually_nhds_iff.mp good
      have hR' : 0 < R / 4 := by positivity
      have weightSmall : (4 : ℝ) * ρ a < (R / 4)^2 := by rw [hzero, mul_zero]; positivity
      have hw : ContinuousAt (fun p : ℝ × X ↦ 4 * ρ p.2) (0, a) :=
        continuousAt_const.mul hweight
      filter_upwards [Metric.ball_mem_nhds ((0, a) : ℝ × X) hR',
        hw.eventually_lt continuousAt_const weightSmall] with p hp hw'
      intro hpK
      obtain ⟨q, hqK, hqρ, hqdist⟩ := near p.2 hpK
      have sep : ‖p.2 - q‖ < R / 4 := by
        by_contra! h
        exact (not_lt_of_ge ((sq_le_sq₀ hR'.le (norm_nonneg _)).mpr h)) (hqdist.trans_lt hw')
      have hclose : |p.1| < R / 4 ∧ dist p.2 a < R / 4 := by
        simpa only [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] using hp
      have closeq : dist q a ≤ ‖p.2 - q‖ + dist p.2 a := by
        simpa only [dist_comm q p.2, dist_eq_norm p.2 q] using dist_triangle q p.2 a
      have inRegion (x) (hx : x ∈ closedBall q ‖p.2 - q‖) :
          dist (p.1, x) (0, a) < R := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
        refine ⟨by linarith [hclose.1], ?_⟩
        change dist x a < R
        have hdist := dist_triangle x q a
        have hball := mem_closedBall.mp hx
        linarith only [hdist, hball, closeq, sep, hclose.2, hR]
      have hreg := hgood (inRegion q (mem_closedBall_self (norm_nonneg _)))
      have htq := h0 p.1 hreg.2.2.2.2 q hqK hqρ
      have h₀q := h0 0 (by simpa using hd) q hqK hqρ
      have d₀ : DifferentiableAt ℝ (J 0) q :=
        diff_spatial_slice ((hs q hqK).of_le (m := 1) (by simp))
      have dt : DifferentiableAt ℝ (J p.1) q := diff_spatial_slice hreg.1
      have val : F (p.1, q) = 0 := by simp [F, htq.1, h₀q.1]
      have grad : fderiv ℝ (fun x ↦ F (p.1, x)) q = 0 := by
        change fderiv ℝ (J p.1 - J 0) q = 0
        rw [fderiv_sub dt d₀, htq.2, h₀q.2, sub_zero]
      have est := quadratic_on_ball (fun x ↦ F (p.1, x)) q p.2 (C := ε / 4)
        (by positivity) val grad
        (fun x hx ↦ diff_spatial_slice (hgood (inRegion x hx)).2.1)
        (fun x hx ↦ diff_spatial_slice (hgood (inRegion x hx)).2.2.1)
        (fun x hx ↦ (hgood (inRegion x hx)).2.2.2.1.le)
      calc
        |F p| ≤ (ε / 4) * ‖p.2 - q‖^2 := est
        _ ≤ (ε / 4) * (4 * ρ p.2) := mul_le_mul_of_nonneg_left hqdist (by positivity)
        _ = ε * ρ p.2 := by ring
    · obtain ⟨q, _, _, hq⟩ := near a ha
      have hr : 0 < ρ a := lt_of_le_of_ne (by linarith [sq_nonneg ‖a - q‖]) (Ne.symm hzero)
      have hlt : |F (0, a)| < ε * ρ a := by simpa [F] using mul_pos he hr
      have hc : ContinuousAt (fun p : ℝ × X ↦ ε * ρ p.2) (0, a) := continuousAt_const.mul hweight
      filter_upwards [(sF a ha).continuousAt.abs.eventually_lt hc hlt] with p hp
      exact fun _ ↦ hp.le
  have uniform := hK.eventually_forall_of_forall_eventually (P := fun t z ↦
    z ∈ K → |F (t, z)| ≤ ε * ρ z) localBound
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp uniform
  exact ⟨δ, hδ, fun t ht z hz ↦ hball (by simpa only [Real.dist_eq, sub_zero] using ht) z hz hz⟩

end Hopf.Ambient.Deformation
