import Hopf.TubeLemma
import Hopf.QuadraticTransfer

/-!
# A compact weighted estimate for local Taylor errors
-/

namespace Hopf.Ambient.Reduction

open Set Metric Filter
open scoped Topology ContDiff

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem bound_from_zero_jet (u : X → ℝ) (q x : X) {M : ℝ} (hM : 0 ≤ M)
    (hval : u q = 0) (hgrad : fderiv ℝ u q = 0)
    (hs : ∀ y ∈ closedBall q ‖x - q‖, ContDiffAt ℝ ∞ u y)
    (hh : ∀ y ∈ closedBall q ‖x - q‖, ‖Tube.hess u y‖ ≤ M) :
    |u x| ≤ M * ‖x - q‖ ^ 2 := by
  let B := closedBall q ‖x - q‖
  have cv : Convex ℝ B := convex_closedBall _ _
  have hq : q ∈ B := mem_closedBall_self (norm_nonneg _)
  have hx : x ∈ B := by simp [B, mem_closedBall, dist_eq_norm]
  have grad (y) (hy : y ∈ B) : ‖fderiv ℝ u y‖ ≤ M * ‖x - q‖ := by
    have est := cv.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ u)
      (fun z hz ↦ ((hs z hz).fderiv_right (m := 1) (by simp)).differentiableAt_one)
      hh hq hy
    rw [hgrad, sub_zero] at est
    exact est.trans (mul_le_mul_of_nonneg_left (by simpa [B, mem_closedBall, dist_eq_norm]
      using hy) hM)
  have est := cv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hs z hz).differentiableAt (by simp)) grad hq hx
  simpa only [hval, sub_zero, Real.norm_eq_abs, pow_two, mul_assoc] using est

private theorem eventually_norm_le {Z Y : Type} [TopologicalSpace Z] [NormedAddCommGroup Y]
    {F : Z → Y} {p : Z} (h : ContinuousAt F p) :
    ∀ᶠ v in 𝓝 p, ‖F v‖ ≤ ‖F p‖ + 1 :=
  h.norm.tendsto.eventually_le_const (lt_add_one ‖F p‖)

private theorem local_factor_bound {K : Set X} {ρ : X → ℝ} (hc : Continuous ρ)
    (near : ∀ z ∈ K, ∃ q ∈ K, ρ q = 0 ∧ ‖z - q‖ ^ 2 ≤ 4 * ρ z)
    {a : X} (ha : a ∈ K) {g : X × ℝ → ℝ} (hg : Tube.SmoothNear g (a, 0))
    (hjet : ∀ᶠ p : X × ℝ in 𝓝 (a, 0), p.1 ∈ K → ρ p.1 = 0 → p.2 ≠ 0 →
      g p = 0 ∧ fderiv ℝ (fun y ↦ g (y, p.2)) p.1 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : X × ℝ in 𝓝 (a, 0), p.1 ∈ K → p.2 ≠ 0 →
      |g p| ≤ C * ρ p.1 := by
  have hρ : ContinuousAt (fun p : X × ℝ ↦ ρ p.1) (a, 0) := hc.continuousAt.comp continuousAt_fst
  by_cases hzero : ρ a = 0
  · let G (p : ℝ × X) := g p.swap
    let H (p : X × ℝ) : Tube.Form X := Tube.fiberHessian G p.swap
    have sG : ContDiffAt ℝ ∞ G (0, a) := hg.self_of_nhds.comp (0, a)
      (contDiffAt_snd.prodMk contDiffAt_fst)
    have sH : ContDiffAt ℝ ∞ H (a, 0) := (Tube.smooth_fiberHessian sG).comp
      (a, (0 : ℝ)) (contDiffAt_snd.prodMk contDiffAt_fst)
    let M : ℝ := ‖H (a, 0)‖ + 1
    have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg (H (a, 0))) one_pos
    have bound : ∀ᶠ p in 𝓝 (a, (0 : ℝ)), ‖H p‖ ≤ M :=
      eventually_norm_le (F := H) sH.continuousAt
    have good : ∀ᶠ p : X × ℝ in 𝓝 (a, 0), ContDiffAt ℝ ∞ g p ∧ ‖H p‖ ≤ M ∧
        (p.1 ∈ K → ρ p.1 = 0 → p.2 ≠ 0 →
          g p = 0 ∧ fderiv ℝ (fun y ↦ g (y, p.2)) p.1 = 0) :=
      hg.and (bound.and hjet)
    obtain ⟨R, hR, hgood⟩ := Metric.eventually_nhds_iff.mp good
    have hsmall : 4 * ρ a < (R / 4) ^ 2 := by rw [hzero, mul_zero]; positivity
    have hw : ContinuousAt (fun p : X × ℝ ↦ 4 * ρ p.1) (a, 0) := continuousAt_const.mul hρ
    have hquarter : 0 < R / 4 := by positivity
    refine ⟨4 * M, by positivity, ?_⟩
    filter_upwards [Metric.ball_mem_nhds ((a, 0) : X × ℝ) hquarter,
      hw.eventually_lt continuousAt_const hsmall] with p hp hwp
    intro hpK ht
    obtain ⟨q, hqK, hqρ, hqdist⟩ := near p.1 hpK
    have sep : ‖p.1 - q‖ < R / 4 := by
      by_contra! h
      exact (not_lt_of_ge ((sq_le_sq₀ hquarter.le (norm_nonneg _)).mpr h)) (hqdist.trans_lt hwp)
    have close : dist p.1 a < R / 4 ∧ |p.2| < R / 4 := by
      simpa only [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] using hp
    have dq : dist q a ≤ ‖p.1 - q‖ + dist p.1 a := by
      simpa only [dist_comm q p.1, dist_eq_norm p.1 q] using dist_triangle q p.1 a
    have region (y) (hy : y ∈ closedBall q ‖p.1 - q‖) : dist (y, p.2) (a, 0) < R := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
      constructor
      · change dist y a < R
        linarith only [dist_triangle y q a, mem_closedBall.mp hy, dq, sep, close.1, hR]
      · linarith only [close.2, hR]
    obtain ⟨hv, hd⟩ := (hgood (region q (mem_closedBall_self (norm_nonneg _)))).2.2 hqK hqρ ht
    have hs (y) (hy : y ∈ closedBall q ‖p.1 - q‖) :
        ContDiffAt ℝ ∞ (fun w ↦ g (w, p.2)) y :=
      (hgood (region y hy)).1.comp y (f := fun w : X ↦ (w, p.2)) (by fun_prop)
    have est := bound_from_zero_jet (fun w ↦ g (w, p.2)) q p.1 hM.le hv hd hs
      (fun y hy ↦ (hgood (region y hy)).2.1)
    calc
      |g p| ≤ M * ‖p.1 - q‖ ^ 2 := est
      _ ≤ M * (4 * ρ p.1) := mul_le_mul_of_nonneg_left hqdist hM.le
      _ = 4 * M * ρ p.1 := by ring
  · obtain ⟨q, _, _, hq⟩ := near a ha
    have hr : 0 < ρ a := lt_of_le_of_ne (by linarith [sq_nonneg ‖a - q‖]) (Ne.symm hzero)
    let C := (|g (a, 0)| + 1) / ρ a
    have hC : 0 < C := div_pos (by positivity) hr
    have hlt : |g (a, 0)| < C * ρ a := by simp [C, hr.ne']
    have hCρ : ContinuousAt (fun p : X × ℝ ↦ C * ρ p.1) (a, 0) := continuousAt_const.mul hρ
    refine ⟨C, hC, ?_⟩
    filter_upwards [hg.self_of_nhds.continuousAt.abs.eventually_lt hCρ hlt] with p hp
    exact fun _ _ ↦ hp.le

/-- A compact distance-to-zero estimate promotes local Taylor factors with vanishing
spatial first jets on the zero set to one weighted bound for the whole family. -/
theorem weighted_error {K : Set X} (hK : IsCompact K) (ρ : X → ℝ) (hc : Continuous ρ)
    (near : ∀ z ∈ K, ∃ q ∈ K, ρ q = 0 ∧ ‖z - q‖ ^ 2 ≤ 4 * ρ z)
    (f : ↥K → ℝ → ℝ) (n : ℕ)
    (h : ∀ a ∈ K, ∃ g : X × ℝ → ℝ, Tube.SmoothNear g (a, 0) ∧
      ∀ᶠ p : X × ℝ in 𝓝 (a, 0), ∀ hz : p.1 ∈ K,
        f ⟨p.1, hz⟩ p.2 = p.2 ^ n * g p ∧ (ρ p.1 = 0 → p.2 ≠ 0 →
          g p = 0 ∧ fderiv ℝ (fun y ↦ g (y, p.2)) p.1 = 0)) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ z : ↥K, ∀ t : ℝ, |t| < d →
      |f z t| ≤ C * |t| ^ n * ρ z.val := by
  let P (r : ℝ) (x : X) := ∀ hx : x ∈ K, ∀ t : ℝ, |t| < r →
    r * |f ⟨x, hx⟩ t| ≤ |t| ^ n * ρ x
  have mono {x : X} {r s : ℝ} (_ : 0 < s) (hs : s ≤ r) (hr : P r x) : P s x :=
    fun hx t ht ↦ (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans (hr hx t (ht.trans_le hs))
  obtain ⟨d, hd, hu⟩ := Tube.compact_radius hK (P := P) mono (by
    intro a ha
    obtain ⟨g, hg, he⟩ := h a ha
    obtain ⟨C, hC, hb⟩ := local_factor_bound hc near ha hg
      (he.mono fun _ hh hz ↦ (hh hz).2)
    have hb' : ∀ᶠ p : X × ℝ in 𝓝 (a, 0), p.1 ∈ K → |g p| ≤ C * ρ p.1 := by
      filter_upwards [hg, hb.eventually_nhds] with p hsm hloc hp
      by_cases ht : p.2 = 0
      · have hm : Tendsto (fun s : ℝ ↦ (p.1, s)) (𝓝[≠] p.2) (𝓝 p) :=
          (continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        apply le_of_tendsto (hsm.continuousAt.abs.tendsto.comp hm)
        filter_upwards [hm.eventually hloc, self_mem_nhdsWithin] with s hs hne
        exact hs hp (by simpa [ht] using hne)
      · exact hloc.self_of_nhds hp ht
    obtain ⟨r, hr, hloc⟩ := Tube.prod_radius (hb'.and he)
    refine ⟨min r C⁻¹, lt_min hr (inv_pos.mpr hC), ?_⟩
    filter_upwards [hloc] with x hx
    intro hxK t ht
    have H := hx t (by simpa [Real.norm_eq_abs] using ht.trans_le (min_le_left _ _))
    have hgx := H.1 hxK
    rw [(H.2 hxK).1, abs_mul, abs_pow]
    calc
      min r C⁻¹ * (|t| ^ n * |g (x, t)|) ≤ C⁻¹ * (|t| ^ n * |g (x, t)|) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ C⁻¹ * (|t| ^ n * (C * ρ x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgx (by positivity)) (by positivity)
      _ = |t| ^ n * ρ x := by field_simp)
  refine ⟨d⁻¹, d, inv_pos.mpr hd, hd, ?_⟩
  intro z t ht
  rw [mul_assoc, ← div_eq_inv_mul]
  exact (le_div_iff₀' hd).mpr (hu z z.property z.property t ht)

end Hopf.Ambient.Reduction
