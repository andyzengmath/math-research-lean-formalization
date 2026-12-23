import Hopf.JetDirections
import Hopf.TimeJetBound

/-! # Two-sided uniform coefficient estimates for equatorial frames -/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Cheeger Deformation

private theorem bilateral_time_bound {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → X → Y} {a : X}
    (hs : ContDiffAt ℝ ∞ (fun p : ℝ × X ↦ f p.1 p.2) (0,a)) {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℝ × X in 𝓝 (0,a), ∀ L : Y →L[ℝ] ℝ,
      jetZero n (fun t ↦ L (f t p.2)) → |L (f p.1 p.2)| ≤ C * |p.1|^n * ‖L‖ := by
  let R (p : ℝ × X) := (-p.1,p.2)
  have hr : ContDiffAt ℝ ∞ R (0,a) := contDiffAt_fst.neg.prodMk contDiffAt_snd
  have he : R (0,a) = (0,a) := by simp [R]
  have hs' := (he.symm ▸ hs).comp (0,a) hr
  obtain ⟨A,hA,hp⟩ := time_jet_bound hs n
  obtain ⟨B,hB,hm⟩ := time_jet_bound (f := fun t x ↦ f (-t) x) hs' n
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  have hback : Tendsto R (𝓝 (0,a)) (𝓝 (0,a)) := he ▸ hr.continuousAt
  filter_upwards [hp, hback.eventually hm] with p pos neg
  intro L h
  have widen {u M : ℝ} (hu : 0 ≤ u) (hM : M ≤ max A B) :
      M * u^n * ‖L‖ ≤ max A B * u^n * ‖L‖ := by gcongr
  rcases lt_trichotomy p.1 0 with ht | ht | ht
  · have hh : jetZero n (fun t ↦ L (f (-t) p.2)) := by
      intro k hk
      simp only [iteratedDeriv_comp_neg k (fun t ↦ L (f t p.2)), neg_zero, h k hk, smul_zero]
    have b := neg (neg_pos.mpr ht) L hh
    change |L (f (- -p.1) p.2)| ≤ B * (-p.1)^n * ‖L‖ at b
    rw [neg_neg] at b
    rw [abs_of_neg ht]
    exact b.trans (widen (neg_nonneg.mpr ht.le) (le_max_right A B))
  · have hz : L (f 0 p.2) = 0 := by simpa only [iteratedDeriv_zero] using h 0 hn
    simp [ht, hz, hn.ne']
  · rw [abs_of_pos ht]
    exact (pos ht L h).trans (widen ht.le (le_max_left A B))

private theorem compact_time_bound {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → X → Y} {K : Set X} (hK : IsCompact K)
    (hs : ∀ a ∈ K, ContDiffAt ℝ ∞ (fun p : ℝ × X ↦ f p.1 p.2) (0,a)) {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, ∀ L : Y →L[ℝ] ℝ,
      jetZero n (fun s ↦ L (f s x)) → |L (f t x)| ≤ C * |t|^n * ‖L‖ := by
  let P (C t : ℝ) (x : X) := ∀ L : Y →L[ℝ] ℝ, jetZero n (fun s ↦ L (f s x)) →
    |L (f t x)| ≤ C * |t|^n * ‖L‖
  have mono {C D t : ℝ} {x : X} (h : C ≤ D) (hp : P C t x) : P D t x :=
    fun L j ↦ (hp L j).trans (by gcongr)
  apply hK.induction_on (p := fun S ↦ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ S, P C t x)
  · exact ⟨1, zero_lt_one, .of_forall fun _ _ h ↦ False.elim h⟩
  · rintro _ _ h ⟨C,hC,hp⟩
    exact ⟨C,hC,hp.mono fun _ b x hx ↦ b x (h hx)⟩
  · rintro _ _ ⟨C,hC,hp⟩ ⟨D,_,hq⟩
    refine ⟨max C D, hC.trans_le (le_max_left _ _), ?_⟩
    filter_upwards [hp,hq] with t hp' hq'
    rintro x (hx | hx)
    · exact mono (le_max_left _ _) (hp' x hx)
    · exact mono (le_max_right _ _) (hq' x hx)
  · intro x hx
    obtain ⟨C,hC,hp⟩ := bilateral_time_bound (hs x hx) hn
    rw [nhds_prod_eq] at hp
    obtain ⟨u,hu,v,hv,b⟩ := eventually_prod_iff.mp hp
    exact ⟨{y | v y}, mem_nhdsWithin_of_mem_nhds hv, C, hC, hu.mono fun _ ht _ hy ↦ b ht hy⟩

attribute [local irreducible] linearValue quadraticValue

private theorem slope_bound {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ e : Frame ℝ, columns e ∈ normalFrames →
      ∀ w : E, jetZero n (verticalSlope e w) → |verticalSlope e w t| ≤ C * |t|^n * ‖w‖ := by
  let F (t : ℝ) (x : Columns) :=
    (fderiv ℝ (linearValue t) x).comp liftHeights.toContinuousLinearMap
  have smooth (a : Columns) (ha : a ∈ normalFrames) :
      ContDiffAt ℝ ∞ (fun p : ℝ × Columns ↦ F p.1 p.2) (0,a) :=
    (spatial_derivative_smooth (coefficients_smooth admissible_zero ha).2.1).clm_comp
      contDiffAt_const
  obtain ⟨C,hC,h⟩ := compact_time_bound compact_normalFrames smooth hn
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with t b
  intro e he w j
  let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have hL : ‖L‖ ≤ ‖w‖ := L.opNorm_le_bound (norm_nonneg _) (fun D ↦ by
    rw [mul_comm]
    exact D.le_opNorm w)
  exact (b (columns e) he L j).trans (mul_le_mul_of_nonneg_left hL (by positivity))

/-- One constant and a two-sided time neighborhood for all normalized equatorial frames
satisfying the pointwise shear jet tests. -/
theorem uniform_jets :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ e : Frame ℝ, columns e ∈ normalFrames →
      heightSq (columns e) = 0 → ShearJets e →
      (∀ w : E, |verticalSlope e w t| ≤ C * t^2 * ‖w‖) ∧
      (∀ w ∈ tiltHeights e, |verticalSlope e w t| ≤ C * t^4 * ‖w‖) ∧
      |quadraticValue t (columns e) - 16*t^3| ≤ C * t^4 := by
  let Q (t : ℝ) (x : Columns) := quadraticValue t x - 16*t^3
  have smooth (a : Columns) (ha : a ∈ normalFrames) :
      ContDiffAt ℝ ∞ (fun p : ℝ × Columns ↦ Q p.1 p.2) (0,a) :=
    (coefficients_smooth admissible_zero ha).2.2.sub
      (contDiffAt_const.mul (contDiffAt_fst.pow 3))
  obtain ⟨A,hA,h₂⟩ := slope_bound (n := 2) (by decide)
  obtain ⟨B,hB,h₄⟩ := slope_bound (n := 4) (by decide)
  obtain ⟨D,hD,hq⟩ := compact_time_bound compact_normalFrames smooth (n := 4) (by decide)
  refine ⟨A+B+D, by positivity, ?_⟩
  filter_upwards [h₂,h₄,hq] with t b₂ b₄ bq
  intro e he _ j
  have h2 : |t|^2 = t^2 := sq_abs t
  have h4 : |t|^4 = t^4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have widen {a p : ℝ} (ha : a ≤ A+B+D) (hp : 0 ≤ p) (w : E) :
      a * p * ‖w‖ ≤ (A+B+D) * p * ‖w‖ := by gcongr
  refine ⟨fun w ↦ ?_, fun w hw ↦ ?_, ?_⟩
  · rw [h2] at b₂
    exact (b₂ e he w (j.1 w)).trans (widen (by linarith) (sq_nonneg t) w)
  · rw [h4] at b₄
    exact (b₄ e he w (j.2.1 w hw)).trans (widen (by linarith) (by positivity) w)
  · have b := bq (columns e) he (ContinuousLinearMap.id ℝ ℝ) j.2.2
    rw [ContinuousLinearMap.norm_id, mul_one, h4] at b
    exact b.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Hopf.Ambient.Latitude
