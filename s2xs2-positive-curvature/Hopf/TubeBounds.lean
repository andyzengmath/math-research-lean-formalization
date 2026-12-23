import Hopf.TubeBasic

/-!
# Uniform base derivative estimates for local powers of the normal parameter
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Tube

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Joint smoothness implies joint smoothness of every base derivative of a slice. -/
theorem contDiffAt_iteratedFDeriv_slice {R : B × ℝ → V} {q : B × ℝ}
    (hR : ContDiffAt ℝ ∞ R q) (j : ℕ) :
    ContDiffAt ℝ ∞ (fun p : B × ℝ ↦ iteratedFDeriv ℝ j (fun y ↦ R (y, p.2)) p.1) q := by
  induction j with
  | zero =>
    exact hR.continuousLinearMap_comp
      (continuousMultilinearCurryFin0 ℝ B V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  | succ j ih =>
    let F (p : B × ℝ) (y : B) := iteratedFDeriv ℝ j (fun z ↦ R (z, p.2)) y
    have hm : ContDiffAt ℝ ∞ (fun w : (B × ℝ) × B ↦ (w.2, w.1.2)) (q, q.1) := by fun_prop
    have hu : ContDiffAt ℝ ∞ F.uncurry (q, q.1) := by
      change ContDiffAt ℝ ∞ ((fun p : B × ℝ ↦ F p p.1) ∘
        fun w : (B × ℝ) × B ↦ (w.2, w.1.2)) (q, q.1)
      exact ih.comp (q, q.1) hm
    have hD := hu.fderiv (g := Prod.fst) contDiffAt_fst (m := ∞) (by simp)
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ B) V
    exact hD.continuousLinearMap_comp L.symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem eventually_slice_bound {e R : B × ℝ → V} {x : B} (n k : ℕ)
    (hR : SmoothNear R (x, 0)) (he : e =ᶠ[𝓝 (x, 0)] fun q ↦ q.2 ^ n • R q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : B × ℝ in 𝓝 (x, 0), ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (fun y ↦ e (y, p.2)) p.1‖ ≤ C * |p.2| ^ n := by
  let M (p : B × ℝ) := ∑ i ∈ Finset.range (k + 1),
    ‖iteratedFDeriv ℝ i (fun y ↦ R (y, p.2)) p.1‖
  have hc : ContinuousAt M (x, 0) :=
    tendsto_finsetSum _ fun i _ ↦
      (contDiffAt_iteratedFDeriv_slice hR.self_of_nhds i).continuousAt.norm
  have hpos : 0 ≤ M (x, 0) := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨M (x, 0) + 1, by linarith, ?_⟩
  filter_upwards [hc.tendsto.eventually_le_const (lt_add_one (M (x, 0))),
    he.eventuallyEq_nhds, hR] with p hM hep hRp
  intro j hj
  have hslice : (fun y ↦ e (y, p.2)) =ᶠ[𝓝 p.1] fun y ↦ p.2 ^ n • R (y, p.2) :=
    hep.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have hsm : ContDiffAt ℝ j (fun y ↦ R (y, p.2)) p.1 :=
    (hRp.of_le (by simp)).comp (f := fun y : B ↦ (y, p.2)) _ (by fun_prop)
  rw [(hslice.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds, iteratedFDeriv_const_smul_apply' hsm,
    norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (abs_nonneg _) _)
  exact (Finset.single_le_sum (f := fun i ↦ ‖iteratedFDeriv ℝ i (fun y ↦ R (y, p.2)) p.1‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans hM

/-- A local smooth factor multiplying `t ^ n` gives one bound for all base derivatives
through order `k` on a compact set. The factor may be chosen separately at each center. -/
theorem exists_uniform_iteratedFDeriv_bound {K : Set B} (hK : IsCompact K)
    {e : B × ℝ → V} (n k : ℕ) (h : ∀ x ∈ K, ∃ R : B × ℝ → V,
      SmoothNear R (x, 0) ∧ e =ᶠ[𝓝 (x, 0)] fun q ↦ q.2 ^ n • R q) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ x ∈ K, ∀ t : ℝ, |t| < δ → ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (fun y ↦ e (y, t)) x‖ ≤ C * |t| ^ n := by
  apply hK.induction_on (p := fun s ↦ ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ x ∈ s, ∀ t : ℝ, |t| < δ → ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (fun y ↦ e (y, t)) x‖ ≤ C * |t| ^ n)
  · exact ⟨1, 1, one_pos, one_pos, by simp⟩
  · intro s u hsu ⟨δ, C, hδ, hC, hu⟩
    exact ⟨δ, C, hδ, hC, fun x hx ↦ hu x (hsu hx)⟩
  · intro s u ⟨δ, C, hδ, hC, hs⟩ ⟨ε, D, hε, _, hu⟩
    refine ⟨min δ ε, max C D, lt_min hδ hε, hC.trans_le (le_max_left _ _), ?_⟩
    intro x hx t ht j hj
    rcases hx with hx | hx
    · exact (hs x hx t (lt_min_iff.mp ht).1 j hj).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (hu x hx t (lt_min_iff.mp ht).2 j hj).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro x hx
    obtain ⟨R, hR, he⟩ := h x hx
    obtain ⟨C, hC, hloc⟩ := eventually_slice_bound n k hR he
    obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hloc
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hW
    refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, δ, C, hδ, hC, ?_⟩
    intro y hy t ht
    exact hUW (a := (y, t)) ⟨hy, hball (by simpa [Real.dist_eq] using ht)⟩

/-- Pointwise version of the compact base derivative estimate. -/
theorem exists_uniform_norm_bound {K : Set B} (hK : IsCompact K)
    {e : B × ℝ → V} (n : ℕ) (h : ∀ x ∈ K, ∃ R : B × ℝ → V,
      SmoothNear R (x, 0) ∧ e =ᶠ[𝓝 (x, 0)] fun q ↦ q.2 ^ n • R q) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ x ∈ K, ∀ t : ℝ, |t| < δ →
      ‖e (x, t)‖ ≤ C * |t| ^ n := by
  obtain ⟨δ, C, hδ, hC, hb⟩ := exists_uniform_iteratedFDeriv_bound hK n 0 h
  exact ⟨δ, C, hδ, hC, fun x hx t ht ↦ by simpa using hb x hx t ht 0 le_rfl⟩

end Hopf.Tube
