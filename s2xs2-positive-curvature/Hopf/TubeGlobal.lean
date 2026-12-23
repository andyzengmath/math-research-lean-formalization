import Hopf.TubeAtlas

/-!
# Uniform estimates over a compact tube base
-/

open Set

namespace Hopf.Tube

variable {Z B V : Type} [TopologicalSpace Z] [CompactSpace Z]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Z → Type} [∀ z, NormedAddCommGroup (E z)] [∀ z, NormedSpace ℝ (E z)]
  {F : Family E}

/-- Bounds on compact subsets of chart targets give one constant on the compact base
for the same closed interval of parameters. -/
theorem global_bound (A : TubeData B V E F) {G : Z → ℝ → ℝ} {d : ℝ} {n : ℕ}
    (h : ∀ c ∈ A.charts, ∀ K : Set B, IsCompact K → K ⊆ c.base.target →
      ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ t : ℝ, |t| ≤ d → G (c.base.symm x) t ≤ C * |t| ^ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Z, ∀ t : ℝ, |t| ≤ d → G z t ≤ C * |t| ^ n := by
  let P (s : Set Z) := ∃ C : ℝ, 0 < C ∧
    ∀ z ∈ s, ∀ t : ℝ, |t| ≤ d → G z t ≤ C * |t| ^ n
  suffices hu : P univ by
    obtain ⟨C, hC, hbound⟩ := hu
    exact ⟨C, hC, fun z ↦ hbound z (mem_univ z)⟩
  apply isCompact_univ.induction_on (p := P)
  · exact ⟨1, one_pos, by simp⟩
  · intro s u hsu ⟨C, hC, hu⟩
    exact ⟨C, hC, fun z hz ↦ hu z (hsu hz)⟩
  · intro s u ⟨C, hC, hs⟩ ⟨D, _, hu⟩
    refine ⟨max C D, hC.trans_le (le_max_left _ _), ?_⟩
    intro z hz t ht
    rcases hz with hz | hz
    · exact (hs z hz t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (hu z hz t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro z _
    obtain ⟨c, hc, hz⟩ := A.cover z
    have hx := c.base.map_source hz
    obtain ⟨r, hr, hball⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (c.base.open_target.mem_nhds hx)
    obtain ⟨C, hC, hcore⟩ := h c hc _ (isCompact_closedBall _ r) hball
    have hnhds := c.base.symm.image_mem_nhds hx (Metric.closedBall_mem_nhds _ hr)
    rw [c.base.left_inv hz] at hnhds
    refine ⟨_, mem_nhdsWithin_of_mem_nhds hnhds, C, hC, ?_⟩
    rintro _ ⟨x, hxr, rfl⟩
    exact hcore x hxr

end Hopf.Tube
