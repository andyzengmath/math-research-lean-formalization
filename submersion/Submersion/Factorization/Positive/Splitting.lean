module

public import Submersion.Factorization.Positive.Rotation
public import Submersion.Factorization.Signed

/-!
# Two rapidly decaying Gram columns from six derivatives

The main lifting argument takes place in the operator norm. It works in any
real inner product space, with no dimension or separability hypothesis.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {I : Set ℝ} {G : ℝ → H →L[ℝ] H}

theorem punctured_gram (g : PositiveCurve I G) : PuncturedGram I G := by
  obtain ⟨w, a, z⟩ := punctured_root g
  obtain ⟨L, v, f, s, b⟩ := a.speed g
  obtain ⟨φ, h⟩ := primitive g.interval g.op g.mem s
  have r : Rapid (fun x ↦ 5606 * L x) :=
    rapid_iff.mpr fun n ↦ (rapid_iff.mp f n).const_mul_left 5606
  have est (n : ℕ) : ∀ᶠ x in 𝓝[≠] (0:ℝ),
      ‖deriv (deriv (fun t ↦ Real.cos (φ t) • w t)) x‖ ≤ ‖x‖^n ∧
      ‖deriv (deriv (fun t ↦ Real.sin (φ t) • w t)) x‖ ≤ ‖x‖^n := by
    filter_upwards [b, windows g.op g.mem, (r n).filter_mono nhdsWithin_le_nhds]
      with x hx mem le
    have k : 5606 * L x ≤ ‖x‖^n := (le_abs_self _).trans le
    obtain ⟨u, v⟩ := h.bound a mem.1 hx.1 hx.2.1 hx.2.2
    exact ⟨u.trans k, v.trans k⟩
  exact ⟨_, _, h.smooth.cos.smul a.smooth, h.smooth.sin.smul a.smooth,
    fun n ↦ (est n).mono fun _ hx ↦ hx.1, fun n ↦ (est n).mono fun _ hx ↦ hx.2,
    a.gram g z φ⟩

/-- Theorem III with regularity and rapid decay measured in operator norm. -/
theorem positive_splitting : PositiveSplitting H :=
  positive_of_acceleration fun _ _ h ↦ punctured_gram h

/-- The signed corollary, with the blocks of the positive completion as input. -/
theorem signed_splitting [CompleteSpace H] {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] {F : ℝ → H →L[ℝ] K} {γ : ℝ → ℝ}
    {A : ℝ → WithLp 2 (K × H) →L[ℝ] WithLp 2 (K × H)}
    (h : Completion I F γ A) : SignedColumns I F :=
  signed_of_positive positive_splitting h

end Submersion.Factorization.Positive
