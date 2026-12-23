import Hopf.TubeDivision

/-!
# Time coefficients from a scalar remainder
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A fourth-order scalar expansion with zero linear term and a fifth-order remainder. -/
def TimeExpansion (g : ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∃ M : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
    |g t - (g 0 + t ^ 2 * a + t ^ 3 * b + t ^ 4 * c)| ≤ M * |t| ^ 5

/-- Cancel one time factor in a remainder estimate and identify the quotient at zero. -/
private theorem divide_estimate {x : B} {f : B × ℝ → ℝ} {g : ℝ → ℝ} {M : ℝ} {n : ℕ}
    (h : SmoothNear f (x, 0)) (hg : ContinuousAt g 0)
    (he : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      |f (x, t) - (f (x, 0) + t * g t)| ≤ M * |t| ^ (n + 2)) :
    timeStep f (x, 0) = g 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), |timeStep f (x, t) - g t| ≤ M * |t| ^ (n + 1) := by
  have line : Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[≠] 0) (𝓝 (x, 0)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have bound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |timeStep f (x, t) - g t| ≤ M * |t| ^ (n + 1) := by
    filter_upwards [he, line.eventually (timeStep_eq h), self_mem_nhdsWithin] with t ht hf hne
    change t ≠ 0 at hne
    change f (x, t) = f (x, 0) + t * timeStep f (x, t) at hf
    have eq : f (x, t) - (f (x, 0) + t * g t) = t * (timeStep f (x, t) - g t) := by
      rw [hf]
      ring
    rw [eq, abs_mul, pow_succ |t| (n + 1)] at ht
    exact le_of_mul_le_mul_left (by simpa only [mul_left_comm, mul_comm, mul_assoc] using ht)
      (abs_pos.mpr hne)
  refine ⟨?_, bound⟩
  have hl := ((smooth_timeStep h).self_of_nhds.continuousAt.tendsto.comp line).sub
    (hg.tendsto.mono_left nhdsWithin_le_nhds)
  have hr : ContinuousAt (fun t : ℝ ↦ M * |t| ^ (n + 1)) 0 := by fun_prop
  have le := le_of_tendsto_of_tendsto hl.abs hr.continuousWithinAt.tendsto bound
  exact sub_eq_zero.mp (by simpa using le)

theorem time_coefficients {x : B} {f : B × ℝ → ℝ} {a b c : ℝ}
    (h : SmoothNear f (x, 0)) (he : TimeExpansion (fun t ↦ f (x, t)) a b c) :
    timeStep f (x, 0) = 0 ∧ timeStep (timeStep f) (x, 0) = a ∧
      timeStep (timeStep (timeStep f)) (x, 0) = b ∧
      timeStep (timeStep (timeStep (timeStep f))) (x, 0) = c := by
  let p₃ := fun t : ℝ ↦ b + t * c
  let p₂ := fun t : ℝ ↦ a + t * p₃ t
  let p₁ := fun t : ℝ ↦ t * p₂ t
  obtain ⟨M, hM⟩ := he
  have start : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      |f (x, t) - (f (x, 0) + t * p₁ t)| ≤ M * |t| ^ 5 := by
    filter_upwards [hM.filter_mono nhdsWithin_le_nhds] with t ht
    have eq : f (x, 0) + t * p₁ t = f (x, 0) + t ^ 2 * a + t ^ 3 * b + t ^ 4 * c := by
      dsimp [p₁, p₂, p₃]
      ring
    rwa [eq]
  have hc₃ : ContinuousAt p₃ 0 := by dsimp [p₃]; fun_prop
  have hc₂ : ContinuousAt p₂ 0 := by dsimp [p₂]; fun_prop
  have hc₁ : ContinuousAt p₁ 0 := by dsimp [p₁]; fun_prop
  obtain ⟨k₁, r₁⟩ := divide_estimate (n := 3) h hc₁ start
  have e₁ : timeStep f (x, 0) = 0 := by simpa [p₁] using k₁
  have h₁ := smooth_timeStep h
  obtain ⟨k₂, r₂⟩ := divide_estimate (n := 2) (M := M) h₁ hc₂
    (by simpa only [e₁, zero_add, p₁] using r₁)
  have e₂ : timeStep (timeStep f) (x, 0) = a := by simpa [p₂] using k₂
  have h₂ := smooth_timeStep h₁
  obtain ⟨k₃, r₃⟩ := divide_estimate (n := 1) (M := M) h₂ hc₃
    (by simpa only [e₂, p₂] using r₂)
  have e₃ : timeStep (timeStep (timeStep f)) (x, 0) = b := by simpa [p₃] using k₃
  obtain ⟨e₄, _⟩ := divide_estimate (n := 0) (M := M) (smooth_timeStep h₂)
    (g := fun _ ↦ c) continuousAt_const (by simpa only [e₃, p₃] using r₃)
  exact ⟨e₁, e₂, e₃, e₄⟩

end Hopf.Tube
