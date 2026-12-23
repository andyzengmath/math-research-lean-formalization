import Hopf.SlopeNumerator
import Hopf.SlopeGram
import Hopf.SlopeMargin

/-!
# The fixed-base Hessian of the actual background curvature

The numerator contains the two slope blocks of Proposition 3.1. In the
normalization 18 sec, the second derivative in all four slopes is eight
times their sum.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Slope
open Cheeger Deformation

attribute [local irreducible] chartMetric sec

theorem quadratic_scale (C α β γ δ s : ℝ) :
    quadratic C (s*α) (s*β) (s*γ) (s*δ) = s^2 * quadratic C α β γ δ := by
  unfold quadratic Profile.slopeForm
  ring

theorem graph_ray_zero {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    (∀ s : ℝ, sec 0 0 (graph z hz (s*α) (s*β) (s*γ) (s*δ)) = 0) ↔
      quadratic (dot z.1.1 z.1.2) α β γ δ = 0 := by
  simp only [graph_zero_iff hz, quadratic_scale]
  constructor
  · intro h
    simpa using h 1
  · intro h s
    rw [h, mul_zero]

private theorem second_order {g : ℝ → ℝ} (h : ContDiffAt ℝ 2 g 0) :
    let f := fun s ↦ s^2 * g s
    f 0 = 0 ∧ deriv f 0 = 0 ∧ iteratedDeriv 2 f 0 = 2*g 0 := by
  have e (n : ℕ) (hn : n ≤ 2) := iteratedDeriv_fun_mul (n := n)
    (show ContDiffAt ℝ (n : ℕ∞ω) (fun s : ℝ ↦ s^2) 0 by fun_prop)
    (h.of_le (by exact_mod_cast hn))
  dsimp only
  rw [← iteratedDeriv_one, e 1 (by decide), e 2 (by decide)]
  norm_num [Finset.sum_range_succ, iteratedDeriv_pow, Nat.descFactorial, Nat.choose]

theorem graph_second {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    let f := fun s : ℝ ↦ 18 * sec 0 0 (graph z hz (s*α) (s*β) (s*γ) (s*δ))
    f 0 = 0 ∧ deriv f 0 = 0 ∧
      iteratedDeriv 2 f 0 = 8 * quadratic (dot z.1.1 z.1.2) α β γ δ := by
  let C := dot z.1.1 z.1.2
  let Q := quadratic C α β γ δ
  let R := quartic C α β γ δ
  let G := fun s : ℝ ↦ gram C (s*α) (s*β) (s*γ) (s*δ)
  let g := fun s : ℝ ↦ 18 * (Q + s^2*R) / G s
  have hg : G 0 = 9/2 := by simp [G, gram_zero]
  have hG : ContDiffAt ℝ 2 G 0 := by unfold G gram; fun_prop
  have h : ContDiffAt ℝ 2 g 0 :=
    ContDiffAt.div (by fun_prop) hG (by rw [hg]; norm_num)
  have h₀ : 2 * g 0 = 8 * Q := by unfold g; rw [hg]; ring
  have he (s : ℝ) : 18 * sec 0 0 (graph z hz (s*α) (s*β) (s*γ) (s*δ)) = s^2 * g s := by
    rw [graph_formula hz, quadratic_scale]
    change 18 * ((s^2 * Q + quartic C (s*α) (s*β) (s*γ) (s*δ)) / G s) = _
    simp only [g, R, quartic]
    ring
  dsimp only
  obtain ⟨a, b, c⟩ := second_order h
  refine ⟨(he 0).trans a, ?_⟩
  rw [funext he]
  exact ⟨b, c.trans h₀⟩

/-- The fixed-base Hessian loses one direction on either diagonal.
Its kernel is realized by a straight line of flat planes. -/
theorem graph_kernel {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    let C := dot z.1.1 z.1.2
    let f := fun s : ℝ ↦ 18 * sec 0 0 (graph z hz (s*α) (s*β) (s*γ) (s*δ))
    (iteratedDeriv 2 f 0 = 0 ↔
      (if C = 1 then α + β = 0 else α = 0 ∧ β = 0) ∧
      (if C = -1 then γ + δ = 0 else γ = 0 ∧ δ = 0)) ∧
    (iteratedDeriv 2 f 0 = 0 ↔ ∀ s, f s = 0) := by
  obtain ⟨lo, hi⟩ := bounds hz
  dsimp only
  simp only [(graph_second hz α β γ δ).2.2, mul_eq_zero, OfNat.ofNat_ne_zero,
    false_or, graph_ray_zero hz, iff_self, and_true]
  exact quadratic_zero lo hi

end Hopf.Ambient.Slope
