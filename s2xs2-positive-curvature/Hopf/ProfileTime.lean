import Hopf.FrameDifferentials
import Hopf.TubeLemma

/-!
# Time coefficients of twice sectional curvature
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation

private def normalizedResponse (q : Columns) (t : ℝ) : ℝ :=
  response t q.1 q.2.1 q.2.2 / 9

def secondValue (q : Columns) : ℝ := response 0 q.1 q.2.1 q.2.2 / 9

def thirdValue (q : Columns) : ℝ := deriv (normalizedResponse q) 0

def fourthValue (q : Columns) : ℝ := deriv (deriv (normalizedResponse q)) 0 / 2

attribute [local irreducible] sec response fixedFactor

private theorem admissible_near : ∀ᶠ t : ℝ in 𝓝 0, Admissible t 0 := by
  obtain ⟨d, hd, box⟩ := admissible_box
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with t ht
  exact box t 0 (by simpa [Metric.mem_ball] using ht) (by rwa [abs_zero])

theorem time_expansion (x : Frame ℝ) :
    Tube.TimeExpansion (fun t ↦ 2 * sec t 0 x) (secondValue (columns x))
      (thirdValue (columns x)) (fourthValue (columns x)) := by
  let g := normalizedResponse (columns x)
  have hg : ContDiffAt ℝ ∞ g 0 :=
    (smooth_response contDiffAt_id contDiffAt_const contDiffAt_const contDiffAt_const
      x.hp x.independent admissible_zero).div_const 9
  obtain ⟨M, d, _, hd, bound⟩ := uniform_taylor ({0} : Set ℝ) isCompact_singleton
    (fun _ t _ ↦ g t) (fun y _ ↦ hg.comp (f := fun z : (ℝ × ℝ) × ℝ ↦ z.1.2)
      ((0,0),y) contDiffAt_fst.snd)
  refine ⟨M, ?_⟩
  filter_upwards [admissible_near, Metric.ball_mem_nhds (0 : ℝ) hd] with t ha ht
  have est := (bound 0 (by simp) 0 t (by rwa [abs_zero]) (by simpa [Metric.mem_ball] using ht)).2
  have eq : 2 * sec t 0 x - (2 * sec 0 0 x + t ^ 2 * secondValue (columns x) +
      t ^ 3 * thirdValue (columns x) + t ^ 4 * fourthValue (columns x)) =
      t ^ 2 * (g t - (g 0 + t * deriv g 0 + t ^ 2 * (deriv (deriv g) 0 / 2))) := by
    change 2 * sec t 0 x - (2 * sec 0 0 x + t ^ 2 * g 0 +
      t ^ 3 * deriv g 0 + t ^ 4 * (deriv (deriv g) 0 / 2)) = _
    have step : 2 * sec t 0 x = 2 * sec 0 0 x + t ^ 2 * g t := by
      dsimp only [g, normalizedResponse, columns]
      linarith only [section_time ha x]
    rw [step]
    ring
  change |2 * sec t 0 x - _| ≤ _
  rw [eq, abs_mul, abs_pow]
  calc
    _ ≤ |t| ^ 2 * (M * |t| ^ 3) := mul_le_mul_of_nonneg_left est (sq_nonneg _)
    _ = _ := by ring

theorem fixed_values {x : Frame ℝ} {m : Vec} (hm : dot m m = 1) (hp : aligned m x.p)
    (hu : aligned m x.u) (hv : aligned m x.v) :
    secondValue (columns x) = 0 ∧ thirdValue (columns x) = 0 ∧
      fourthValue (columns x) = fixedCoefficient (x.p,m) / 9 := by
  let g := normalizedResponse (columns x)
  let z : Anchor := (x.p,m)
  let f := fun t ↦ fixedFactor t z / 9
  have haz : z ∈ anchors := ⟨x.hp,hm,hp⟩
  have hf : ContDiffAt ℝ ∞ f 0 :=
    ((smooth_fixedFactor admissible_zero haz).comp 0
      (f := fun t : ℝ ↦ (t,z)) (contDiffAt_id.prodMk contDiffAt_const)).div_const 9
  have hz : g 0 = 0 := by
    have d := (second_time x).2
    have k := (torus_time_derivatives hm hp hu hv).2.2.1
    dsimp only [g, normalizedResponse, columns]
    linarith
  have bg := (background_zero_iff_torus x).mpr ⟨m,hm,hp,hu,hv⟩
  have he : g =ᶠ[𝓝 0] fun t ↦ t^2 * f t := by
    filter_upwards [admissible_near] with t ha
    by_cases h : t = 0
    · simp [h, hz]
    have e := section_time ha x
    rw [torus_factor t hm hp hu hv, bg, mul_zero, zero_add] at e
    have k : t^2 * response t x.p x.u x.v = t^2 * (t^2 * fixedFactor t z) := by
      rw [← e]
      ring
    change response t x.p x.u x.v / 9 = t^2 * (fixedFactor t z / 9)
    rw [mul_left_cancel₀ (pow_ne_zero 2 h) k]
    ring
  have d (n : ℕ) := iteratedDeriv_fun_mul (n := n)
    (show ContDiffAt ℝ (n : ℕ∞ω) (fun t : ℝ ↦ t^2) 0 by fun_prop)
    (hf.of_le (by simp))
  have e₁ := he.iteratedDeriv_eq 1
  have e₂ := he.iteratedDeriv_eq 2
  rw [d 1] at e₁
  rw [d 2] at e₂
  norm_num [Finset.sum_range_succ, iteratedDeriv_pow, Nat.descFactorial, Nat.choose] at e₁ e₂
  refine ⟨hz, e₁, ?_⟩
  change deriv (deriv g) 0 / 2 = fixedCoefficient z / 9
  have h₂ : deriv (deriv g) 0 = 2 * f 0 := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using e₂
  rw [h₂]
  dsimp only [f]
  rw [fixedFactor_zero haz]
  ring

end Hopf.Ambient.Reduction
