import Hopf.FactorVanish
import Hopf.AreaRank

/-!
# The original torus planes in arbitrary bases

The angular evaluation gives the same value at every independent pair in
the plane. We read the ordinary time derivatives from its exact factorization.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Deformation
open Cheeger

attribute [local irreducible] chartMetric sec sectionValue fixedFactor fixedCoefficient

private theorem angular_column {z : Anchor} (hz : z ∈ anchors)
    {u : E} (hu : tangentAt z.1 u) (ha : aligned z.2 u) :
    ∃ a b : ℝ, u = a • U z + b • V z := by
  have x := orthogonal_expansion hz.2.1 hz.1.1 hz.2.2.1 ha.1
  have y := orthogonal_expansion hz.2.1 hz.1.2 hz.2.2.2 ha.2
  rw [hu.1, zero_smul, zero_add] at x
  rw [hu.2, zero_smul, zero_add] at y
  refine ⟨dot (cross z.2 z.1.1) u.1, dot (cross z.2 z.1.2) u.2, ?_⟩
  apply Prod.ext <;> simp [U, V, torusU, torusV, show (zero3 : V3 ℝ) = 0 from rfl, x, y]

theorem angular_basis {x : Frame ℝ} {m : V3 ℝ} (hm : dot m m = 1)
    (hp : aligned m x.p) (hu : aligned m x.u) (hv : aligned m x.v) :
    let z : Anchor := (x.p, m)
    ∃ a b c d : ℝ, x.u = a • U z + b • V z ∧ x.v = c • U z + d • V z ∧ a*d - b*c ≠ 0 := by
  let z : Anchor := (x.p, m)
  have hz : z ∈ anchors := ⟨x.hp, hm, hp⟩
  obtain ⟨a, b, e⟩ := angular_column hz x.hu hu
  obtain ⟨c, d, f⟩ := angular_column hz x.hv hv
  refine ⟨a, b, c, d, e, f, fun h ↦ ?_⟩
  have H := areaSq_basis (chartMetric 0 0 x.p 0) (chartMetric_symm 0 0 x.p 0)
    (U z) (V z) a b c d
  rw [← e, ← f, h, zero_pow (by decide : 2 ≠ 0), zero_mul] at H
  exact (frame_area_pos admissible_zero x).ne' H

theorem angular_value (t r : ℝ) {x : Frame ℝ} {m : V3 ℝ} (hm : dot m m = 1)
    (hp : aligned m x.p) (hu : aligned m x.u) (hv : aligned m x.v) :
    sec t r x = sec t r (angularFrame (x.p, m) ⟨x.hp, hm, hp⟩) := by
  obtain ⟨a, b, c, d, e, f, h⟩ := angular_basis hm hp hu hv
  rw [sec, e, f, sectionValue_basis t r x.hp _ _ _ _ _ _ h]
  rw [sec]
  rfl

theorem torus_factor (t : ℝ) {x : Frame ℝ} {m : V3 ℝ} (hm : dot m m = 1)
    (hp : aligned m x.p) (hu : aligned m x.u) (hv : aligned m x.v) :
    18 * sec t 0 x = t^4 * fixedFactor t (x.p, m) := by
  rw [angular_value t 0 hm hp hu hv]
  exact fixed_factor t (z := (x.p, m)) ⟨x.hp, hm, hp⟩

private theorem fourth_order {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    let g := fun t ↦ t^4 * f t
    iteratedDeriv 1 g 0 = 0 ∧ iteratedDeriv 2 g 0 = 0 ∧ iteratedDeriv 3 g 0 = 0 ∧
      iteratedDeriv 4 g 0 = 24 * f 0 := by
  have h (n : ℕ) := iteratedDeriv_fun_mul (n := n)
    (show ContDiffAt ℝ (n : ℕ∞ω) (fun t : ℝ ↦ t^4) 0 by fun_prop)
    (hf.of_le (by simp))
  dsimp only
  rw [h 1, h 2, h 3, h 4]
  norm_num [Finset.sum_range_succ, iteratedDeriv_pow, Nat.descFactorial, Nat.choose]

/-- The constant through cubic terms vanish and the fourth derivative is
24 times the unminimized coefficient. -/
theorem torus_time_derivatives {x : Frame ℝ} {m : V3 ℝ} (hm : dot m m = 1)
    (hp : aligned m x.p) (hu : aligned m x.u) (hv : aligned m x.v) :
    let f := fun t ↦ 18 * sec t 0 x
    f 0 = 0 ∧ iteratedDeriv 1 f 0 = 0 ∧ iteratedDeriv 2 f 0 = 0 ∧ iteratedDeriv 3 f 0 = 0 ∧
      iteratedDeriv 4 f 0 = 24 * fixedCoefficient (x.p, m) := by
  let z : Anchor := (x.p, m)
  have hz : z ∈ anchors := ⟨x.hp, hm, hp⟩
  have h : ContDiffAt ℝ ∞ (fun t ↦ fixedFactor t z) 0 :=
    (smooth_fixedFactor admissible_zero hz).comp 0
      (f := fun t : ℝ ↦ (t, z)) (contDiffAt_id.prodMk contDiffAt_const)
  have h₀ := (background_zero_iff_torus x).mpr ⟨m, hm, hp, hu, hv⟩
  refine ⟨by simp [h₀], ?_⟩
  have eq : (fun t ↦ 18 * sec t 0 x) = fun t ↦ t^4 * fixedFactor t z :=
    funext (fun t ↦ torus_factor t hm hp hu hv)
  rw [eq]
  have h4 := fourth_order h
  rw [show fixedCoefficient (x.p, m) = fixedFactor 0 z from (fixedFactor_zero hz).symm]
  exact h4

end Hopf.Ambient.Deformation
