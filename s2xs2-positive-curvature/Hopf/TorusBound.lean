import Hopf.FixedTorus
import Hopf.EquatorDistance
import Hopf.QuadraticTransfer

/-!
# Uniform lower bound on the original family of flat planes

On these planes alone, the first deformation is positive in every
tilted direction. The zero-tilt locus remains flat. We use the slope
polynomial only at slope zero and check both endpoints directly.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger

attribute [local irreducible] chartMetric sec fixedFactor

theorem t0_lower (C S : ℝ) (h : C^2 + S^2 = 1) : 2/7 ≤ Profile.t0 C := by
  have lo : -1 ≤ C := by nlinarith [sq_nonneg S]
  have hi : C ≤ 1 := by nlinarith [sq_nonneg S]
  rcases lo.eq_or_lt with e | l
  · rw [← e]
    norm_num [Profile.t0]
  rcases hi.eq_or_lt with e | u
  · rw [e]
    norm_num [Profile.t0]
  have k := (Profile.slopeMinimum C S 1 h l u).2 0 0
  simp only [Profile.slopeNumerator, Profile.slopeForm, one_pow, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero, zero_add, one_mul] at k
  linarith only [k, Profile.j_lower C S h lo hi]

theorem fixedCoefficient_lower {z : Anchor} (hz : z ∈ anchors) :
    8/7 * tiltSq z ≤ fixedCoefficient z := by
  let C := dot z.1.1 z.1.2
  let S := dot z.2 (cross z.1.1 z.1.2)
  have h : C^2 + S^2 = 1 := phase_unit hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  have a := mul_le_mul_of_nonneg_left (t0_lower C S h) (sq_nonneg (dot eA z.2))
  have b := mul_le_mul_of_nonneg_left (t0_lower (-C) S (by rwa [neg_sq]))
    (sq_nonneg (dot eB z.2))
  simp only [tiltSq, fixedCoefficient]
  linarith only [a, b]

/-- Uniform error relative to the squared tilt, including zero tilt. -/
theorem fixed_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → Admissible t 0 ∧ ∀ z ∈ anchors,
      |fixedFactor t z - fixedCoefficient z| ≤ ε * tiltSq z := by
  obtain ⟨d, hd, h⟩ := admissible_box
  have good (t : ℝ) (ht : |t| < d) : Admissible t 0 := h t 0 ht (by rwa [abs_zero])
  have cont : Continuous tiltSq := continuous_iff_continuousAt.mpr
    (fun z ↦ (tilt_smooth z).continuousAt)
  obtain ⟨δ, hδ, k⟩ := quadratic_transfer anchors compact_anchors tiltSq cont
    (fun _ hz ↦ equator_anchor hz) fixedFactor (fun _ hz ↦ smooth_fixedFactor admissible_zero hz)
    hd (fun t ht _ hz heq ↦ fixedFactor_equator (good t ht) hz heq) he
  refine ⟨min d δ, lt_min hd hδ, fun t ht ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp ht
  refine ⟨good t h₁, fun z hz ↦ ?_⟩
  rw [← fixedFactor_zero hz]
  exact k t h₂ z hz

theorem torus_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → Admissible t 0 ∧
      ∀ (x : Frame ℝ) (m : V3 ℝ), dot m m = 1 → aligned m x.p → aligned m x.u → aligned m x.v →
        |18 * sec t 0 x - t^4 * fixedCoefficient (x.p, m)| ≤ ε * t^4 * tiltSq (x.p, m) := by
  obtain ⟨δ, hδ, k⟩ := fixed_uniform he
  refine ⟨δ, hδ, fun t ht ↦ ⟨(k t ht).1, fun x m hm hp hu hv ↦ ?_⟩⟩
  have hz : (x.p, m) ∈ anchors := ⟨x.hp, hm, hp⟩
  rw [torus_factor t hm hp hu hv, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t^4)]
  exact (mul_le_mul_of_nonneg_left ((k t ht).2 _ hz) (by positivity : 0 ≤ t^4)).trans_eq
    (by ring)

/-- On every plane flat for the background, with arbitrary generators, the
first deformation controls the squared tilt with a common time interval. -/
theorem torus_lower :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → Admissible t 0 ∧
      ∀ (x : Frame ℝ) (m : V3 ℝ), dot m m = 1 → aligned m x.p → aligned m x.u → aligned m x.v →
        t^4 * tiltSq (x.p, m) ≤ 18 * sec t 0 x ∧
          (sec t 0 x = 0 ↔ t = 0 ∨ tiltSq (x.p, m) = 0) := by
  obtain ⟨δ, hδ, k⟩ := torus_uniform (by norm_num : (0 : ℝ) < 1/7)
  refine ⟨δ, hδ, fun t ht ↦ ⟨(k t ht).1, fun x m hm hp hu hv ↦ ?_⟩⟩
  have hz : (x.p, m) ∈ anchors := ⟨x.hp, hm, hp⟩
  have he := (abs_le.mp ((k t ht).2 x m hm hp hu hv)).1
  have h := mul_le_mul_of_nonneg_left (fixedCoefficient_lower hz) (by positivity : 0 ≤ t^4)
  have bound : t^4 * tiltSq (x.p, m) ≤ 18 * sec t 0 x := by linarith only [h, he]
  refine ⟨bound, ?_⟩
  constructor
  · intro e
    have h0 := tilt_nonneg (x.p, m)
    have eq := le_antisymm (bound.trans_eq (by rw [e, mul_zero])) (by positivity)
    simpa using mul_eq_zero.mp eq
  · rintro (rfl | h₀)
    · exact (background_zero_iff_torus x).mpr ⟨m, hm, hp, hu, hv⟩
    have e := torus_factor t hm hp hu hv
    rw [(fixedFactor_equator (k t ht).1 hz h₀).1, mul_zero] at e
    linarith only [e]

end Hopf.Ambient.Deformation
