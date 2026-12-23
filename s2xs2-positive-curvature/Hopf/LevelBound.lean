import Hopf.RegularLevel
import Hopf.TransverseEnergy
import Hopf.LevelDistance
import Hopf.EquatorDistance

/-!
# Distance from a normalized frame to a flat frame

Near a fixed flat frame, the squared displacement needed to reach another flat frame is
bounded by a constant times the background curvature of the given normalized frame.
-/

namespace Hopf.Ambient.Deformation

open Cheeger Set Filter
open scoped Topology ContDiff

attribute [local irreducible] sec areaTriple flags

/-- The Euclidean sum of the three squared areas dominates the product norm squared. -/
theorem area_norm_sq_le (a : Total) : ‖a‖ ^ 2 ≤ areaNormSq a := by
  rw [prod_norm_sq, prod_norm_sq, max_le_iff, max_le_iff, areaNormSq, dot6]
  have h₁ := norm_sq_le_dot a.1.1
  have h₂ := norm_sq_le_dot a.1.2
  have h₃ := norm_sq_le_dot a.2
  have n₁ := dot_self_nonneg a.1.1
  have n₂ := dot_self_nonneg a.1.2
  have n₃ := dot_self_nonneg a.2
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

private theorem nearby_flat_frame {z : Frame ℝ} {m : Vec} (hm : dot m m = 1)
    (hp : aligned m z.p) (hu : aligned m z.u) (hv : aligned m z.v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (columns z), ∃ y : Frame ℝ, OnTorus y ∧
      ‖p - columns y‖ ≤ C * ‖levelEquations z.p m p‖ := by
  let F := levelEquations z.p m
  have hz := (background_zero_iff_torus z).mpr ⟨m, hm, hp, hu, hv⟩
  have zero : F (columns z) = 0 := by
    change levelEquations z.p m (columns z) = 0
    rw [level_frame, (areaTriple_zero_iff z).mpr hz, map_zero]
    rfl
  have smooth : ContDiffAt ℝ ∞ F (columns z) :=
    level_smooth _ _ (denominator_pos _ z.hp).ne'
  obtain ⟨C, hC, nearZero⟩ := level_distance smooth zero (level_surjective hm hp hu hv)
  have ind := independent_near_columns (z := z) (t := columns z) contDiffAt_id rfl
  obtain ⟨r, hr, good⟩ := Metric.eventually_nhds_iff.mp (ind.and (visible_near hm hp hu hv))
  have cont : ContinuousAt (fun p ↦ dist p (columns z) + C * ‖F p‖) (columns z) :=
    (continuousAt_id.dist continuousAt_const).add (continuousAt_const.mul smooth.continuousAt.norm)
  have center : dist (columns z) (columns z) + C * ‖F (columns z)‖ < r := by
    simpa [zero] using hr
  refine ⟨C, hC, ?_⟩
  filter_upwards [nearZero, cont.eventually_lt continuousAt_const center] with p hex hclose
  obtain ⟨q, hq, hpq⟩ := hex
  have dqp : dist q p ≤ C * ‖F p‖ := by rwa [dist_comm, dist_eq_norm]
  have dq : dist q (columns z) < r :=
    (dist_triangle q p (columns z)).trans_lt (by linarith only [hclose, dqp])
  obtain ⟨hi, hvis⟩ := good dq
  obtain ⟨y, hy, flat⟩ := (level_zero_iff z.hp hm hp hi hvis).mp hq
  exact ⟨y, (background_zero_iff_torus y).mp flat, hy ▸ hpq⟩

/-- Near a fixed flat frame, each normalized frame admits a flat correction whose squared
displacement is controlled by its background sectional curvature. -/
theorem flat_distance {z : Frame ℝ} (hz : OnTorus z) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (columns z), p ∈ normalFrames →
      ∀ x : Frame ℝ, columns x = p →
        ∃ y : Frame ℝ, OnTorus y ∧ ‖p - columns y‖^2 ≤ K * (18 * sec 0 0 x) := by
  obtain ⟨m, hm, hp, hu, hv⟩ := hz
  obtain ⟨C, hC, nearFlat⟩ := nearby_flat_frame hm hp hu hv
  let L := (screen z.p m).toContinuousLinearMap
  refine ⟨(C * ‖L‖)^2 + 1, by positivity, ?_⟩
  filter_upwards [nearFlat] with p hflat
  intro hn x hx
  subst p
  obtain ⟨y, hy, hxy⟩ := hflat
  refine ⟨y, hy, ?_⟩
  have size : ‖levelEquations z.p m (columns x)‖ ≤ ‖L‖ * ‖areaTriple x‖ := by
    rw [level_frame, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact L.le_opNorm _
  have disp := hxy.trans (mul_le_mul_of_nonneg_left size hC.le)
  have area := (area_norm_sq_le (areaTriple x)).trans (background_lower hn)
  have curvature := background_nonneg x
  calc
    ‖columns x - columns y‖^2 ≤ (C * (‖L‖ * ‖areaTriple x‖))^2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr disp
    _ = (C * ‖L‖)^2 * ‖areaTriple x‖^2 := by ring
    _ ≤ (C * ‖L‖)^2 * (3 * sec 0 0 x) := mul_le_mul_of_nonneg_left area (sq_nonneg _)
    _ ≤ ((C * ‖L‖)^2 + 1) * (18 * sec 0 0 x) :=
      mul_le_mul (by linarith) (by linarith only [curvature]) (by positivity) (by positivity)

end Hopf.Ambient.Deformation
