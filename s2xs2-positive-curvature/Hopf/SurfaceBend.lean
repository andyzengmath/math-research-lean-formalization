import Hopf.SurfaceTime
import Hopf.SurfaceTilt

/-!
# Products of angular acceleration variations

A quadratic shear law for the lowered acceleration gives a quadratic factor for the
acceleration itself. Pairing two such factors gives the fourth-order terms.
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

attribute [local irreducible] chartMetric gForm speed

/-- The shear variation is tangent and its metric pairing is quadratic in time. -/
def ShearLaw (P : Family) (x : Param) : Prop :=
  ∀ i j : Param, (i = eU ∨ i = eV) → (j = eU ∨ j = eV) →
    ∃ C : E → ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), tangentAt (belt x) (speed t P x eV i j) ∧
      ∀ n : E, tangentAt (belt x) n →
        gForm t 0 (belt x) (speed t P x eV i j) n = t^2 * C n

/-- The acceleration contribution to the mixed second variation of the numerator. -/
def bendTerm (P : Family) (x a : Param) (t : ℝ) : ℝ :=
  speedPair (gForm t 0 (belt x)) (speed t P x a) (speed t P x eV)

private abbrev Axis := {i : Param // i = eU ∨ i = eV}

private def speedFactors (P : Family) (x a : Param) (m : ℕ) : Prop :=
  ∀ i j : Axis, ∃ F : ℝ → E, ContDiffAt ℝ ∞ F 0 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), speed t P x a i j = t^m • F t

private theorem shearFactors {P : Family} {x : Param} (hl : ShearLaw P x) :
    speedFactors P x eV 2 := by
  intro i j
  obtain ⟨C, hC⟩ := hl i j i.property j.property
  let H (t : ℝ) := chartMetric t 0 (belt x) 0
  let v (t : ℝ) := speed t P x eV i j
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ n : E, H t (v t) n = t^2 * C (proj (belt x) n) := by
    filter_upwards [hC] with t ht
    intro n
    calc
      H t (v t) n = gForm t 0 (belt x) (v t) (proj (belt x) n) := by
        change chartMetric t 0 (belt x) 0 (speed t P x eV i j) n = _
        rw [chartMetric_zero, proj_eq ht.1, radial_zero ht.1, gForm_apply]
        simp [dot6, dot, v]
      _ = _ := ht.2 _ (proj_tangent (belt_unit x) n)
  have pos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a, ha, hA⟩ := (pos.and (he.filter_mono nhdsWithin_le_nhds)).exists
  let L : Covector := (a^2)⁻¹ • H a (v a)
  have hH : ContDiffAt ℝ ∞ H 0 :=
    smooth_chartMetric contDiffAt_id contDiffAt_const contDiffAt_const contDiffAt_const
      (belt_unit x)
  have hi₀ : (H 0).IsInvertible := (chartMetric_positive admissible_zero (belt_unit x)).invertible
  refine ⟨fun t ↦ (H t).inverse L,
    (hi₀.contDiffAt_map_inverse.comp 0 hH).clm_apply contDiffAt_const, ?_⟩
  obtain ⟨δ, hd, hadm⟩ := admissible_box
  filter_upwards [he, Metric.ball_mem_nhds (0 : ℝ) hd] with t ht hδ
  have hat := hadm t 0 (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hδ)
    (by rwa [abs_zero])
  have hi : (H t).IsInvertible := (chartMetric_positive hat (belt_unit x)).invertible
  apply hi.injective
  rw [map_smul, apply_inverse hi]
  apply ContinuousLinearMap.ext
  intro n
  change H t (v t) n = (t^2 • L) n
  simp only [L, smul_apply, smul_eq_mul, ht, hA]
  field_simp

private theorem bend_factors {P : Family} {x a : Param} {m n : ℕ}
    (hu : speedFactors P x a m) (hv : speedFactors P x eV n) :
    ∃ F : ℝ → ℝ, ContDiffAt ℝ ∞ F 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), bendTerm P x a t = t^(m+n) * F t := by
  choose U hUs hU using hu
  choose V hVs hV using hv
  let u : Axis := ⟨eU, .inl rfl⟩
  let v : Axis := ⟨eV, .inr rfl⟩
  let G (t : ℝ) := gForm t 0 (belt x)
  have hg : ContDiffAt ℝ ∞ G 0 :=
    smooth_gForm contDiffAt_id contDiffAt_const contDiffAt_const (belt_unit x)
  refine ⟨fun t ↦ G t (U u v t) (V u v t) + G t (V u v t) (U u v t) -
    (G t (U u u t) (V v v t) + G t (V u u t) (U v v t)), ?_, ?_⟩
  · exact (((hg.clm_apply (hUs u v)).clm_apply (hVs u v)).add
      ((hg.clm_apply (hVs u v)).clm_apply (hUs u v))).sub
        (((hg.clm_apply (hUs u u)).clm_apply (hVs v v)).add
          ((hg.clm_apply (hVs u u)).clm_apply (hUs v v)))
  filter_upwards [hU u u, hU u v, hU v v, hV u u, hV u v, hV v v] with t huu huv hvv kuu kuv kvv
  unfold bendTerm speedPair
  rw [huu, huv, hvv, kuu, kuv, kvv]
  simp only [map_smul, smul_apply, smul_eq_mul, pow_add, G]
  ring

/-- For a smooth family the mixed acceleration product has a smooth quadratic factor. -/
theorem bend_mixed {P : Family} {x : Param} (hp : ContDiff ℝ ∞ (Function.uncurry P))
    (hz : P 0 = belt) (hl : ShearLaw P x) :
    ∃ F : ℝ → ℝ, ContDiffAt ℝ ∞ F 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), bendTerm P x eU t = t^2 * F t := by
  have h : speedFactors P x eU 0 := by
    intro i j
    exact ⟨_, speed_smooth hp hz x eU i j, Eventually.of_forall fun t ↦ by simp⟩
  exact bend_factors h (shearFactors hl)

/-- Pairing two shear variations gives a smooth fourth-order factor. -/
theorem bend_quadratic {P : Family} {x : Param} (hl : ShearLaw P x) :
    ∃ F : ℝ → ℝ, ContDiffAt ℝ ∞ F 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), bendTerm P x eV t = t^4 * F t :=
  bend_factors (shearFactors hl) (shearFactors hl)

/-- Along a rotation the first external variation also contributes a quadratic factor. -/
theorem bend_tilt (k : AngleRotation) (x : Param)
    (hl : ShearLaw (moving x (rotationField k)) x) :
    ∃ F : ℝ → ℝ, ContDiffAt ℝ ∞ F 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      bendTerm (moving x (rotationField k)) x eU t = t^4 * F t := by
  have hw := contDiff_iff_contDiffAt.mpr (smooth_rotationField k)
  have h : speedFactors (moving x (rotationField k)) x eU 2 := by
    intro i j
    obtain ⟨F, hF, he⟩ := speed_time (moving_smooth x hw) (moving_unit x _) (moving_zero x _)
      x i j
    refine ⟨F, hF, ?_⟩
    simpa only [speed_rotation_zero k x i j i.property j.property, zero_add] using he
  exact bend_factors h (shearFactors hl)

end Hopf.Ambient.Surface
