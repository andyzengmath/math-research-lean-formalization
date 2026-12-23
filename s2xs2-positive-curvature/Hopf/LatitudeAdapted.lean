import Hopf.LatitudeBasis
import Hopf.LatitudeEquator

/-!
# Adapted coordinates for the rotation family
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Normal (Space hor ver)

variable {t r : ℝ} {y : Space}

attribute [local irreducible] gForm chartMetric metric

theorem positive (ht : Admissible t r) (hy : Nonpolar y) (v : Space) (hv : v ≠ 0) :
    0 < metric t r y v v := by
  rw [metric, pull_apply]
  refine ht _ (unit y) (d v chart y) ?_
  intro h
  exact hv (injective hy (h.trans (map_zero (fderiv ℝ chart y)).symm))

theorem invertible (ht : Admissible t r) (hy : Nonpolar y) :
    (metric t r y).IsInvertible := by
  have hi : Function.Injective (metric t r y) := by
    intro a b he
    by_contra hne
    have pos := positive ht hy (a - b) (sub_ne_zero.mpr hne)
    rw [map_sub (metric t r y), he, sub_self] at pos
    exact lt_irrefl _ pos
  have hh : Module.finrank ℝ Space = Module.finrank ℝ Normal.Dual := by
    calc
      _ = Module.finrank ℝ (Space →ₗ[ℝ] ℝ) := Subspace.dual_finrank_eq.symm
      _ = _ := LinearMap.toContinuousLinearMap.finrank_eq
  let e := LinearEquiv.ofInjectiveOfFinrankEq (metric t r y).toLinearMap hi hh
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

theorem parallel (ht : Admissible t 0) (x i j : Param) :
    Normal.lowered (hor i) (hor j) (fderiv ℝ (M t) (hor x)) = 0 := by
  have hg : ContDiffAt ℝ ∞ (baseForm t) (chart (hor x)) :=
    smooth_baseForm contDiffAt_const contDiffAt_id (unit _)
  apply ContinuousLinearMap.ext
  intro n
  have hn : tangentAt (belt x) (d n chart (hor x)) :=
    chart_hor x ▸ tangent (hor x) n
  have hb : ContDiff ℝ ∞ belt := contDiff_iff_contDiffAt.mpr fun _ ↦ smooth_belt contDiffAt_id
  have eq := accel_lower ht hb belt_unit x i j hn
  change gForm t 0 _ (covariant t 0 belt x i j) _ = _ at eq
  rw [acceleration_zero ht, map_zero] at eq
  rw [M, pull_lower hg (base_symm _ _), chart_hor, dd_hor, d_hor, d_hor]
  exact eq.symm

/-- The angular metric, normal splitting and first-kind symbols required in Section 4. -/
theorem adapted (ht : Admissible t 0) (x : Param) : Normal.Adapted (M t) x := by
  have h : (M t (hor x)).IsInvertible := by
    rw [M, baseForm, ← metric]
    exact invertible ht (nonpolar_hor x)
  refine ⟨regular_M t x, h,
    Eventually.of_forall (orthogonal t), Eventually.of_forall (parallel ht),
    Eventually.of_forall fun y i j ↦ ?_, ?_⟩
  · rw [angular_metric, angular_metric]
  · norm_num [angular_metric, eU, eV]

end Hopf.Ambient.Latitude
