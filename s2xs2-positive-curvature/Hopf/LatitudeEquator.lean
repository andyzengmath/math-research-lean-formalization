import Hopf.LatitudeMetric
import Hopf.SurfaceRegularity
import Hopf.Reflection

/-!
# The equatorial metric and vanishing acceleration
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Normal (hor ver)

attribute [local irreducible] baseForm gForm initial

theorem angular_velocity (x i : Param) :
    d i belt x = i.1 • Eu (belt x) + i.2 • Ev (belt x) := by
  have h : i = i.1 • eU + i.2 • eV := by ext <;> simp [eU, eV]
  rw [← d_eU_belt, ← d_eV_belt, d, d, d, ← map_smul, ← map_smul, ← map_add]
  exact congrArg _ h

theorem angular_metric (t : ℝ) (x i j : Param) :
    Normal.restriction (M t) i j x =
      9 / 8 * (i.1 * j.1 + i.2 * j.2) - 3 / 8 * (i.1 * j.2 + i.2 * j.1) := by
  obtain ⟨a,b,c⟩ := initial_equator_entries t (belt x) (belt_unit x) (zs_belt x) (zt_belt x)
  rw [Normal.restriction, M, pull_apply, chart_hor, d_hor, d_hor,
    angular_velocity, angular_velocity]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, base_apply, a, b, c,
    initial_symm t (belt x) (Ev _) (Eu _)]
  ring

theorem vertical_metric (t : ℝ) (x a b : Param) :
    (Normal.coeff (M t) x).B a b = initial t (belt x) (vert a) (vert b) := by
  rw [Normal.B_apply, M, pull_apply, chart_hor, d_ver, d_ver, base_apply]

theorem orthogonal (t : ℝ) (x i z : Param) : M t (hor x) (hor i) (ver z) = 0 := by
  have hv : mirror (vert z) = -vert z := by
    change ((_, _, -((vert z).1.2.2)), (_, _, -((vert z).2.2.2))) = -vert z
    ext <;> simp [vert, eC]
  have hc := (mirror_fixed_iff _).mpr (And.intro (zs_belt x) (zt_belt x))
  have hw : mirror (d i belt x) = d i belt x := by
    rw [angular_velocity, map_add, map_smul, map_smul, mirror_Eu, mirror_Ev]
  have h := initial_mirror t (belt x) (d i belt x) (vert z)
  rw [hc, hw, hv, ← base_apply, map_neg, ← base_apply] at h
  rw [M, pull_apply, chart_hor, d_hor, d_ver]
  linarith

/-- All angular directions, including sums of the coordinate directions. -/
theorem acceleration_zero {t : ℝ} (ht : Admissible t 0) (x i j : Param) :
    covariant t 0 belt x i j = 0 := by
  let A := gamma (chartMetric t 0 (belt x)) 0
  have h (a b : Param) (ha : a = eU ∨ a = eV) (hb : b = eU ∨ b = eV) :
      A (d a belt x) (d b belt x) = 0 := by
    simpa only [covariant, proj_d_d_belt, zero_add, A] using covariant_belt ht x a b ha hb
  have u : eU = eU ∨ eU = eV := .inl rfl
  have v : eV = eU ∨ eV = eV := .inr rfl
  rw [covariant, proj_d_d_belt, zero_add, angular_velocity, angular_velocity,
    ← d_eU_belt, ← d_eV_belt]
  change A _ _ = 0
  simp only [map_add, map_smul, smul_apply, add_apply, h _ _ u u, h _ _ u v, h _ _ v u,
    h _ _ v v, smul_zero, add_zero]

end Hopf.Ambient.Latitude
