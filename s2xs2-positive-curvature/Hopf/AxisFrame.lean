import Hopf.Equator
import Hopf.Variation

/-!
# The fixed plane over the rotation axis

Both sphere points equal the rotation axis b. The rotation field vanishes,
but its derivative on the second angular generator is the second normal.
The entire metric at this point is independent of r.
-/

noncomputable section

namespace Hopf.Ambient.Axis

abbrev point : E := (eB, eB)
abbrev U : E := Eu point
abbrev V : E := Ev point
abbrev N : E := Nt point
abbrev S : E := Ns point

attribute [local irreducible] chartMetric gForm

theorem hu : tangentAt point U := axisFrame.hu
theorem hv : tangentAt point V := axisFrame.hv
theorem hn : tangentAt point N := (koszul_fields_tangent point axis_unit).2.2.2.1
theorem hs : tangentAt point S := (koszul_fields_tangent point axis_unit).2.2.1

theorem N_coords : N = (0, eC) := by
  ext <;> simp [N, Nt, sub3, scale3, zt, zero3, dot, eB, eC]

theorem S_coords : S = (eC, 0) := by
  ext <;> simp [S, Ns, sub3, scale3, zs, zero3, dot, eB, eC]

theorem rotation_zero : L point = 0 := axis_rotation

theorem rotation_V : L V = N := by
  rw [N_coords]
  ext <;> simp [V, Ev, L, orbit, cross, zero3, eB, eC]

theorem initial_zero (t : ℝ) (p u : E) : initial t p u 0 = 0 ∧ initial t p 0 u = 0 := by
  rw [initial_symm t p 0 u, ← g_initial, ← gForm_apply, map_zero]
  exact ⟨rfl, rfl⟩

theorem metric_fixed (t r : ℝ) (u v : E) : g t r point u v = initial t point u v := by
  have hp := pTerm_eq_zero_of_heights t point (lowerL t point) axis_perp axis_perp u v
  have hy : dot eA point.2 = 0 := by norm_num [point, dot, eA, eB]
  simp only [g, deformed, hp, qTerm, rotation_zero, (initial_zero _ _ _).1, hy]
  ring

theorem origin_fixed (t r : ℝ) : chartMetric t r point 0 = chartMetric t 0 point 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [chartMetric_zero, chartMetric_zero, metric_fixed, metric_fixed]

theorem area (t r : ℝ) : areaSq (chartMetric t r point 0) U V = 9/8 := by
  obtain ⟨uu, uv, vv⟩ := initial_equator_entries t point axis_unit axis_perp axis_perp
  rw [areaSq, chartMetric_at_center t r hu hu, chartMetric_at_center t r hv hv,
    chartMetric_at_center t r hu hv, metric_fixed, metric_fixed, metric_fixed]
  change initial t point (Eu point) (Eu point) * initial t point (Ev point) (Ev point) -
    initial t point (Eu point) (Ev point) ^ 2 = 9/8
  rw [uu, uv, vv]
  norm_num

theorem lower_column (t : ℝ) (w : E) :
    lowerL t point V w = initial t point N w := by
  have h₁ : (fun y ↦ initial t y 0 w) = fun _ ↦ 0 :=
    funext fun y ↦ (initial_zero _ _ _).2
  have h₂ : (fun y ↦ initial t y V 0) = fun _ ↦ 0 :=
    funext fun y ↦ (initial_zero _ _ _).1
  rw [lowerL, rotation_V, rotation_zero]
  simp only [dInitial, h₁, h₂, fderiv_const_apply, zero_apply, map_zero]
  ring

private theorem normal_reversal : mirror N = -N := by
  rw [N_coords]
  change ((0, 0, -(0 : ℝ)), (0, 0, -(1 : ℝ))) = -((0 : V3 ℝ), eC)
  simp [eC]

private theorem normal_part (w : E) :
    w - mirror w = (2 : ℝ) • (zs (proj point w) • S + zt (proj point w) • N) := by
  rw [S_coords, N_coords, proj_apply]
  have hrad : radial point w = (dot eB w.1 • eB, dot eB w.2 • eB) := rfl
  have hmir : mirror w = ((w.1.1, w.1.2.1, -w.1.2.2), (w.2.1, w.2.2.1, -w.2.2.2)) := rfl
  ext <;> simp [hrad, hmir, zs, zt, dot, eB, eC] <;> ring

/-- The height contraction of P_v is the covector of the second normal. -/
theorem normal_column (t : ℝ) (w : E) :
    height (proj point w) (lowerL t point V S) (lowerL t point V N) =
      chartMetric t 0 point 0 N w := by
  let A := chartMetric t 0 point 0
  have fixed := (mirror_fixed_iff point).mpr ⟨axis_perp, axis_perp⟩
  have hm : A N (mirror w) = -A N w := by
    have h := chartMetric_mirror t 0 point axis_unit 0 N w
    rw [neg_zero, fixed, map_zero, normal_reversal, map_neg, neg_apply] at h
    exact neg_eq_iff_eq_neg.mp h
  have eq := congrArg (A N) (normal_part w)
  simp only [map_sub, map_smul, map_add, smul_eq_mul, hm] at eq
  have hS : initial t point N S = A N S := by
    rw [← g_initial, ← chartMetric_at_center t 0 hn hs]
  have hN : initial t point N N = A N N := by
    rw [← g_initial, ← chartMetric_at_center t 0 hn hn]
  rw [height, lower_column, lower_column, hS, hN]
  change _ = A N w
  linarith only [eq]

end Hopf.Ambient.Axis
