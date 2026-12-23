import Hopf.Connection
import Hopf.SphereChart

/-!
# The metric in the centered stereographic chart

At the center p the fixed tangent space is the kernel of the two radial
pairings. Extend the pullback to the ambient space by a constant Euclidean
summand in those two directions. This allows ordinary Fréchet derivatives
and inversion in the same vector space as p varies.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient

def radial (p : E) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u ↦ (dot p.1 u.1 • p.1, dot p.2 u.2 • p.2)
    map_add' := by
      intro u v
      change (dot p.1 (add3 u.1 v.1) • p.1, dot p.2 (add3 u.2 v.2) • p.2) = _
      simp only [dot_add_right, add_smul]
      rfl
    map_smul' := by
      intro a u
      change (dot p.1 (scale3 a u.1) • p.1, dot p.2 (scale3 a u.2) • p.2) = _
      simp only [dot_scale_right, mul_smul]
      rfl }

def proj (p : E) := ContinuousLinearMap.id ℝ E - radial p

theorem proj_apply (p u : E) : proj p u = u - radial p u := rfl

theorem radial_zero {p u : E} (h : tangentAt p u) : radial p u = 0 := by
  change (dot p.1 u.1 • p.1, dot p.2 u.2 • p.2) = _
  rw [h.1, h.2, zero_smul, zero_smul]
  rfl

theorem proj_eq {p u : E} (h : tangentAt p u) : proj p u = u := by
  rw [proj_apply, radial_zero h, sub_zero]

theorem proj_tangent {p : E} (hp : unitSphereProduct p) (u : E) : tangentAt p (proj p u) := by
  have h (x w : V3 ℝ) (hx : dot x x = 1) : dot x (w - dot x w • x) = 0 := by
    have sub (y : V3 ℝ) : dot x (w - y) = dot x w - dot x y := by
      simp only [dot, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [sub]
    change dot x w - dot x (scale3 (dot x w) x) = 0
    rw [dot_scale_right, hx, mul_one, sub_self]
  exact ⟨h _ _ hp.1, h _ _ hp.2⟩

theorem tangent_of_radial_zero {p u : E} (hp : unitSphereProduct p) (h : radial p u = 0) :
    tangentAt p u := by
  have ht := proj_tangent hp u
  rwa [proj_apply, h, sub_zero] at ht

theorem radial_radial {p : E} (hp : unitSphereProduct p) (u : E) :
    radial p (radial p u) = radial p u := by
  have h := radial_zero (proj_tangent hp u)
  rw [proj_apply, map_sub, sub_eq_zero] at h
  exact h.symm

theorem proj_radial {p : E} (hp : unitSphereProduct p) (u : E) :
    proj p (radial p u) = 0 := by rw [proj_apply, radial_radial hp, sub_self]

/-- Differential of the chart after projection to its parameter space. -/
def velocity (p z : E) : E →L[ℝ] E :=
  (fderiv ℝ (chart p) (proj p z)).comp (proj p)

theorem velocity_tangent {p : E} (hp : unitSphereProduct p) (z u : E) :
    tangentAt (chart p (proj p z)) (velocity p z u) :=
  chart_fderiv_tangent p _ _ hp (proj_tangent hp z) (proj_tangent hp u)

def chartPair (t r : ℝ) (p z u v : E) : ℝ :=
  g t r (chart p (proj p z)) (velocity p z u) (velocity p z v) +
  dot6 (radial p u) (radial p v)

theorem chartPair_symm (t r : ℝ) (p z u v : E) :
    chartPair t r p z u v = chartPair t r p z v u := by
  unfold chartPair
  rw [g_symm, dot6_comm]

def chartMetric (t r : ℝ) (p z : E) : Form :=
  bundle (chartPair t r p z) (chartPair_symm t r p z)
    (by
      intro u v w
      have hd (a b c : E) : dot6 a (b + c) = dot6 a b + dot6 a c := dot6_add_right a b c
      simp only [chartPair, map_add, g_add, hd]
      ring)
    (by
      intro u v a
      have hd (b c : E) : dot6 b (a • c) = a * dot6 b c := dot6_scale_right a b c
      simp only [chartPair, map_smul, g_smul, hd, mul_add])

theorem chartMetric_apply (t r : ℝ) (p z u v : E) :
    chartMetric t r p z u v = chartPair t r p z u v := rfl

theorem chartMetric_symm (t r : ℝ) (p z : E) : Symmetric (chartMetric t r p z) :=
  chartPair_symm t r p z

/-- Exact pullback on the tangent slice, including at collinear pairs. -/
theorem chartMetric_tangent (t r : ℝ) {p z u v : E}
    (hz : tangentAt p z) (hu : tangentAt p u) (hv : tangentAt p v) :
    chartMetric t r p z u v =
      g t r (chart p z) (fderiv ℝ (chart p) z u) (fderiv ℝ (chart p) z v) := by
  simp only [chartMetric_apply, chartPair, velocity, ContinuousLinearMap.comp_apply,
    proj_eq hz, proj_eq hu, proj_eq hv, radial_zero hu, radial_zero hv]
  simp [dot6, dot]

theorem chartMetric_zero (t r : ℝ) (p u v : E) :
    chartMetric t r p 0 u v =
      g t r p (proj p u) (proj p v) + dot6 (radial p u) (radial p v) := by
  simp only [chartMetric_apply, chartPair, velocity, ContinuousLinearMap.comp_apply,
    map_zero, chart_fderiv_zero, chart_zero]

theorem chartMetric_at_center (t r : ℝ) {p u v : E} (hu : tangentAt p u) (hv : tangentAt p v) :
    chartMetric t r p 0 u v = g t r p u v := by
  rw [chartMetric_zero, proj_eq hu, proj_eq hv, radial_zero hu]
  simp [dot6, dot]

private theorem split_positive (A : Form) (ha : Positive A) (u n : E) (hu : u ≠ 0) :
    0 < A (u - n) (u - n) + dot6 n n := by
  by_cases hn : n = 0
  · rw [hn, sub_zero, show dot6 (0 : E) 0 = 0 by simp [dot6, dot], add_zero]
    exact ha u hu
  refine add_pos_of_nonneg_of_pos ?_ (dot6_self_pos n hn)
  by_cases ht : u - n = 0
  · rw [ht, map_zero]
  exact (ha _ ht).le

theorem chartMetric_positive {t r : ℝ} (h : Admissible t r) {p : E}
    (hp : unitSphereProduct p) : Positive (chartMetric t r p 0) := by
  intro u hu
  rw [chartMetric_zero, ← gForm_apply, proj_apply]
  exact split_positive (gForm t r p) (h p hp) u (radial p u) hu

end Hopf.Ambient
