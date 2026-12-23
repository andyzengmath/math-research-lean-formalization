import Hopf.CheegerChart
import Hopf.Isometry

/-!
# Reflection across a great-circle torus

Simultaneous reflection in the plane perpendicular to a unit normal preserves the Cheeger
metric at every nonnegative parameter. In centered stereographic coordinates its fixed locus
is a linear slice, and the connection at the center preserves tangency to that slice.
-/

noncomputable section

namespace Hopf.Ambient.Cheeger.Parametric

/-- Reflection in one factor when `m` has unit length. -/
def reflect3 (m : Vec) : Vec →L[ℝ] Vec :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x ↦ x - (2 * dot m x) • m
    map_add' := by intro x y; ext <;> simp [dot] <;> ring
    map_smul' := by intro a x; ext <;> simp [dot, smul_eq_mul] <;> ring }

theorem reflect3_apply (m x : Vec) : reflect3 m x = x - (2 * dot m x) • m := rfl

/-- Simultaneous reflection in both sphere factors. -/
def reflect (m : Vec) : E →L[ℝ] E := (reflect3 m).prodMap (reflect3 m)

private theorem reflect_fst (m : Vec) (p : E) : (reflect m p).1 = reflect3 m p.1 := rfl

private theorem reflect_snd (m : Vec) (p : E) : (reflect m p).2 = reflect3 m p.2 := rfl

private theorem dot_reflect_right (m x y : Vec) :
    dot x (reflect3 m y) = dot x y - (2 * dot m y) * dot x m := by
  dsimp [reflect3_apply, dot]
  ring

private theorem dot_reflect3 {m : Vec} (hm : dot m m = 1) (x y : Vec) :
    dot (reflect3 m x) (reflect3 m y) = dot x y := by
  rw [dot_reflect_right, dot_comm (reflect3 m x) y, dot_comm (reflect3 m x) m,
    dot_reflect_right, dot_reflect_right, dot_comm y x, dot_comm y m, hm]
  ring

theorem dot6_reflect {m : Vec} (hm : dot m m = 1) (u v : E) :
    dot6 (reflect m u) (reflect m v) = dot6 u v :=
  congrArg₂ (· + ·) (dot_reflect3 hm u.1 v.1) (dot_reflect3 hm u.2 v.2)

theorem reflect_involutive {m : Vec} (hm : dot m m = 1) : Function.Involutive (reflect m) := by
  have h (x : Vec) : reflect3 m (reflect3 m x) = x := by
    rw [reflect3_apply m (reflect3 m x), dot_reflect_right, hm, reflect3_apply]
    module
  exact fun p ↦ Prod.ext (h p.1) (h p.2)

theorem reflect_fixed_iff {m : Vec} (hm : dot m m = 1) (u : E) :
    reflect m u = u ↔ aligned m u := by
  have h (x : Vec) : reflect3 m x = x ↔ dot m x = 0 := by
    constructor
    · intro he
      have ha := congrArg (dot m) he
      rw [dot_reflect_right, hm] at ha
      linarith
    · intro hx
      simp [reflect3_apply, hx]
  exact ⟨fun e ↦ ⟨(h _).1 (congrArg Prod.fst e), (h _).1 (congrArg Prod.snd e)⟩,
    fun e ↦ Prod.ext ((h _).2 e.1) ((h _).2 e.2)⟩

theorem reflect_unit_iff {m : Vec} (hm : dot m m = 1) (p : E) :
    unitSphereProduct (reflect m p) ↔ unitSphereProduct p := by
  simp only [unitSphereProduct, reflect_fst, reflect_snd, dot_reflect3 hm]

theorem reflect_tangent_iff {m : Vec} (hm : dot m m = 1) (p u : E) :
    tangentAt (reflect m p) (reflect m u) ↔ tangentAt p u := by
  simp only [tangentAt, reflect_fst, reflect_snd, dot_reflect3 hm]

/-- Expanding both vector triple products writes the orbit term using only scalar products. -/
private theorem cross_moment (t : ℝ) (p u : E) (y : Vec) :
    cross (t • orbitAdj p u) y = t •
      ((dot p.1 y • u.1 - dot u.1 y • p.1) + (dot p.2 y • u.2 - dot u.2 y • p.2)) := by
  ext <;> simp [cross, dot, orbitAdj, add3, smul_eq_mul] <;> ring

theorem downMap_reflect {m : Vec} (hm : dot m m = 1) (t : ℝ) (p u : E) :
    downMap t (reflect m p) (reflect m u) = reflect m (downMap t p u) := by
  have h (y : Vec) : cross (t • orbitAdj (reflect m p) (reflect m u)) (reflect3 m y) =
      reflect3 m (cross (t • orbitAdj p u) y) := by
    simp only [cross_moment, reflect_fst, reflect_snd, dot_reflect3 hm, map_smul, map_add, map_sub]
  rw [downMap_apply, downMap_apply, map_add]
  exact congrArg (reflect m u + ·) (Prod.ext (h p.1) (h p.2))

theorem primal_reflect {t : ℝ} (ht : 0 ≤ t) {m : Vec} (hm : dot m m = 1) (p u : E) :
    primal t (reflect m p) (reflect m u) = reflect m (primal t p u) := by
  apply (downMap_invertible ht (reflect m p)).injective
  rw [down_primal ht, downMap_reflect hm, down_primal ht]

/-- Isometry on the whole ambient metric, hence on the sphere product. -/
theorem metric_reflect {t : ℝ} (ht : 0 ≤ t) {m : Vec} (hm : dot m m = 1) (p u v : E) :
    metric t (reflect m p) (reflect m u) (reflect m v) = metric t p u v := by
  rw [metric_apply, primal_reflect ht hm, dot6_reflect hm, metric_apply]

private theorem radial_reflect {m : Vec} (hm : dot m m = 1) (p u : E) :
    radial (reflect m p) (reflect m u) = reflect m (radial p u) := by
  change (dot (reflect3 m p.1) (reflect3 m u.1) • reflect3 m p.1,
      dot (reflect3 m p.2) (reflect3 m u.2) • reflect3 m p.2) =
    (reflect3 m (dot p.1 u.1 • p.1), reflect3 m (dot p.2 u.2 • p.2))
  simp only [dot_reflect3 hm, map_smul]

theorem proj_reflect {m : Vec} (hm : dot m m = 1) (p u : E) :
    proj (reflect m p) (reflect m u) = reflect m (proj p u) := by
  rw [proj_apply, proj_apply, radial_reflect hm, map_sub]

theorem chart_reflect {m : Vec} (hm : dot m m = 1) (p z : E) :
    chart (reflect m p) (reflect m z) = reflect m (chart p z) := by
  have h (x y : Vec) : chart3 (reflect3 m x) (reflect3 m y) = reflect3 m (chart3 x y) := by
    simp only [chart3, dot_reflect3 hm, map_smul, map_add]
  exact Prod.ext (h p.1 z.1) (h p.2 z.2)

/-- At an aligned center, the chart takes precisely the aligned parameters to aligned points. -/
theorem chart_aligned_iff {m : Vec} {p : E} (hp : aligned m p) (z : E) :
    aligned m (chart p z) ↔ aligned m z := by
  have h (x y : Vec) (hx : dot m x = 0) : dot m (chart3 x y) = 0 ↔ dot m y = 0 := by
    have hd : 0 < 1 + dot y y / 4 := by linarith [dot_self_nonneg y]
    change dot m (scale3 _ (add3 (scale3 _ x) y)) = 0 ↔ _
    rw [dot_scale_right, dot_add_right, dot_scale_right, hx, mul_zero, zero_add]
    simp [hd.ne']
  exact and_congr (h _ _ hp.1) (h _ _ hp.2)

private theorem chart_fderiv_reflect {m : Vec} (hm : dot m m = 1) (p z u : E) :
    fderiv ℝ (chart (reflect m p)) (reflect m z) (reflect m u) =
      reflect m (fderiv ℝ (chart p) z u) := by
  have hd (x y : E) : DifferentiableAt ℝ (chart x) y :=
    (smooth_chart (p := fun _ ↦ x) contDiffAt_const (z := fun w ↦ w) contDiffAt_id
      (x := y)).differentiableAt (by simp)
  have he : chart (reflect m p) ∘ reflect m = reflect m ∘ chart p := funext (chart_reflect hm p)
  have h := congrArg (fun f : E → E ↦ fderiv ℝ f z) he
  rw [fderiv_comp z (hd _ _) (reflect m).differentiableAt,
    fderiv_comp z (reflect m).differentiableAt (hd p z), (reflect m).fderiv,
    (reflect m).fderiv] at h
  exact DFunLike.congr_fun h u

theorem velocity_reflect {m : Vec} (hm : dot m m = 1) (p z u : E) :
    velocity (reflect m p) (reflect m z) (reflect m u) = reflect m (velocity p z u) := by
  simp only [velocity, ContinuousLinearMap.comp_apply, proj_reflect hm, chart_fderiv_reflect hm]

theorem centered_reflect {t : ℝ} (ht : 0 ≤ t) {m : Vec} (hm : dot m m = 1) (p z u v : E) :
    centered t (reflect m p) (reflect m z) (reflect m u) (reflect m v) = centered t p z u v := by
  simp only [centered_apply, position, proj_reflect hm, chart_reflect hm, velocity_reflect hm,
    metric_reflect ht hm, radial_reflect hm, dot6_reflect hm]

/-- In a chart centered on the torus the same metric is invariant in all three slots. -/
theorem centered_reflect_fixed {t : ℝ} (ht : 0 ≤ t) {m : Vec} (hm : dot m m = 1)
    {p : E} (hp : aligned m p) (z u v : E) :
    centered t p (reflect m z) (reflect m u) (reflect m v) = centered t p z u v := by
  simpa only [(reflect_fixed_iff hm p).2 hp] using centered_reflect ht hm p z u v

/-- The Christoffel vector at an aligned unit center lies in the tangent space to the
great-circle torus for any two aligned directions. -/
theorem gamma_tangent_aligned {t : ℝ} (ht : 0 ≤ t) {m : Vec} (hm : dot m m = 1)
    {p u v : E} (hp : unitSphereProduct p) (ha : aligned m p)
    (hu : aligned m u) (hv : aligned m v) :
    tangentAt p (gamma (centered t p) 0 u v) ∧ aligned m (gamma (centered t p) 0 u v) := by
  have hi := (centered_pos ht p).invertible
  have he := gamma_linear_pullback (reflect m) (centered_reflect_fixed ht hm ha)
    (centered_smooth ht p) (centered_smooth ht p) (reflect_involutive hm) hi u v
  rw [(reflect_fixed_iff hm u).2 hu, (reflect_fixed_iff hm v).2 hv] at he
  exact ⟨centered_connection ht hp 0 u v hi, (reflect_fixed_iff hm _).1 he.symm⟩

end Hopf.Ambient.Cheeger.Parametric
