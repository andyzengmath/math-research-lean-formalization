import Hopf.Equator

/-!
# The angular Christoffel symbols of the background

A simultaneous half-turn carries the common normal to the equatorial axis. It preserves the
ambient background and transports the centered stereographic coordinates on both spheres.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient.Deformation

private def halfTurn (n : V3 ℝ) (k : ℝ) : V3 ℝ →L[ℝ] V3 ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x ↦ (k * dot n x) • n - x
    map_add' := by
      intro x y
      change (k * dot n (add3 x y)) • n - (x + y) = _
      rw [dot_add_right, mul_add, add_smul]
      abel
    map_smul' := by
      intro a x
      change (k * dot n (scale3 a x)) • n - a • x = a • ((k * dot n x) • n - x)
      rw [dot_scale_right, smul_sub, smul_smul]
      congr 2
      ring }

private theorem halfTurn_apply (n x : V3 ℝ) (k : ℝ) :
    halfTurn n k x = (k * dot n x) • n - x := rfl

private theorem halfTurn_dot {n : V3 ℝ} {k : ℝ} (h : k * dot n n = 2) (x y : V3 ℝ) :
    dot (halfTurn n k x) (halfTurn n k y) = dot x y := by
  let a := dot n x
  let b := dot n y
  change dot ((k * a) • n - x) ((k * b) • n - y) = dot x y
  have eq : dot ((k * a) • n - x) ((k * b) • n - y) =
      k ^ 2 * a * b * dot n n - k * a * dot n y - k * b * dot n x + dot x y := by
    simp [dot]
    ring
  rw [eq]
  change k ^ 2 * a * b * dot n n - k * a * b - k * b * a + dot x y = dot x y
  linear_combination k * a * b * h

private theorem halfTurn_invol {n : V3 ℝ} {k : ℝ} (h : k * dot n n = 2) :
    Function.Involutive (halfTurn n k) := by
  intro x
  have eq (a : ℝ) : dot n (a • n - x) = a * dot n n - dot n x := by
    simp [dot]
    ring
  simp only [halfTurn_apply, eq]
  have coeff : k * (k * dot n x * dot n n - dot n x) = k * dot n x := by
    linear_combination k * dot n x * h
  rw [coeff]
  abel

private theorem halfTurn_cross {n : V3 ℝ} {k : ℝ} (h : k * dot n n = 2) (x y : V3 ℝ) :
    cross (halfTurn n k x) (halfTurn n k y) = halfTurn n k (cross x y) := by
  let a := dot n x
  let b := dot n y
  have identity :
      cross ((k * a) • n - x) ((k * b) • n - y) - ((k * dot n (cross x y)) • n - cross x y) =
        (2 - k * dot n n) • cross x y := by
    ext <;> simp [cross, dot, a, b] <;> ring
  apply sub_eq_zero.mp
  simp only [halfTurn_apply]
  simpa only [h, sub_self, zero_smul] using identity

/-- Select the axis and coefficient of an involutive rotation carrying `m` to `eC`. -/
private theorem halfTurn_to_pole (m : V3 ℝ) (hm : dot m m = 1) :
    ∃ (n : V3 ℝ) (k : ℝ), k * dot n n = 2 ∧ halfTurn n k m = eC := by
  by_cases hz : 1 + m.2.2 = 0
  · have hc : m.2.2 = -1 := by linarith
    have unit := hm
    simp only [dot, hc] at unit
    have ha : m.1 = 0 := by nlinarith [sq_nonneg m.2.1, sq_nonneg m.1]
    have hb : m.2.1 = 0 := by nlinarith [sq_nonneg m.2.1, sq_nonneg m.1]
    exact ⟨eA, 2, by norm_num [dot, eA], by ext <;> simp [halfTurn_apply, eC, eA, dot, ha, hb, hc]⟩
  · let n := m + eC
    have nn : dot n n = 2 * (1 + m.2.2) := by
      dsimp [n, dot, eC]
      dsimp [dot] at hm
      linarith only [hm]
    have nm : dot n m = 1 + m.2.2 := by
      dsimp [n, dot, eC]
      dsimp [dot] at hm
      linarith only [hm]
    refine ⟨n, (1 + m.2.2)⁻¹, ?_, ?_⟩
    · rw [nn]
      field_simp
    · rw [halfTurn_apply, nm, inv_mul_cancel₀ hz, one_smul]
      dsimp [n]
      abel

private def diagonal (A : V3 ℝ →L[ℝ] V3 ℝ) : E →L[ℝ] E := A.prodMap A

private theorem diagonal_fst (A : V3 ℝ →L[ℝ] V3 ℝ) (p : E) : (diagonal A p).1 = A p.1 := rfl
private theorem diagonal_snd (A : V3 ℝ →L[ℝ] V3 ℝ) (p : E) : (diagonal A p).2 = A p.2 := rfl

section Transport

variable (A : V3 ℝ →L[ℝ] V3 ℝ) (hd : ∀ x y, dot (A x) (A y) = dot x y)
  (hc : ∀ x y, cross (A x) (A y) = A (cross x y))

include hd

private theorem diagonal_dot (u v : E) : dot6 (diagonal A u) (diagonal A v) = dot6 u v :=
  congrArg₂ (· + ·) (hd u.1 v.1) (hd u.2 v.2)

include hc in
private theorem diagonal_star (p u v : E) :
    star (diagonal A p) (diagonal A u) (diagonal A v) = star p u v := by
  have add (x y : V3 ℝ) : add3 (A x) (A y) = A (add3 x y) := (map_add A x y).symm
  have scale (a : ℝ) (x : V3 ℝ) : scale3 a (A x) = A (scale3 a x) := (map_smul A a x).symm
  have adj (x : E) : orbitAdj (diagonal A p) (diagonal A x) = A (orbitAdj p x) := by
    simp only [orbitAdj, diagonal_fst, diagonal_snd, hc, add]
  have solve (w : V3 ℝ) : solve3 (diagonal A p) (A w) = A (solve3 p w) := by
    simp only [solve3, denominator, diagonal_fst, diagonal_snd, hd, scale, add]
  have scaleL (s : ℝ) (a b : E) : dot6 (scale6 s a) b = s * dot6 a b := by
    rw [dot6_comm, dot6_scale_right, dot6_comm b]
  simp only [star, starOp, scaleL, dot6_sub_left, orbit_adjoint, adj, solve, hd, diagonal_dot A hd]

private theorem diagonal_radial (p u : E) :
    radial (diagonal A p) (diagonal A u) = diagonal A (radial p u) := by
  change (dot (A p.1) (A u.1) • A p.1, dot (A p.2) (A u.2) • A p.2) =
    (A (dot p.1 u.1 • p.1), A (dot p.2 u.2 • p.2))
  simp only [hd, map_smul]

private theorem diagonal_proj (p u : E) :
    proj (diagonal A p) (diagonal A u) = diagonal A (proj p u) := by
  simp only [proj_apply, diagonal_radial A hd, map_sub]

private theorem diagonal_chart (p z : E) :
    chart (diagonal A p) (diagonal A z) = diagonal A (chart p z) := by
  have eq (x v : V3 ℝ) : chart3 (A x) (A v) = A (chart3 x v) := by
    simp only [chart3, hd, map_smul, map_add]
  exact Prod.ext (eq p.1 z.1) (eq p.2 z.2)

private theorem diagonal_deriv (p z u : E) :
    fderiv ℝ (chart (diagonal A p)) (diagonal A z) (diagonal A u) =
      diagonal A (fderiv ℝ (chart p) z u) := by
  have diff (x y : E) : DifferentiableAt ℝ (chart x) y :=
    (smooth_chart (p := fun _ ↦ x) contDiffAt_const (z := fun w ↦ w) contDiffAt_id
      (x := y)).differentiableAt (by simp)
  have he : chart (diagonal A p) ∘ diagonal A = diagonal A ∘ chart p :=
    funext (diagonal_chart A hd p)
  have h := congrArg (fun f : E → E ↦ fderiv ℝ f z) he
  rw [fderiv_comp z (diff _ _) (diagonal A).differentiableAt,
    fderiv_comp z (diagonal A).differentiableAt (diff _ _), (diagonal A).fderiv,
    (diagonal A).fderiv] at h
  exact DFunLike.congr_fun h u

private theorem diagonal_velocity (p z u : E) :
    velocity (diagonal A p) (diagonal A z) (diagonal A u) = diagonal A (velocity p z u) := by
  simp only [velocity, ContinuousLinearMap.comp_apply, diagonal_proj A hd, diagonal_deriv A hd]

attribute [local irreducible] chartMetric g

include hc in
private theorem diagonal_background (p z u v : E) :
    chartMetric 0 0 (diagonal A p) (diagonal A z) (diagonal A u) (diagonal A v) =
      chartMetric 0 0 p z u v := by
  simp only [chartMetric_apply, chartPair, g_origin, diagonal_proj A hd, diagonal_chart A hd,
    diagonal_velocity A hd, diagonal_star A hd hc, diagonal_radial A hd, diagonal_dot A hd]

end Transport

/-- At every product of great circles the background connection vanishes on the angular basis. -/
theorem torus_gamma (p : E) (m : V3 ℝ) (hp : unitSphereProduct p)
    (hm : dot m m = 1) (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) (u v : E)
    (hu : u = torusU p m ∨ u = torusV p m) (hv : v = torusU p m ∨ v = torusV p m) :
    gamma (chartMetric 0 0 p) 0 u v = 0 := by
  obtain ⟨n, k, hk, hm'⟩ := halfTurn_to_pole m hm
  let T := halfTurn n k
  let R := diagonal T
  have hd := halfTurn_dot hk
  have hc := halfTurn_cross hk
  have hi := halfTurn_invol hk
  have invol : Function.Involutive R := fun w ↦ Prod.ext (hi w.1) (hi w.2)
  have unit : unitSphereProduct (R p) := ⟨(hd p.1 p.1).trans hp.1, (hd p.2 p.2).trans hp.2⟩
  have hs : zs (R p) = 0 := by
    change dot eC (T p.1) = 0
    rw [← hm']
    exact (hd m p.1).trans hx
  have ht : zt (R p) = 0 := by
    change dot eC (T p.2) = 0
    rw [← hm']
    exact (hd m p.2).trans hy
  have polar (x : V3 ℝ) : cross eC (T x) = T (cross m x) := hm' ▸ hc m x
  have ang (w : E) (hw : w = torusU p m ∨ w = torusV p m) :
      R w = Eu (R p) ∨ R w = Ev (R p) := by
    rcases hw with rfl | rfl
    · exact .inl (Prod.ext (polar p.1).symm (map_zero T))
    · exact .inr (Prod.ext (map_zero T) (polar p.2).symm)
  have pull := gamma_linear_pullback R (diagonal_background T hd hc p)
    (chartMetric_smooth 0 0 hp) (chartMetric_smooth 0 0 unit) invol
    (@chartMetric_positive 0 0 admissible_zero (R p) unit).invertible u v
  have vanish := equator_gamma admissible_zero (R p) unit hs ht (R u) (R v) (ang u hu) (ang v hv)
  exact invol.injective (pull.symm.trans (vanish.trans (map_zero R).symm))

end Hopf.Ambient.Deformation
