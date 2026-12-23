import Hopf.RealMetric

/-!
# Simultaneous rotation of the ambient pair

Pulling the initial metric back along the rotation about `eB` moves its fixed label
`eA` with velocity `eC`. The background and the reflected `eB` terms are invariant.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient.Surface

/-- Rotation through angle `s` around the second coordinate axis. -/
def spin3 (s : ℝ) (u : V3 ℝ) : V3 ℝ :=
  (Real.cos s * u.1 + Real.sin s * u.2.2, u.2.1,
    -Real.sin s * u.1 + Real.cos s * u.2.2)

/-- Simultaneous rotation of both ambient factors. -/
def spin (s : ℝ) (p : E) : E := (spin3 s p.1, spin3 s p.2)

@[simp] theorem spin_zero (p : E) : spin 0 p = p := by simp [spin, spin3]

theorem spin3_add (s : ℝ) (u v : V3 ℝ) : spin3 s (u + v) = spin3 s u + spin3 s v := by
  ext <;> simp [spin3] <;> ring

theorem spin3_smul (s a : ℝ) (u : V3 ℝ) : spin3 s (a • u) = a • spin3 s u := by
  ext <;> simp [spin3] <;> ring

theorem spin_add (s : ℝ) (u v : E) : spin s (u + v) = spin s u + spin s v :=
  Prod.ext (spin3_add s u.1 v.1) (spin3_add s u.2 v.2)

theorem spin_smul (s a : ℝ) (u : E) : spin s (a • u) = a • spin s u :=
  Prod.ext (spin3_smul s a u.1) (spin3_smul s a u.2)

theorem spin_linear (s a b : ℝ) (u v : E) :
    spin s (a • u + b • v) = a • spin s u + b • spin s v := by rw [spin_add, spin_smul, spin_smul]

/-- The continuous linear action on the ambient six-space for fixed angle. -/
def spinLinear (s : ℝ) : E →L[ℝ] E := LinearMap.toContinuousLinearMap {
  toFun := spin s
  map_add' := spin_add s
  map_smul' := spin_smul s }

@[simp] theorem spinLinear_apply (s : ℝ) (p : E) : spinLinear s p = spin s p := rfl

theorem spin3_dot (s : ℝ) (u v : V3 ℝ) : dot (spin3 s u) (spin3 s v) = dot u v := by
  dsimp [spin3, dot]
  linear_combination (u.1 * v.1 + u.2.2 * v.2.2) * Real.sin_sq_add_cos_sq s

theorem spin3_cross (s : ℝ) (u v : V3 ℝ) :
    cross (spin3 s u) (spin3 s v) = spin3 s (cross u v) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp [spin3, cross]
  · ring
  · linear_combination (u.2.2 * v.1 - u.1 * v.2.2) * Real.sin_sq_add_cos_sq s
  · ring

theorem spin_unit (s : ℝ) {p : E} (hp : unitSphereProduct p) : unitSphereProduct (spin s p) :=
  ⟨(spin3_dot s p.1 p.1).trans hp.1, (spin3_dot s p.2 p.2).trans hp.2⟩

@[simp] theorem spin3_eB (s : ℝ) : spin3 s eB = eB := by simp [spin3, eB]

theorem spin_L (s : ℝ) (p : E) : spin s (L p) = L (spin s p) := by
  simp only [spin, L, orbit, ← spin3_cross, spin3_eB]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

@[fun_prop] theorem smooth_spin3 {s : X → ℝ} {u : X → V3 ℝ}
    (hs : ContDiffAt ℝ ∞ s x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun x ↦ spin3 (s x) (u x)) x := by unfold spin3; fun_prop

@[fun_prop] theorem smooth_spin {s : X → ℝ} {p : X → E}
    (hs : ContDiffAt ℝ ∞ s x) (hp : ContDiffAt ℝ ∞ p x) :
    ContDiffAt ℝ ∞ (fun x ↦ spin (s x) (p x)) x := by unfold spin; fun_prop

private theorem pairDeriv {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F} {g : ℝ → G} {df dg s}
    (hf : HasDerivAt f df s) (hg : HasDerivAt g dg s) :
    HasDerivAt (fun r ↦ (f r, g r)) (df, dg) s := HasFDerivAtFilter.prodMk hf hg

theorem spin3_hasDerivAt (s : ℝ) (u : V3 ℝ) :
    HasDerivAt (fun r ↦ spin3 r u) (cross eB (spin3 s u)) s := by
  have hx := ((Real.hasDerivAt_cos s).mul_const u.1).fun_add
    ((Real.hasDerivAt_sin s).mul_const u.2.2)
  have hz := ((Real.hasDerivAt_sin s).fun_neg.mul_const u.1).fun_add
    ((Real.hasDerivAt_cos s).mul_const u.2.2)
  have vel : cross eB (spin3 s u) =
      (-Real.sin s * u.1 + Real.cos s * u.2.2, 0, -Real.cos s * u.1 + -Real.sin s * u.2.2) := by
    ext <;> simp [cross, eB, spin3]
    ring
  rw [vel]
  exact pairDeriv hx (pairDeriv (hasDerivAt_const s u.2.1) hz)

theorem spin_hasDerivAt (s : ℝ) (p : E) :
    HasDerivAt (fun r ↦ spin r p) (L (spin s p)) s :=
  pairDeriv (spin3_hasDerivAt s p.1) (spin3_hasDerivAt s p.2)

theorem deriv_spin (s : ℝ) (p : E) : deriv (fun r ↦ spin r p) s = L (spin s p) :=
  (spin_hasDerivAt s p).deriv

theorem spin_star (s : ℝ) (p u v : E) :
    star (spin s p) (spin s u) (spin s v) = star p u v := by
  have add (a b : V3 ℝ) : add3 (spin3 s a) (spin3 s b) = spin3 s (add3 a b) :=
    (spin3_add s a b).symm
  have scale (c : ℝ) (a : V3 ℝ) : scale3 c (spin3 s a) = spin3 s (scale3 c a) :=
    (spin3_smul s c a).symm
  have adj (w : E) : orbitAdj (spin s p) (spin s w) = spin3 s (orbitAdj p w) := by
    simp only [orbitAdj, spin, spin3_cross, add]
  have solve (w : V3 ℝ) : solve3 (spin s p) (spin3 s w) = spin3 s (solve3 p w) := by
    simp only [solve3, denominator, spin, spin3_dot, scale, add]
  have scaleL (c : ℝ) (a b : E) : dot6 (scale6 c a) b = c * dot6 a b := by
    rw [dot6_comm, dot6_scale_right, dot6_comm b]
  have dd (a b : E) : dot6 (spin s a) (spin s b) = dot6 a b :=
    congrArg₂ (· + ·) (spin3_dot s a.1 b.1) (spin3_dot s a.2 b.2)
  simp only [star, starOp, scaleL, dot6_sub_left, orbit_adjoint, adj, solve, spin3_dot, dd]

theorem spin_iota (s : ℝ) (p : E) : iota (spin s p) = spin s (iota p) :=
  Prod.ext rfl (spin3_smul s (-1) p.2).symm

private theorem spin_rhoX (s : ℝ) (e : V3 ℝ) (p u : E) :
    rhoX (spin3 s e) (spin s p) (spin s u) = rhoX e p u := by
  simp only [rhoX, spin, spin3_cross, spin3_dot]

private theorem spin_rhoY (s : ℝ) (e : V3 ℝ) (p u : E) :
    rhoY (spin3 s e) (spin s p) (spin s u) = rhoY e p u := by
  simp only [rhoY, spin, spin3_cross, spin3_dot]

private theorem spin_nuX (s : ℝ) (p u : E) : nuX (spin s p) (spin s u) = nuX p u := by
  simp only [nuX, spin, spin3_cross, spin3_dot]

private theorem spin_nuY (s : ℝ) (p u : E) : nuY (spin s p) (spin s u) = nuY p u := by
  simp only [nuY, spin, spin3_cross, spin3_dot]

private theorem spin_pair (s : ℝ) (p : E) : dot (spin s p).1 (spin s p).2 = dot p.1 p.2 :=
  spin3_dot s p.1 p.2

theorem spin_hLabel (s : ℝ) (e : V3 ℝ) (p u v : E) :
    hLabel (spin3 s e) (spin s p) (spin s u) (spin s v) = hLabel e p u v := by
  simp only [hLabel, symProd, spin_rhoX, spin_rhoY, spin_nuX, spin_nuY, spin_pair]

theorem spin_kLabel (s : ℝ) (e : V3 ℝ) (p u v : E) :
    kLabel (spin3 s e) (spin s p) (spin s u) (spin s v) = kLabel e p u v := by
  simp only [kLabel, symProd, spin_rhoX, spin_rhoY, spin_pair]

/-- The pullback of the fixed label `eA` by the rotation. -/
private def movingA (s : ℝ) : V3 ℝ := (Real.cos s, 0, Real.sin s)

private theorem spin3_movingA (s : ℝ) : spin3 s (movingA s) = eA := by
  refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp [spin3, movingA, eA]
  · linear_combination Real.sin_sq_add_cos_sq s
  · ring

private def initialAlong (s t : ℝ) (p u v : E) : ℝ :=
  star p u v + t ^ 2 * (hLabel (movingA s) p u v + hLabel eB (iota p) (iota u) (iota v)) -
    t ^ 3 * (rhoY (movingA s) p u * rhoY (movingA s) p v) +
    t ^ 4 * (kLabel (movingA s) p u v + kLabel eB (iota p) (iota u) (iota v))

private theorem spin_initial_eq (s t : ℝ) (p u v : E) :
    initial t (spin s p) (spin s u) (spin s v) = initialAlong s t p u v := by
  unfold initial initialAlong
  conv_rhs =>
    rw [← spin_hLabel s (movingA s), ← spin_hLabel s eB, ← spin_kLabel s (movingA s),
      ← spin_kLabel s eB, ← spin_rhoY s (movingA s) p u, ← spin_rhoY s (movingA s) p v]
  simp only [spin_iota, spin_star, spin3_movingA, spin3_eB]

private theorem movingA_zero : movingA 0 = eA := by simp [movingA, eA]

private theorem movingA_rhoX (s : ℝ) (p u : E) :
    rhoX (movingA s) p u = Real.cos s * rhoX eA p u + Real.sin s * rhoX eC p u := by
  simp only [rhoX, dot, cross, eA, eC, movingA]
  ring

private theorem movingA_rhoY (s : ℝ) (p u : E) :
    rhoY (movingA s) p u = Real.cos s * rhoY eA p u + Real.sin s * rhoY eC p u := by
  simp only [rhoY, dot, cross, eA, eC, movingA]
  ring

private theorem movingA_hLabel (s : ℝ) (p u v : E) :
    hLabel (movingA s) p u v =
      Real.cos s * hLabel eA p u v + Real.sin s * hLabel eC p u v := by
  simp only [hLabel, symProd, movingA_rhoX, movingA_rhoY]
  ring

private theorem trig_deriv (a c : ℝ) :
    HasDerivAt (fun s ↦ Real.cos s * a + Real.sin s * c) c 0 := by
  simpa using ((Real.hasDerivAt_cos 0).mul_const a).fun_add ((Real.hasDerivAt_sin 0).mul_const c)

private theorem rhoX_deriv (p u : E) :
    HasDerivAt (fun s ↦ rhoX (movingA s) p u) (rhoX eC p u) 0 := by
  simpa only [movingA_rhoX] using trig_deriv (rhoX eA p u) (rhoX eC p u)

private theorem rhoY_deriv (p u : E) :
    HasDerivAt (fun s ↦ rhoY (movingA s) p u) (rhoY eC p u) 0 := by
  simpa only [movingA_rhoY] using trig_deriv (rhoY eA p u) (rhoY eC p u)

private theorem hLabel_deriv (p u v : E) :
    HasDerivAt (fun s ↦ hLabel (movingA s) p u v) (hLabel eC p u v) 0 := by
  simpa only [movingA_hLabel] using trig_deriv (hLabel eA p u v) (hLabel eC p u v)

/-- The two polarized terms from differentiating `kLabel` in the label. -/
def kLabelCross (p u v : E) : ℝ :=
  2 * psi (dot p.1 p.2) *
    (symProd (rhoX eC p) (rhoY eA p) u v + symProd (rhoX eA p) (rhoY eC p) u v)

private theorem kLabel_deriv (p u v : E) :
    HasDerivAt (fun s ↦ kLabel (movingA s) p u v) (kLabelCross p u v) 0 := by
  have h := (((rhoX_deriv p u).fun_mul (rhoY_deriv p v)).fun_add
    ((rhoY_deriv p u).fun_mul (rhoX_deriv p v))).const_mul (2 * psi (dot p.1 p.2))
  simp only [movingA_zero] at h
  unfold kLabel kLabelCross symProd
  convert h using 1
  ring

/-- Infinitesimal pullback of `initial` along the simultaneous rotation. -/
def lieInitial (t : ℝ) (p u v : E) : ℝ :=
  t ^ 2 * hLabel eC p u v - t ^ 3 * symProd (rhoY eA p) (rhoY eC p) u v +
    t ^ 4 * kLabelCross p u v

/-- Differentiation of all three moving ambient arguments, valid at every ambient pair. -/
theorem spin_initial (t : ℝ) (p u v : E) :
    HasDerivAt (fun s ↦ initial t (spin s p) (spin s u) (spin s v)) (lieInitial t p u v) 0 := by
  simp only [spin_initial_eq, initialAlong]
  have h := (((hLabel_deriv p u v).add_const (hLabel eB (iota p) (iota u) (iota v))).const_mul
    (t ^ 2)).const_add (star p u v)
  have r := ((rhoY_deriv p u).fun_mul (rhoY_deriv p v)).const_mul (t ^ 3)
  have k := ((kLabel_deriv p u v).add_const (kLabel eB (iota p) (iota u) (iota v))).const_mul
    (t ^ 4)
  simp only [movingA_zero] at r
  unfold lieInitial symProd
  convert (h.fun_sub r).fun_add k using 1
  ring

private theorem initial_affine (t : ℝ) (p u v w : E) :
    HasDerivAt (fun s : ℝ ↦ initial t p u (v + s • w)) (initial t p u w) 0 := by
  have lin (s : ℝ) : initial t p u (v + s • w) = initial t p u v + s * initial t p u w := by
    simpa only [one_smul, one_mul, g_initial] using g_linear t 0 p u v w 1 s
  simp only [lin]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (initial t p u w)).const_add (initial t p u v)

attribute [local irreducible] initial

/-- Split the derivative into its base-point contribution and the two rotating arguments. -/
theorem lieInitial_eq (t : ℝ) (p u v : E) (hp : unitSphereProduct p) :
    lieInitial t p u v =
      dInitial t p (L p) u v + initial t p (L u) v + initial t p u (L v) := by
  let F := fun a : E × E × E ↦ initial t a.1 a.2.1 a.2.2
  let D := fderiv ℝ F (p, u, v)
  have hd := (denominator_pos p hp).ne'
  have smooth : ContDiffAt ℝ ∞ F (p, u, v) := by
    unfold F
    fun_prop (disch := exact hd)
  have pull {q : ℝ → E × E × E} {dq} (h : HasDerivAt q dq 0) (hz : (p, u, v) = q 0) :
      HasDerivAt (fun s ↦ F (q s)) (D dq) 0 :=
    (smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h hz
  have rot (w : E) : HasDerivAt (fun s ↦ spin s w) (L w) 0 := by
    simpa only [spin_zero] using spin_hasDerivAt 0 w
  have constD (w : E) : HasDerivAt (fun _ : ℝ ↦ w) 0 0 := hasDerivAt_const 0 w
  have line (w d : E) : HasDerivAt (fun s : ℝ ↦ w + s • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add w
  have base : ContDiffAt ℝ ∞ (fun q ↦ initial t q u v) p :=
    smooth_initial contDiffAt_const contDiffAt_id contDiffAt_const contDiffAt_const hd
  have a : D (L p, 0, 0) = dInitial t p (L p) u v :=
    (pull (pairDeriv (rot p) (pairDeriv (constD u) (constD v))) (by simp)).unique
      ((base.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (rot p) (by simp))
  have b : D (0, L u, 0) = initial t p (L u) v := by
    apply (pull (pairDeriv (constD p) (pairDeriv (line u (L u)) (constD v))) (by simp)).unique
    change HasDerivAt (fun s : ℝ ↦ initial t p (u + s • L u) v) _ 0
    simpa only [initial_symm t p v] using initial_affine t p v u (L u)
  have c : D (0, 0, L v) = initial t p u (L v) :=
    (pull (pairDeriv (constD p) (pairDeriv (constD u) (line v (L v)))) (by simp)).unique
      (initial_affine t p u v (L v))
  calc
    lieInitial t p u v = D (L p, L u, L v) :=
      (spin_initial t p u v).unique (pull (pairDeriv (rot p) (pairDeriv (rot u) (rot v))) (by simp))
    _ = D (L p, 0, 0) + D (0, L u, 0) + D (0, 0, L v) := by
      rw [← map_add, ← map_add]
      simp
    _ = _ := by rw [a, b, c]

end Hopf.Ambient.Surface
