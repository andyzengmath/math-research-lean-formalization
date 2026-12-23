import Std

/-!
# The ambient Cheeger background on the product of unit spheres

The coordinate operator `cometricOp` is the Euclidean identification of the
cometric in equation (2.1). Its explicit inverse defines `star`. All vector
operations are named to allow reuse alongside other vector-space instances.
-/

namespace Hopf.Ambient

open Std Lean.Grind

abbrev V3 (R : Type) := R × R × R
abbrev V6 (R : Type) := V3 R × V3 R

variable {R : Type} [Field R]

def zero3 : V3 R := (0, 0, 0)
def zero6 : V6 R := (zero3, zero3)

def add3 (u v : V3 R) : V3 R := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
def sub3 (u v : V3 R) : V3 R := (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)
def scale3 (a : R) (u : V3 R) : V3 R := (a*u.1, a*u.2.1, a*u.2.2)

def add6 (u v : V6 R) : V6 R := (add3 u.1 v.1, add3 u.2 v.2)
def sub6 (u v : V6 R) : V6 R := (sub3 u.1 v.1, sub3 u.2 v.2)
def scale6 (a : R) (u : V6 R) : V6 R := (scale3 a u.1, scale3 a u.2)

def dot (u v : V3 R) : R := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

def cross (u v : V3 R) : V3 R :=
  (u.2.1*v.2.2 - u.2.2*v.2.1, u.2.2*v.1 - u.1*v.2.2, u.1*v.2.1 - u.2.1*v.1)

def dot6 (u v : V6 R) : R := dot u.1 v.1 + dot u.2 v.2

def unitSphereProduct (p : V6 R) : Prop := dot p.1 p.1 = 1 ∧ dot p.2 p.2 = 1

/-- The diagonal infinitesimal rotation at the ambient pair. -/
def orbit (p : V6 R) (q : V3 R) : V6 R := (cross q p.1, cross q p.2)

/-- The Euclidean adjoint of the infinitesimal rotation. -/
def orbitAdj (p u : V6 R) : V3 R := add3 (cross p.1 u.1) (cross p.2 u.2)

/-- Euclidean coordinate operator for the cometric, (2I + AA*)/3. -/
def cometricOp (p u : V6 R) : V6 R :=
  add6 (scale6 (2/3) u) (scale6 (1/3) (orbit p (orbitAdj p u)))

def denominator (p : V6 R) : R := 9 - (dot p.1 p.2)^2

/-- Explicit solution of (2I + A*A)z = w at a product of unit vectors. -/
def solve3 (p : V6 R) (w : V3 R) : V3 R :=
  let c := dot p.1 p.2
  let a := dot p.1 w
  let b := dot p.2 w
  let l := (3*a + c*b) / denominator p
  let m := (c*a + 3*b) / denominator p
  scale3 (1/4) (add3 w (add3 (scale3 l p.1) (scale3 m p.2)))

/-- The primal coordinate operator, applied without selecting a frame. -/
def starOp (p u : V6 R) : V6 R :=
  scale6 (3/2) (sub6 u (orbit p (solve3 p (orbitAdj p u))))

/-- The ambient extension of the paper's Cheeger background. -/
def star (p u v : V6 R) : R := dot6 (starOp p u) v

omit [Field R] in
private theorem eq3 {u v : V3 R} (h₁ : u.1 = v.1) (h₂ : u.2.1 = v.2.1)
    (h₃ : u.2.2 = v.2.2) : u = v :=
  Prod.ext h₁ (Prod.ext h₂ h₃)

theorem dot_comm (u v : V3 R) : dot u v = dot v u := by unfold dot; grobner

theorem dot_add_right (u v w : V3 R) : dot u (add3 v w) = dot u v + dot u w := by
  simp only [dot, add3]
  grobner

theorem dot_scale_right (a : R) (u v : V3 R) : dot u (scale3 a v) = a * dot u v := by
  simp only [dot, scale3]
  grobner

theorem dot6_comm (u v : V6 R) : dot6 u v = dot6 v u := by
  unfold dot6
  rw [dot_comm u.1, dot_comm u.2]

theorem dot6_add_right (u v w : V6 R) : dot6 u (add6 v w) = dot6 u v + dot6 u w := by
  simp only [dot6, add6, dot_add_right]
  grobner

theorem dot6_scale_right (a : R) (u v : V6 R) : dot6 u (scale6 a v) = a * dot6 u v := by
  simp only [dot6, scale6, dot_scale_right]
  grobner

theorem dot6_sub_left (u v w : V6 R) : dot6 (sub6 u v) w = dot6 u w - dot6 v w := by
  simp only [dot6, sub6, dot, sub3]
  grobner

theorem orbit_adjoint (p u : V6 R) (q : V3 R) : dot6 (orbit p q) u = dot q (orbitAdj p u) := by
  simp only [dot6, dot, orbit, orbitAdj, add3, cross]
  grobner

private theorem dot6_orbit_right (p u : V6 R) (q : V3 R) :
    dot6 u (orbit p q) = dot (orbitAdj p u) q := by
  rw [dot6_comm, orbit_adjoint, dot_comm]

theorem star_add_right (p u v w : V6 R) : star p u (add6 v w) = star p u v + star p u w :=
  dot6_add_right _ _ _

theorem star_scale_right (p u v : V6 R) (a : R) : star p u (scale6 a v) = a * star p u v :=
  dot6_scale_right _ _ _

theorem cometric_pairing (p u v : V6 R) :
    dot6 u (cometricOp p v) =
      (2/3)*dot6 u v + (1/3)*dot (orbitAdj p u) (orbitAdj p v) := by
  simp only [cometricOp, dot6_add_right, dot6_scale_right, dot6_orbit_right]

theorem cometricOp_selfAdjoint (p u v : V6 R) :
    dot6 (cometricOp p u) v = dot6 u (cometricOp p v) := by
  rw [dot6_comm (cometricOp p u), cometric_pairing, cometric_pairing, dot6_comm v u,
    dot_comm (orbitAdj p v) (orbitAdj p u)]

private theorem cometricOp_zero (p : V6 R) : cometricOp p zero6 = zero6 := by
  apply Prod.ext <;> apply eq3 <;>
    simp only [cometricOp, zero6, zero3, orbit, orbitAdj, add6, scale6, add3, scale3, cross] <;>
    grobner

private theorem eq_of_sub6_zero {u v : V6 R} (h : sub6 u v = zero6) : u = v := by
  have restore : add6 (sub6 u v) v = u := by
    apply Prod.ext <;> apply eq3 <;> simp only [add6, sub6, add3, sub3] <;> grobner
  have hz : add6 zero6 v = v := by
    apply Prod.ext <;> apply eq3 <;> simp only [add6, add3, zero6, zero3] <;> grobner
  rw [h, hz] at restore
  exact restore.symm

/-- At a unit pair these two orthogonality equations describe the tangent space. -/
def tangentAt (p u : V6 R) : Prop := dot p.1 u.1 = 0 ∧ dot p.2 u.2 = 0

private theorem cross_tangent (x q : V3 R) : dot x (cross q x) = 0 := by
  simp only [cross, dot]
  grobner

theorem orbit_tangent (p : V6 R) (q : V3 R) : tangentAt p (orbit p q) :=
  ⟨cross_tangent p.1 q, cross_tangent p.2 q⟩

private theorem dot_sub_right (u v w : V3 R) : dot u (sub3 v w) = dot u v - dot u w := by
  simp only [dot, sub3]
  grobner

theorem starOp_tangent (p u : V6 R) (hu : tangentAt p u) : tangentAt p (starOp p u) := by
  unfold tangentAt starOp scale6 sub6 orbit
  simp only [dot_scale_right, dot_sub_right, cross_tangent, hu.1, hu.2]
  constructor <;> grobner

theorem cometricOp_tangent (p u : V6 R) (hu : tangentAt p u) : tangentAt p (cometricOp p u) := by
  unfold tangentAt cometricOp add6 scale6 orbit
  simp only [dot_add_right, dot_scale_right, cross_tangent, hu.1, hu.2]
  constructor <;> grobner

private theorem triple_cross (x z : V3 R) :
    cross x (cross z x) = sub3 (scale3 (dot x x) z) (scale3 (dot x z) x) := by
  apply eq3 <;> simp only [cross, dot, sub3, scale3] <;> grobner

private theorem orbitAdj_scale (p u : V6 R) (s : R) :
    orbitAdj p (scale6 s u) = scale3 s (orbitAdj p u) := by
  apply eq3 <;> simp only [orbitAdj, scale6, cross, add3, scale3] <;> grobner

private theorem orbitAdj_sub (p u v : V6 R) :
    orbitAdj p (sub6 u v) = sub3 (orbitAdj p u) (orbitAdj p v) := by
  apply eq3 <;> simp only [orbitAdj, sub6, cross, add3, sub3] <;> grobner

private theorem orbit_scale (p : V6 R) (q : V3 R) (s : R) :
    orbit p (scale3 s q) = scale6 s (orbit p q) := by
  apply Prod.ext <;> apply eq3 <;> simp only [orbit, scale6, scale3, cross] <;> grobner

private theorem lagrange (x y : V3 R) :
    dot x y ^ 2 + dot (cross x y) (cross x y) = dot x x * dot y y := by
  simp only [dot, cross]
  grobner

/- The two equations determine the coefficients along x and y even at collinear pairs. -/
private theorem solve_scalars (c a b : R) (hd : 9 - c^2 ≠ 0) :
    let l := (3*a + c*b) / (9-c^2)
    let m := (c*a + 3*b) / (9-c^2)
    3*l - c*m = a ∧ 3*m - c*l = b := by
  dsimp only
  simp only [Field.div_eq_mul_inv]
  have h := Field.mul_inv_cancel hd
  constructor <;> grobner

/- Taking inner products recovers the coefficients as the two pairings of z. -/
private theorem solve_pairings [IsCharP R 0] (p : V6 R) (hp : unitSphereProduct p)
    (w : V3 R) (l m : R) (hl : 3*l - dot p.1 p.2*m = dot p.1 w)
    (hm : 3*m - dot p.1 p.2*l = dot p.2 w) :
    let z := scale3 (1/4) (add3 w (add3 (scale3 l p.1) (scale3 m p.2)))
    dot p.1 z = l ∧ dot p.2 z = m := by
  dsimp only
  simp only [dot_add_right, dot_scale_right, hp.1, hp.2]
  rw [dot_comm p.2 p.1]
  constructor <;> grobner

/- Expanding A*A by the vector triple product verifies the three-dimensional normal equation. -/
private theorem normal_eq [IsCharP R 0] (p : V6 R) (hp : unitSphereProduct p)
    (w : V3 R) (l m : R) (hl : 3*l - dot p.1 p.2*m = dot p.1 w)
    (hm : 3*m - dot p.1 p.2*l = dot p.2 w) :
    let z := scale3 (1/4) (add3 w (add3 (scale3 l p.1) (scale3 m p.2)))
    sub3 w (orbitAdj p (orbit p z)) = scale3 2 z := by
  dsimp only
  obtain ⟨hlz, hmz⟩ := solve_pairings p hp w l m hl hm
  simp only [orbitAdj, orbit, triple_cross, hp.1, hp.2, hlz, hmz]
  apply eq3 <;> simp only [scale3, sub3, add3] <;> grobner

/-- Normal equation with its sole point-dependent denominator made explicit. -/
theorem solve3_spec_of_ne [IsCharP R 0] (p : V6 R) (hp : unitSphereProduct p)
    (hd : denominator p ≠ 0) (w : V3 R) :
    sub3 w (orbitAdj p (orbit p (solve3 p w))) = scale3 2 (solve3 p w) := by
  obtain ⟨hl, hm⟩ := solve_scalars (dot p.1 p.2) (dot p.1 w) (dot p.2 w) hd
  exact normal_eq p hp w _ _ hl hm

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem dot_self_nonneg (u : V3 R) : 0 ≤ dot u u := by
  have ha := OrderedRing.sq_nonneg (a := u.1)
  have hb := OrderedRing.sq_nonneg (a := u.2.1)
  have hc := OrderedRing.sq_nonneg (a := u.2.2)
  unfold dot
  grind

/-- The inverse denominator is at least eight, also when the two points are collinear. -/
theorem eight_le_denominator (p : V6 R) (hp : unitSphereProduct p) : 8 ≤ denominator p := by
  have h := lagrange p.1 p.2
  rw [hp.1, hp.2] at h
  have hn := dot_self_nonneg (cross p.1 p.2)
  unfold denominator
  grind

theorem denominator_pos (p : V6 R) (hp : unitSphereProduct p) : 0 < denominator p := by
  have h := eight_le_denominator p hp
  grind

theorem solve3_spec (p : V6 R) (hp : unitSphereProduct p) (w : V3 R) :
    sub3 w (orbitAdj p (orbit p (solve3 p w))) = scale3 2 (solve3 p w) :=
  solve3_spec_of_ne p hp (Preorder.ne_of_gt (denominator_pos p hp)) w

/-- Applying the article's cometric to the explicit primal operator recovers the input. -/
theorem cometricOp_starOp (p : V6 R) (hp : unitSphereProduct p) (u : V6 R) :
    cometricOp p (starOp p u) = u := by
  unfold cometricOp starOp
  rw [orbitAdj_scale, orbitAdj_sub, solve3_spec p hp, orbit_scale, orbit_scale]
  generalize orbit p (solve3 p (orbitAdj p u)) = t
  apply Prod.ext <;> apply eq3 <;> simp only [scale6, add6, sub6, scale3, add3, sub3] <;> grobner

private theorem eq_zero3_of_dot_self {u : V3 R} (h : dot u u = 0) : u = zero3 := by
  have ha := OrderedRing.sq_nonneg (a := u.1)
  have hb := OrderedRing.sq_nonneg (a := u.2.1)
  have hc := OrderedRing.sq_nonneg (a := u.2.2)
  unfold dot at h
  apply eq3
  · exact Field.of_pow_eq_zero _ 2 (show u.1^2 = 0 by grind)
  · exact Field.of_pow_eq_zero _ 2 (show u.2.1^2 = 0 by grind)
  · exact Field.of_pow_eq_zero _ 2 (show u.2.2^2 = 0 by grind)

private theorem eq_zero6_of_dot6_self {u : V6 R} (h : dot6 u u = 0) : u = zero6 := by
  have hx := dot_self_nonneg u.1
  have hy := dot_self_nonneg u.2
  unfold dot6 at h
  exact Prod.ext (eq_zero3_of_dot_self (by grind)) (eq_zero3_of_dot_self (by grind))

theorem dot6_self_pos (u : V6 R) (hu : u ≠ zero6) : 0 < dot6 u u := by
  have hn : dot6 u u ≠ 0 := fun h ↦ hu (eq_zero6_of_dot6_self h)
  have hx := dot_self_nonneg u.1
  have hy := dot_self_nonneg u.2
  unfold dot6 at hn ⊢
  grind

/-- Strict positivity of the cometric on the entire nonzero ambient space. -/
theorem cometric_self_pos (p u : V6 R) (hu : u ≠ zero6) : 0 < dot6 u (cometricOp p u) := by
  rw [cometric_pairing]
  have h₁ := OrderedRing.mul_pos (show (0 : R) < 2/3 by grind) (dot6_self_pos u hu)
  have h₂ := OrderedRing.mul_nonneg (show (0 : R) ≤ 1/3 by grind) (dot_self_nonneg (orbitAdj p u))
  grind

/-- Strict positivity of the primal form on every nonzero ambient vector. -/
theorem star_pos (p : V6 R) (hp : unitSphereProduct p) (u : V6 R) (hu : u ≠ zero6) :
    0 < star p u u := by
  have h : starOp p u ≠ zero6 := by
    intro hz
    have inverse := cometricOp_starOp p hp u
    rw [hz, cometricOp_zero] at inverse
    exact hu inverse.symm
  have energy := cometric_self_pos p (starOp p u) h
  rw [cometricOp_starOp p hp] at energy
  exact energy

/-- Symmetry of the explicit primal form at unit pairs. -/
theorem star_symm (p : V6 R) (hp : unitSphereProduct p) (u v : V6 R) :
    star p u v = star p v u := by
  have h := cometricOp_selfAdjoint p (starOp p u) (starOp p v)
  rw [cometricOp_starOp p hp, cometricOp_starOp p hp, dot6_comm u] at h
  exact h.symm

private theorem eq_of_pairings (u v : V6 R) (h : ∀ w, dot6 u w = dot6 v w) : u = v := by
  apply eq_of_sub6_zero
  apply eq_zero6_of_dot6_self
  rw [dot6_sub_left, h]
  grobner

/-- Applying the primal operator to the article's cometric also recovers the input. -/
theorem starOp_cometricOp (p : V6 R) (hp : unitSphereProduct p) (u : V6 R) :
    starOp p (cometricOp p u) = u := by
  apply eq_of_pairings
  intro v
  calc
    dot6 (starOp p (cometricOp p u)) v = dot6 (starOp p v) (cometricOp p u) :=
      star_symm p hp _ _
    _ = dot6 (cometricOp p (starOp p v)) u := (cometricOp_selfAdjoint p _ _).symm
    _ = dot6 u v := by rw [cometricOp_starOp p hp, dot6_comm v]

theorem star_add_left (p : V6 R) (hp : unitSphereProduct p) (u v w : V6 R) :
    star p (add6 u v) w = star p u w + star p v w := by
  rw [star_symm p hp (add6 u v) w, star_add_right, star_symm p hp w u, star_symm p hp w v]

theorem star_scale_left (p : V6 R) (hp : unitSphereProduct p) (a : R) (u v : V6 R) :
    star p (scale6 a u) v = a * star p u v := by
  rw [star_symm p hp (scale6 a u) v, star_scale_right, star_symm p hp v u]

end Hopf.Ambient