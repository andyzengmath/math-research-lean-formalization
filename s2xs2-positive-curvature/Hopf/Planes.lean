import Hopf.Background

/-!
# Change of tangent planes by a rank-one shear

The map in equation (6.3) acts on each column of an independent tangent pair.
Its inverse is another shear at the same base point.
-/

namespace Hopf.Ambient

open Std Lean.Grind

variable {R : Type} [Field R]

def eB : V3 R := (0, 1, 0)
def eC : V3 R := (0, 0, 1)
def L (p : V6 R) : V6 R := orbit p eB
def lam (p u : V6 R) : R := dot (cross eC p.1) u.1
def shear (p : V6 R) (r : R) (u : V6 R) : V6 R := sub6 u (scale6 (r * lam p u) (L p))

def Independent (u v : V6 R) : Prop :=
  ∀ a b : R, add6 (scale6 a u) (scale6 b v) = zero6 → a = 0 ∧ b = 0

/-- A point of the sphere product and an ordered basis for a tangent two-plane. -/
structure Frame (R : Type) [Field R] where
  p : V6 R
  u : V6 R
  v : V6 R
  hp : unitSphereProduct p
  hu : tangentAt p u
  hv : tangentAt p v
  independent : Independent u v

theorem Frame.ext {x y : Frame R} (hp : x.p = y.p) (hu : x.u = y.u) (hv : x.v = y.v) :
    x = y := by
  cases x
  cases y
  simp_all

private theorem dot_sub (x y z : V3 R) : dot x (sub3 y z) = dot x y - dot x z := by
  simp only [dot, sub3]
  grobner

theorem shear_tangent (p : V6 R) (r : R) (u : V6 R) (hu : tangentAt p u) :
    tangentAt p (shear p r u) := by
  have ht : tangentAt p (L p) := orbit_tangent p eB
  simp only [tangentAt, shear, sub6, scale6, dot_sub, dot_scale_right, ht.1, ht.2, hu.1, hu.2]
  constructor <;> grobner

private theorem lam_combination (p : V6 R) (a b : R) (u v : V6 R) :
    lam p (add6 (scale6 a u) (scale6 b v)) = a * lam p u + b * lam p v := by
  simp only [lam, add6, scale6, dot_add_right, dot_scale_right]

private theorem lam_shear (p : V6 R) (r : R) (u : V6 R) :
    lam p (shear p r u) = lam p u - r * lam p u * lam p (L p) := by
  simp only [lam, shear, sub6, scale6, dot_sub, dot_scale_right]

omit [Field R] in
private theorem coordinates6 {u v : V6 R}
    (h₁ : u.1.1 = v.1.1) (h₂ : u.1.2.1 = v.1.2.1) (h₃ : u.1.2.2 = v.1.2.2)
    (h₄ : u.2.1 = v.2.1) (h₅ : u.2.2.1 = v.2.2.1) (h₆ : u.2.2.2 = v.2.2.2) : u = v :=
  Prod.ext (Prod.ext h₁ (Prod.ext h₂ h₃)) (Prod.ext h₄ (Prod.ext h₅ h₆))

/-- The two columns transform compatibly with any change of generators. -/
theorem shear_combination (p : V6 R) (r a b : R) (u v : V6 R) :
    shear p r (add6 (scale6 a u) (scale6 b v)) =
      add6 (scale6 a (shear p r u)) (scale6 b (shear p r v)) := by
  simp only [shear, lam_combination]
  apply coordinates6 <;> simp only [sub6, scale6, add6, sub3, scale3, add3] <;> grobner

private theorem shear_zero (p : V6 R) (r : R) : shear p r zero6 = zero6 := by
  have hz : lam p zero6 = 0 := by
    simp only [lam, zero6, zero3, dot]
    grobner
  simp only [shear, hz]
  apply coordinates6 <;> simp only [sub6, scale6, sub3, scale3] <;> grobner

private theorem shear_comp (p : V6 R) (r s : R) (h : r + s - r*s*lam p (L p) = 0)
    (u : V6 R) : shear p s (shear p r u) = u := by
  rw [shear]
  rw [lam_shear]
  unfold shear
  apply coordinates6 <;> simp only [sub6, scale6, sub3, scale3] <;> grobner

/-- Parameter of the inverse shear at a fixed point. -/
def inverseParam (p : V6 R) (r : R) : R := -r / (1 - r * lam p (L p))

private theorem inverseParam_eq (p : V6 R) (r : R) (h : 1 - r * lam p (L p) ≠ 0) :
    r + inverseParam p r - r * inverseParam p r * lam p (L p) = 0 := by
  unfold inverseParam
  rw [Field.div_eq_mul_inv]
  have cancel := Field.mul_inv_cancel h
  grobner

theorem shear_inverse (p : V6 R) (r : R) (h : 1 - r * lam p (L p) ≠ 0) (u : V6 R) :
    shear p (inverseParam p r) (shear p r u) = u :=
  shear_comp p r _ (inverseParam_eq p r h) u

theorem inverse_shear (p : V6 R) (r : R) (h : 1 - r * lam p (L p) ≠ 0) (u : V6 R) :
    shear p r (shear p (inverseParam p r) u) = u := by
  have eqn := inverseParam_eq p r h
  exact shear_comp p _ r (by grobner) u

/-- A vector lies in the span of two columns exactly when its image lies in their image span. -/
theorem shear_span_iff (p : V6 R) (r : R) (h : 1 - r * lam p (L p) ≠ 0) (u v w : V6 R) :
    (∃ a b, add6 (scale6 a (shear p r u)) (scale6 b (shear p r v)) = shear p r w) ↔
      ∃ a b, add6 (scale6 a u) (scale6 b v) = w := by
  constructor
  · rintro ⟨a, b, eqn⟩
    rw [← shear_combination] at eqn
    have recover := congrArg (shear p (inverseParam p r)) eqn
    simp only [shear_inverse p r h] at recover
    exact ⟨a, b, recover⟩
  · rintro ⟨a, b, eqn⟩
    exact ⟨a, b, (shear_combination p r a b u v).symm.trans (congrArg (shear p r) eqn)⟩

private def shearFrame (f : Frame R) (r s : R) (undo : ∀ w, shear f.p s (shear f.p r w) = w) :
    Frame R where
  p := f.p
  u := shear f.p r f.u
  v := shear f.p r f.v
  hp := f.hp
  hu := shear_tangent f.p r f.u f.hu
  hv := shear_tangent f.p r f.v f.hv
  independent := by
    intro a b h
    rw [← shear_combination] at h
    have hz := congrArg (shear f.p s) h
    rw [undo, shear_zero] at hz
    exact f.independent a b hz

/-- Act by the shear on every frame at a nonsingular point. Use the identity at a singular one. -/
noncomputable def phi (r : R) (f : Frame R) : Frame R := by
  classical
  exact if h : 1 - r * lam f.p (L f.p) ≠ 0 then
    shearFrame f r (inverseParam f.p r) (shear_inverse f.p r h)
  else f

theorem phi_spec_of_ne (r : R) (f : Frame R) (h : 1 - r * lam f.p (L f.p) ≠ 0) :
    (phi r f).p = f.p ∧ (phi r f).u = shear f.p r f.u ∧ (phi r f).v = shear f.p r f.v := by
  rw [phi, dite_eq_left h]
  exact ⟨rfl, rfl, rfl⟩

theorem lam_L (p : V6 R) : lam p (L p) = -(p.1.2.1 * p.1.2.2) := by
  simp only [L, lam, orbit, eB, eC, cross, dot]
  grobner

/-- The two separate equator directions at the pair ((1,0,0),(1,0,0)). -/
def testFrame : Frame R where
  p := ((1, 0, 0), (1, 0, 0))
  u := (eB, zero3)
  v := (zero3, eB)
  hp := by constructor <;> simp only [dot] <;> grobner
  hu := by constructor <;> simp only [dot, eB, zero3] <;> grobner
  hv := by constructor <;> simp only [dot, eB, zero3] <;> grobner
  independent := by
    intro a b h
    have hu := congrArg (fun w : V6 R ↦ w.1.2.1) h
    have hv := congrArg (fun w : V6 R ↦ w.2.2.1) h
    change a * 1 + b * 0 = 0 at hu
    change a * 0 + b * 1 = 0 at hv
    constructor <;> grobner

/-- The first generator acquires the same third coordinate in each factor. -/
theorem testFrame_phi (r : R) :
    (phi r testFrame).p = ((1, 0, 0), (1, 0, 0)) ∧
    (phi r testFrame).u = ((0, 1, r), (0, 0, r)) ∧ (phi r testFrame).v = (zero3, eB) := by
  have h : 1 - r * lam testFrame.p (L testFrame.p) ≠ 0 := by
    rw [lam_L]
    change 1 - r * -(0 * 0) ≠ 0
    intro eqn
    have bad : (1 : R) = 0 := by grobner
    exact Field.zero_ne_one bad.symm
  obtain ⟨hp, hu, hv⟩ := phi_spec_of_ne r testFrame h
  refine ⟨hp, hu.trans ?_, hv.trans ?_⟩ <;> apply coordinates6 <;>
    simp only [shear, lam, L, orbit, dot, cross, sub6, sub3, scale6, scale3, testFrame,
      zero3, eB, eC] <;> grobner

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- At a unit point the absolute value of the shear's contraction is at most one half. -/
theorem lam_L_bounds (p : V6 R) (hp : unitSphereProduct p) :
    -1 ≤ 2 * lam p (L p) ∧ 2 * lam p (L p) ≤ 1 := by
  rw [lam_L]
  have unit := hp.1
  unfold dot at unit
  have h₁ := OrderedRing.sq_nonneg (a := p.1.1)
  have h₂ := OrderedRing.sq_nonneg (a := p.1.2.1 - p.1.2.2)
  have h₃ := OrderedRing.sq_nonneg (a := p.1.2.1 + p.1.2.2)
  constructor <;> grind

theorem shear_den_pos (p : V6 R) (hp : unitSphereProduct p) (r : R) (lo : -1 < r) (hi : r < 1) :
    0 < 1 - r * lam p (L p) := by
  obtain ⟨lower, upper⟩ := lam_L_bounds p hp
  by_cases hr : 0 ≤ r
  · have := OrderedRing.mul_nonneg hr (show 0 ≤ 1 - lam p (L p) by grind)
    grind
  · have := OrderedRing.mul_nonneg (show 0 ≤ -r by grind) (show 0 ≤ 1 + lam p (L p) by grind)
    grind

theorem phi_spec (r : R) (lo : -1 < r) (hi : r < 1) (f : Frame R) :
    (phi r f).p = f.p ∧ (phi r f).u = shear f.p r f.u ∧ (phi r f).v = shear f.p r f.v :=
  phi_spec_of_ne r f (Preorder.ne_of_gt (shear_den_pos f.p f.hp r lo hi))

/-- Every independent tangent pair has a preimage with the very same base point. -/
theorem phi_onto (r : R) (lo : -1 < r) (hi : r < 1) : ∀ f : Frame R, ∃ x, phi r x = f := by
  intro f
  have h := Preorder.ne_of_gt (shear_den_pos f.p f.hp r lo hi)
  let x := shearFrame f (inverseParam f.p r) r (inverse_shear f.p r h)
  obtain ⟨hp, hu, hv⟩ := phi_spec r lo hi x
  exact ⟨x, Frame.ext hp (hu.trans (inverse_shear f.p r h f.u))
    (hv.trans (inverse_shear f.p r h f.v))⟩

end Hopf.Ambient
