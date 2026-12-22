module

public import CohesiveK.Homogeneous

/-!
# Closed splittings and extension of morphisms

For retractions of X and Y onto their given presentations, send a map
f from X to Y to the composite of projection, f and inclusion. This
preserves the differential and composition. The identity goes to the
corresponding projector.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga.Space

universe u v

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A} {X Y Z U V W : Space B} {i j l : ℤ}

/-- Closed maps of degree zero. -/
structure Closed (X Y : Space B) where
  map : X.V →ₗ[k] Y.V
  degree : ∀ n x, x ∈ X.part n → map x ∈ Y.part n
  linear : ∀ a x, map (X.right a x) = Y.right a (map x)
  comm : ∀ x, Y.D (map x) = map (X.D x)

namespace Closed

def atDegree (f : Closed X Y) (i : ℤ) : X.hom Y i i :=
  ⟨f.map, fun n x hx ↦ by rw [sub_self, add_zero]; exact f.degree n x hx, f.linear⟩

theorem delta_zero (f : Closed X Y) (i : ℤ) : delta (f.atDegree i) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rw [delta_apply]
  change Y.D (f.map x) - (-1 : k) ^ (i - i) • f.map (X.D x) = 0
  rw [f.comm, sub_self i, zpow_zero, one_smul, sub_self]

def identity (X : Space B) : Closed X X where
  map := LinearMap.id
  degree _ _ hx := hx
  linear _ _ := rfl
  comm _ := rfl

end Closed

/-- A strict dg summand. -/
structure Split (X U : Space B) where
  inc : Closed X U
  pr : Closed U X
  left : ∀ x, pr.map (inc.map x) = x

namespace Split

def identity (X : Space B) : Split X X :=
  ⟨Closed.identity X, Closed.identity X, fun _ ↦ rfl⟩

variable (r : Split X U) (s : Split Y V) (t : Split Z W)

theorem cancel (i : ℤ) : comp (r.inc.atDegree i) (r.pr.atDegree i) = ident X i :=
  Subtype.ext (LinearMap.ext r.left)

/-- Inclusion of a homogeneous Hom space into the Hom of the larger modules. -/
def lift : X.hom Y i j →ₗ[k] U.hom V i j where
  toFun f := comp (r.pr.atDegree j) (comp f (s.inc.atDegree i))
  map_add' f g := Subtype.ext (LinearMap.ext fun x ↦
    map_add s.inc.map (f.val (r.pr.map x)) (g.val (r.pr.map x)))
  map_smul' c f := Subtype.ext (LinearMap.ext fun x ↦ map_smul s.inc.map c (f.val (r.pr.map x)))

theorem lift_apply (f : X.hom Y i j) (x : U.V) :
    (r.lift s f).val x = s.inc.map (f.val (r.pr.map x)) := rfl

theorem lift_comp (f : X.hom Y j l) (g : Y.hom Z i j) :
    comp (r.lift s f) (s.lift t g) = r.lift t (comp f g) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change t.inc.map (g.val (s.pr.map (s.inc.map (f.val (r.pr.map x))))) =
    t.inc.map (g.val (f.val (r.pr.map x)))
  rw [s.left]

theorem lift_delta (f : X.hom Y i j) : delta (r.lift s f) = r.lift s (delta f) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rw [delta_apply, lift_apply, lift_apply, lift_apply, delta_apply, s.inc.comm, r.pr.comm,
    map_sub, map_smul]

theorem lift_next (f : X.hom Y i j) : next (r.lift s f) = r.lift s (next f) := rfl

theorem inc_lift (f : X.hom Y i j) :
    comp (r.inc.atDegree j) (r.lift s f) = comp f (s.inc.atDegree i) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change s.inc.map (f.val (r.pr.map (r.inc.map x))) = s.inc.map (f.val x)
  rw [r.left]

theorem lift_pr (f : X.hom Y i j) :
    comp (r.lift s f) (s.pr.atDegree i) = comp (r.pr.atDegree j) f := by
  apply Subtype.ext
  apply LinearMap.ext
  exact fun x ↦ s.left (f.val (r.pr.map x))

end Split

theorem delta_ident (X : Space B) (i : ℤ) : delta (ident X i) = 0 :=
  (Closed.identity X).delta_zero i

end CohesiveK.Dga.Space
