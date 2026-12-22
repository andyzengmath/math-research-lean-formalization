module

public import GlobalResolutions.AffineDuskin

@[expose] public section

/-!
# Strict arrows and triangle pastings of the affine nerve

A 2-arrow with source g at m and label h has target g ∂ₘ(h).
The real label is part of the cell even if the boundary is the identity.
We check both compositions, interchange, inverses, and the two actual
pastings around a tetrahedron of the ordered nerve.
-/

open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Affine

/-- The arrows from m to n in the action groupoid. -/
@[ext] structure Arrow (m n : Plane) where
  group : PosAff
  target : group • m = n

namespace Arrow

variable {m n p q : Plane}

def unit (m : Plane) : Arrow m m := ⟨1, one_smul _ _⟩

def comp (f : Arrow m n) (g : Arrow n p) : Arrow m p :=
  ⟨g.group * f.group, by rw [mul_smul, f.target, g.target]⟩

def inv (f : Arrow m n) : Arrow n m :=
  ⟨f.group⁻¹, (congrArg (fun u : Plane => f.group⁻¹ • u) f.target.symm).trans
    (inv_smul_smul _ _)⟩

theorem unit_comp (f : Arrow m n) : (unit m).comp f = f := Arrow.ext (mul_one _)

theorem comp_unit (f : Arrow m n) : f.comp (unit n) = f := Arrow.ext (one_mul _)

theorem comp_inv (f : Arrow m n) : f.comp f.inv = unit m := Arrow.ext (inv_mul_cancel _)

theorem inv_comp (f : Arrow m n) : f.inv.comp f = unit n := Arrow.ext (mul_inv_cancel _)

theorem assoc (f : Arrow m n) (g : Arrow n p) (h : Arrow p q) :
    (f.comp g).comp h = f.comp (g.comp h) := Arrow.ext (mul_assoc _ _ _).symm

/-- The target of a cell with prescribed source and scalar label. -/
def shift (f : Arrow m n) (a : ℝ) : Arrow m n :=
  ⟨f.group * boundary m a, by rw [mul_smul, boundary_fixes, f.target]⟩

end Arrow

@[ext] structure Cell {m n : Plane} (f g : Arrow m n) where
  label : ℝ
  target : f.group * boundary m label = g.group

namespace Cell

variable {m n p q : Plane} {f g h i : Arrow m n} {u v w : Arrow n p} {c d : Arrow p q}

def unit (f : Arrow m n) : Cell f f := ⟨0, by rw [boundary_zero, mul_one]⟩

def ofLabel (f : Arrow m n) (a : ℝ) : Cell f (f.shift a) := ⟨a, rfl⟩

def vertical (a : Cell f g) (b : Cell g h) : Cell f h :=
  ⟨a.label + b.label, by rw [boundary_add, ← mul_assoc, a.target, b.target]⟩

def inv (a : Cell f g) : Cell g f :=
  ⟨-a.label, by rw [← a.target, boundary_neg, mul_inv_cancel_right]⟩

def horizontal (a : Cell f g) (b : Cell u v) : Cell (f.comp u) (g.comp v) := by
  refine ⟨b.label + a.label, ?_⟩
  change u.group * f.group * boundary m _ = v.group * g.group
  rw [← horizontal_target, f.target, a.target, b.target]

theorem unit_vertical (a : Cell f g) : (unit f).vertical a = a := Cell.ext (zero_add _)

theorem vertical_unit (a : Cell f g) : a.vertical (unit g) = a := Cell.ext (add_zero _)

theorem vertical_inv (a : Cell f g) : a.vertical a.inv = unit f := Cell.ext (add_neg_cancel _)

theorem inv_vertical (a : Cell f g) : a.inv.vertical a = unit g := Cell.ext (neg_add_cancel _)

theorem vertical_assoc (a : Cell f g) (b : Cell g h) (e : Cell h i) :
    (a.vertical b).vertical e = a.vertical (b.vertical e) := Cell.ext (add_assoc _ _ _)

theorem interchange (a : Cell f g) (b : Cell g h) (s : Cell u v) (t : Cell v w) :
    (a.vertical b).horizontal (s.vertical t) =
      (a.horizontal s).vertical (b.horizontal t) :=
  Cell.ext (add_add_add_comm _ _ _ _)

theorem horizontal_unit_cells (f : Arrow m n) (u : Arrow n p) :
    (unit f).horizontal (unit u) = unit (f.comp u) := Cell.ext (zero_add _)

/-- Equality after identifying the source and target arrows by their
strict equalities. No identification of labels by their image is used. -/
theorem same {f' g' : Arrow m n} {a : Cell f g} {b : Cell f' g'}
    (hf : f = f') (hg : g = g') (hl : a.label = b.label) : HEq a b := by
  subst f' g'
  exact heq_of_eq (Cell.ext hl)

theorem unit_horizontal (a : Cell f g) :
    HEq ((unit (Arrow.unit m)).horizontal a) a :=
  same (Arrow.unit_comp _) (Arrow.unit_comp _) (add_zero _)

theorem horizontal_unit (a : Cell f g) :
    HEq (a.horizontal (unit (Arrow.unit n))) a :=
  same (Arrow.comp_unit _) (Arrow.comp_unit _) (zero_add _)

theorem horizontal_assoc (a : Cell f g) (b : Cell u v) (e : Cell c d) :
    HEq ((a.horizontal b).horizontal e) (a.horizontal (b.horizontal e)) :=
  same (Arrow.assoc _ _ _) (Arrow.assoc _ _ _) (add_assoc _ _ _).symm

/-- At the identity, the scalar kernel is exactly the group of 2-automorphisms. -/
def isotropyEquiv (m : Plane) : Cell (Arrow.unit m) (Arrow.unit m) ≃ secondIsotropy m where
  toFun a := ⟨a.label, by
    have e : 1 * boundary m a.label = 1 := a.target
    rw [one_mul] at e
    exact e⟩
  invFun a := ⟨a.1, (one_mul _).trans a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem isotropy_vertical (m : Plane) (a b : Cell (Arrow.unit m) (Arrow.unit m)) :
    isotropyEquiv m (a.vertical b) = isotropyEquiv m a + isotropyEquiv m b := rfl

end Cell

namespace Duskin

variable {V W X : Type*} [LinearOrder V] [LinearOrder W] [LinearOrder X]

theorem pull_id (S : Duskin V) : S.pull (OrderHom.id : V →o V) = S := rfl

theorem pull_comp (S : Duskin V) (f : W →o V) (g : X →o W) :
    (S.pull f).pull g = S.pull (f.comp g) := rfl

theorem Smooth.pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : E → Duskin V}
    (h : Smooth S) (f : W →o V) : Smooth (fun t => (S t).pull f) :=
  ⟨fun i => h.vertex (f i), fun i j u => h.edge (f i) (f j) (f.monotone u),
    fun i j k u v => h.label (f i) (f j) (f k) (f.monotone u) (f.monotone v)⟩

variable (S : Duskin V) {i j k l : V}

def arrow (h : i ≤ j) : Arrow (S.vertex i) (S.vertex j) :=
  ⟨S.edge i j h, S.target i j h⟩

def triangleCell (h : i ≤ j) (u : j ≤ k) :
    Cell ((S.arrow h).comp (S.arrow u)) (S.arrow (h.trans u)) :=
  ⟨S.label i j k h u, (S.triangle i j k h u).symm⟩

theorem pasting (h : i ≤ j) (u : j ≤ k) (v : k ≤ l) :
    HEq (((S.triangleCell h u).horizontal (Cell.unit (S.arrow v))).vertical
      (S.triangleCell (h.trans u) v))
      (((Cell.unit (S.arrow h)).horizontal (S.triangleCell u v)).vertical
        (S.triangleCell h (u.trans v))) := by
  apply Cell.same (Arrow.assoc _ _ _) rfl
  change 0 + S.label i j k h u + S.label i k l (h.trans u) v =
    S.label j k l u v + 0 + S.label i j l h (u.trans v)
  rw [S.tetra i j k l h u v]
  ring

end Duskin
end GlobalResolutions.Affine
