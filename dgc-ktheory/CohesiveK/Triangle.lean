module

public import CohesiveK.ConeConstruction

/-!
# The triangulated Grothendieck group of the cubic example

We work with representatives. A distinguished triangle is a rotated cone with any
homotopy-equivalent representatives at its vertices. The group is presented by these
triangle relations alone. We compare it with the strict presentation in both directions.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Cubic.Twist

open Function LinearMap Module

universe u

variable {k : Type u} [Field k] {A B C : Twist k}

/-- Distinguished triangles, keeping just the three objects needed to present K₀. -/
def Triangle (A B C : Twist k) : Prop :=
  ∃ A' B' C' : Twist k, HomotopyEquiv A A' ∧ HomotopyEquiv B B' ∧
    HomotopyEquiv C C' ∧ RotatedCone A' B' C'

theorem ShortExact.triangle (h : ShortExact A B C) : Triangle A B C :=
  ⟨A, B, C, .refl A, .refl B, .refl C, h.rotatedCone⟩

theorem Closed.zero (A B : Twist k) : Closed A B 0 := by
  constructor
  · exact fun _ _ _ ↦ ⟨zero_mem _, zero_mem _, zero_mem _⟩
  · intro v a
    ext <;> simp [act]
  · intro v
    simp

theorem Contractible.zero_homotopy (h : A.Contractible) : HomotopicId A 0 := by
  obtain ⟨H, degree, lin, eq⟩ := h
  refine ⟨-H, ?_, ?_, ?_⟩
  · intro i v hv
    have e := degree i v hv
    exact ⟨neg_mem e.1, neg_mem e.2.1, neg_mem e.2.2⟩
  · intro v a
    rw [LinearMap.neg_apply, lin, LinearMap.neg_apply, act_neg]
  · intro v
    simp only [LinearMap.neg_apply, map_neg, ← neg_add, eq, add_neg_cancel, LinearMap.zero_apply]

theorem Contractible.homotopyEquiv (h : A.Contractible) (g : B.Contractible) :
    HomotopyEquiv A B := by
  refine ⟨0, 0, .zero _ _, .zero _ _, ?_, ?_⟩
  · simpa using h.zero_homotopy
  · simpa using g.zero_homotopy

/-- The presentation of K₀ by all triangle relations, with no further null relations. -/
def triangleRelations (k : Type u) [Field k] : Relations (Twist k) where
  sequence := Triangle
  null _ := False

abbrev TriangleK₀ (k : Type u) [Field k] := (triangleRelations k).K₀

/-- The triangle class of a bounded cubic cohesive module. -/
abbrev triangleClass (A : Twist k) : TriangleK₀ k := (triangleRelations k).cls A

theorem Triangle.add (h : Triangle A B C) :
    triangleClass B = triangleClass A + triangleClass C :=
  (triangleRelations k).additivity h

theorem Contractible.triangle_zero (h : A.Contractible) : triangleClass A = 0 := by
  let Z := stalk 0 (Flat.scalar k false (Fin 0 → k))
  have ac : Z.Acyclic := fun v _ ↦ ⟨0, Subsingleton.elim _ _⟩
  have e : HomotopyEquiv A Z := h.homotopyEquiv ac.contractible
  have seq : ShortExact Z Z Z := by
    refine ⟨0, 0, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun _ _ _ ↦ zero_mem _, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · exact ⟨fun _ _ _ ↦ zero_mem _, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · exact fun _ _ _ ↦ Subsingleton.elim _ _
    · exact fun x ↦ ⟨fun _ ↦ ⟨x, Subsingleton.elim _ _⟩, fun _ ↦ rfl⟩
    · exact fun x ↦ ⟨0, Subsingleton.elim _ _⟩
  have t : Triangle A A A := ⟨Z, Z, Z, e, e, e, seq.rotatedCone⟩
  exact add_left_cancel (t.add.symm.trans (add_zero _).symm)

/-- The strict relators hold in the triangle group. -/
def toTriangles (k : Type u) [Field k] : K₀ k →+ TriangleK₀ k :=
  (relations k).descend triangleClass
    (fun _ _ _ h ↦ (ShortExact.triangle h).add)
    (fun _ h ↦ (Acyclic.contractible h).triangle_zero)

@[simp] theorem toTriangles_cls (A : Twist k) : toTriangles k (cls A) = triangleClass A :=
  (relations k).descend_cls _ _ _ A

variable (k) [CharZero k]

/-- In characteristic zero the signed trace calculation proves invariance under a
change of representatives. -/
def fromTriangles : TriangleK₀ k →+ K₀ k :=
  (triangleRelations k).descend cls (fun _ _ _ h ↦ by
    obtain ⟨A', B', C', a, b, c, h'⟩ := h
    rw [a.cls_eq, b.cls_eq, c.cls_eq]
    exact h'.exact.add) (fun _ h ↦ False.elim h)

@[simp] theorem fromTriangles_class (A : Twist k) : fromTriangles k (triangleClass A) = cls A :=
  (triangleRelations k).descend_cls _ _ _ A

/-- The strict and triangulated presentations agree class by class. -/
def triangleEquiv : K₀ k ≃+ TriangleK₀ k :=
  (toTriangles k).toAddEquiv (fromTriangles k)
    ((relations k).hom_ext fun A ↦ by
      change fromTriangles k (toTriangles k (cls A)) = cls A
      rw [toTriangles_cls, fromTriangles_class])
    ((triangleRelations k).hom_ext fun A ↦ by
      change toTriangles k (fromTriangles k (triangleClass A)) = triangleClass A
      rw [fromTriangles_class, toTriangles_cls])

/-- The degree-zero inclusion of flat connections is an isomorphism on K₀. -/
def stalkEquiv : Flat.K₀ k ≃+ TriangleK₀ k := (heartEquiv k).trans (triangleEquiv k)

@[simp] theorem stalkEquiv_cls (M : Flat k) :
    stalkEquiv k (Flat.cls M) = triangleClass (stalk 0 M) := by
  change toTriangles k (inclusion k (Flat.cls M)) = _
  rw [inclusion_cls, toTriangles_cls]

/-- Coordinates of a virtual cohesive module in the two simple classes. -/
def triangleCoords : TriangleK₀ k ≃+ ℤ × ℤ :=
  (triangleEquiv k).symm.trans (coordinates k)

theorem triangleCoords_class (A : Twist k) :
    triangleCoords k (triangleClass A) = coordinates k (cls A) := by
  change coordinates k (fromTriangles k (triangleClass A)) = _
  rw [fromTriangles_class]

theorem triangleCoords_flat (M : Flat k) : triangleCoords k (triangleClass (stalk 0 M)) =
    ((finrank k M.X.ker : ℤ), (finrank k M.X.range : ℤ)) := by
  rw [triangleCoords_class, ← inclusion_cls, coordinates_inclusion]
  exact Flat.multiplicities_cls M

end CohesiveK.Cubic.Twist
