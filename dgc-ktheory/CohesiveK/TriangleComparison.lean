module

public import CohesiveK.Acyclic
public import CohesiveK.AllCones
public import CohesiveK.HomotopyClasses
public import CohesiveK.Shift

/-!
# The ordinary triangle group at a point

A triangle relation on objects uses a rotated cone and arbitrary homotopy
equivalences of its vertices. The class of each coefficient-acyclic object
vanishes by a triangle relation.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap
open Cubic.Twist (ComplexK₀ complexClass rankEquiv)

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} {E F G : Bounded A}

/-- Distinguished triples of objects, allowing any representatives of the
three vertices. The arrows themselves are not generators of K₀. -/
def Triangle (E F G : Bounded A) : Prop :=
  ∃ E' F' G' : Bounded A, HomotopyEquiv E E' ∧ HomotopyEquiv F F' ∧
    HomotopyEquiv G G' ∧ RotatedCone E' F' G'

theorem ShortExact.triangle (h : ShortExact E F G) : Triangle E F G :=
  ⟨E, F, G, .refl E, .refl F, .refl G, h.rotated⟩

theorem Closed.zero (E F : Bounded A) : Closed E F 0 :=
  ⟨fun _ _ _ ↦ zero_mem _, fun _ p ↦ (F.act_zero p).symm, fun _ ↦ map_zero _⟩

theorem Contractible.zero_homotopy (h : Contractible E) : HomotopicId E 0 := by
  obtain ⟨s, hd, hl, he⟩ := h
  refine ⟨-s, fun _ _ hx ↦ neg_mem (hd _ _ hx), ?_, ?_⟩
  · intro x p
    rw [LinearMap.neg_apply, hl, LinearMap.neg_apply, act_neg]
  · intro x
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, ← neg_add, he, add_neg_cancel]
    rfl

theorem Contractible.equiv (h : E.Contractible) (g : F.Contractible) : HomotopyEquiv E F := by
  refine ⟨0, 0, .zero _ _, .zero _ _, ?_, ?_⟩
  · simpa using h.zero_homotopy
  · simpa using g.zero_homotopy

/-- Presentation by triangle relations alone. -/
def triangleRelations (A : Positive k ι J) : Relations (Bounded A) where
  sequence := Triangle
  null _ := False

abbrev TriangleK₀ (A : Positive k ι J) := (triangleRelations A).K₀

abbrev triangleClass (E : Bounded A) : TriangleK₀ A := (triangleRelations A).cls E

theorem Triangle.add (h : Triangle E F G) :
    F.triangleClass = E.triangleClass + G.triangleClass :=
  (triangleRelations A).additivity h

theorem Contractible.triangle_zero (h : E.Contractible) : E.triangleClass = 0 := by
  let Z := bare A (stalkComplex (k := k) 0 (Fin 0 → k))
  have ac : Z.M.Acyclic := fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩
  have he := h.equiv ((contractible_iff Z).mpr ac)
  have strict : Strict Z Z 0 := by
    refine ⟨chain (C := Z.C) (D := Z.C) (f := 0) (fun _ _ _ ↦ zero_mem _)
      (fun _ ↦ map_zero _), ?_⟩
    intro x
    rw [LinearMap.zero_apply, rTensor_zero, LinearMap.zero_apply]
  have seq : ShortExact Z Z Z := ⟨0, 0, strict, strict, fun _ _ _ ↦ Subsingleton.elim _ _,
    fun _ ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ rfl⟩, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have t : Triangle E E E := ⟨Z, Z, Z, he, he, he, seq.rotated⟩
  exact add_left_cancel (t.add.symm.trans (add_zero _).symm)

variable (A)

/-- The map on the same generators from the strict quotient to the triangle quotient. -/
def toTriangles : K₀ A →+ TriangleK₀ A :=
  (relations A).descend triangleClass
    (fun _ _ _ h ↦ (ShortExact.triangle h).add)
    (fun E h ↦ ((contractible_iff E).mpr h).triangle_zero)

@[simp] theorem toTriangles_cls (E : Bounded A) :
    toTriangles A (cls E) = E.triangleClass := (relations A).descend_cls _ _ _ _

variable [Fintype ι]

/-- Every triangle relation holds already in the strict quotient. -/
def fromTriangles : TriangleK₀ A →+ K₀ A :=
  (triangleRelations A).descend cls (by
    rintro E F G ⟨E', F', G', e, f, g, cone⟩
    rw [e.cls_eq, f.cls_eq, g.cls_eq]
    exact cone.exact.add) (fun _ h ↦ False.elim h)

@[simp] theorem fromTriangles_cls (E : Bounded A) :
    fromTriangles A E.triangleClass = cls E := (triangleRelations A).descend_cls _ _ _ _

/-- The two quotients agree on every generator. -/
def triangleEquiv : K₀ A ≃+ TriangleK₀ A :=
  (toTriangles A).toAddEquiv (fromTriangles A)
    (by
      apply (relations A).hom_ext
      intro E
      change fromTriangles A (toTriangles A (cls E)) = _
      rw [toTriangles_cls, fromTriangles_cls]
      rfl)
    (by
      apply (triangleRelations A).hom_ext
      intro E
      change toTriangles A (fromTriangles A E.triangleClass) = _
      rw [fromTriangles_cls, toTriangles_cls]
      rfl)

/-- Inclusion of tensor-valued flat connections in coefficient degree zero. -/
def heartEquiv : Point.K₀ A.d₁ A.μ₁ ≃+ TriangleK₀ A :=
  (fromHeart A).trans (triangleEquiv A)

theorem heartEquiv_cls (M : Point.Connection A.d₁ A.μ₁) :
    heartEquiv A (Point.cls M) = (stalk 0 (Point.toRep (Pi.basisFun k ι) M)).triangleClass := by
  change toTriangles A (fromHeart A (Point.cls M)) = _
  rw [fromHeart_cls, toTriangles_cls]

/-- Simple coordinates of the ordinary triangulated Grothendieck group. -/
def triangleCoords : TriangleK₀ A ≃+ (Rep.Irr A.equations →₀ ℤ) :=
  (triangleEquiv A).symm.trans (coordinates A)

theorem triangle_simple {M : A.Heart} (h : M.Simple) :
    triangleCoords A (stalk 0 M).triangleClass = Finsupp.single (Rep.label h) 1 := by
  change coordinates A (fromTriangles A (stalk 0 M).triangleClass) = _
  rw [fromTriangles_cls, coordinates_stalk A h]

/-- Corollary 4.4 for the triangle presentation. -/
theorem triangle_euler (E : Bounded A) :
    E.triangleClass = ∑ᶠ n, signed n (stalk 0 (E.flatCohomology n)).triangleClass := by
  have he := congrArg ((toTriangles A).comp (inclusion A)) E.euler_formula
  rw [map_finsum _ E.flatCohomology_finite] at he
  change toTriangles A (stalkEquiv A ((stalkEquiv A).symm (cls E))) = _ at he
  rw [AddEquiv.apply_symm_apply, toTriangles_cls] at he
  refine he.trans (finsum_congr fun i ↦ ?_)
  rw [signed_map, AddMonoidHom.comp_apply, inclusion_cls, toTriangles_cls]

/-- Extension of coefficients to the regular differential. -/
def unit : ComplexK₀ k →+ TriangleK₀ A := (toTriangles A).comp (extend A)

/-- Taking the underlying coefficient complex. -/
def augmentation : TriangleK₀ A →+ ComplexK₀ k := (reduce A).comp (fromTriangles A)

omit [Fintype ι] in
theorem unit_cls (C : Cubic.Twist.Complexes k) :
    unit A (complexClass C) = (bare A C).triangleClass := by
  rw [unit, AddMonoidHom.comp_apply, extend_cls, toTriangles_cls]

theorem augmentation_cls (E : Bounded A) :
    augmentation A E.triangleClass = complexClass E.C := by
  rw [augmentation, AddMonoidHom.comp_apply, fromTriangles_cls, reduce_cls]

theorem split_triangle : LeftInverse (augmentation A) (unit A) := by
  intro z
  change reduce A ((triangleEquiv A).symm (triangleEquiv A (extend A z))) = z
  rw [AddEquiv.symm_apply_apply]
  exact split A z

variable [CharZero k]

theorem unit_formula (z : ComplexK₀ k) :
    triangleCoords A (unit A z) =
      unitMap (Rep.label (trivial_simple A)) (rankEquiv k z) := by
  change coordinates A ((triangleEquiv A).symm (triangleEquiv A (extend A z))) = _
  rw [AddEquiv.symm_apply_apply, extend_formula]

theorem augmentation_formula (z : TriangleK₀ A) :
    rankEquiv k (augmentation A z) = dimensionMap Rep.weight (triangleCoords A z) :=
  reduce_formula A (fromTriangles A z)

theorem triangle_criterion :
    (Bijective (unit A) ↔ ∀ M : Point.Connection A.d₁ A.μ₁, Point.Filtered A.d₁ A.μ₁ M) ∧
    (Bijective (augmentation A) ↔ ∀ M : Point.Connection A.d₁ A.μ₁, Point.Filtered A.d₁ A.μ₁ M) :=
  ⟨((triangleEquiv A).bijective.of_comp_iff' (extend A)).trans (criterion A).1,
    (Bijective.of_comp_iff (reduce A) (triangleEquiv A).symm.bijective).trans (criterion A).2⟩

end CohesiveK.Bounded
