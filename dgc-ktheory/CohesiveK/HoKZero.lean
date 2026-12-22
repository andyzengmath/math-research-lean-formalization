module

public import CohesiveK.OrderedCones

/-!
# The ordinary Grothendieck group of the homotopy category

Start with the free abelian group on isomorphism classes of H⁰. Impose
[F] = [E] + [Cone(u)] for every arrow u : E ⟶ F. The comparison with
the rotated presentation is the identity on object classes in both directions.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open CategoryTheory Function
open Cubic.Twist (Complexes ComplexK₀ complexClass)

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w} {A : Positive k ι J}
  {E F C : Bounded A}

def hoRelations (A : Positive k ι J) : Relations (HoObj A) where
  sequence := Ordered
  null _ := False

/-- K₀ with generators the isomorphism classes of H⁰ and ordinary cone relations. -/
abbrev HoK₀ (A : Positive k ι J) := (hoRelations A).K₀

abbrev hoClass (E : Bounded A) : HoK₀ A := (hoRelations A).cls E.objClass

theorem hoClass_iso (e : E ≅ F) : E.hoClass = F.hoClass :=
  congrArg (hoRelations A).cls (objClass_eq_iff.mpr ⟨e⟩)

theorem hoClass_cone (u : E ⟶ F) :
    F.hoClass = E.hoClass + (hoRelations A).cls (coneClass u) :=
  (hoRelations A).additivity ⟨E, F, u, rfl, rfl, rfl⟩

theorem ConeOf.add {u : E ⟶ F} (h : ConeOf u C) : F.hoClass = E.hoClass + C.hoClass := by
  rw [hoClass_cone u, h.coneClass_eq]

theorem Triangle.ho_add (t : Triangle E F C) :
    F.hoClass = E.hoClass + C.hoClass :=
  (hoRelations A).additivity (ordered_iff.mpr t)

/-- It suffices to compare maps on the classes of actual objects. -/
theorem ho_hom_ext {L : Type*} [AddCommGroup L] {f g : HoK₀ A →+ L}
    (h : ∀ E : Bounded A, f E.hoClass = g E.hoClass) : f = g := by
  apply (hoRelations A).hom_ext
  intro x
  induction x using Quotient.inductionOn with
  | _ E => exact h E

/-- The universal property with just isomorphism invariance and ordered cone additivity. -/
theorem ho_universal {L : Type*} [AddCommGroup L] (value : Bounded A → L)
    (iso : ∀ {X Y : Bounded A}, (X ≅ Y) → value X = value Y)
    (add : ∀ {X Y Z : Bounded A} {u : X ⟶ Y}, ConeOf u Z → value Y = value X + value Z) :
    ∃! f : HoK₀ A →+ L, ∀ X : Bounded A, f X.hoClass = value X := by
  let v : HoObj A → L := Quotient.lift value fun _ _ ⟨e⟩ ↦ iso e
  have hv : ∀ x y z, Ordered x y z → v y = v x + v z := by
    rintro _ _ _ ⟨X, Y, u, rfl, rfl, rfl⟩
    exact add (cone_exists u).choose_spec
  let f := (hoRelations A).descend v hv (fun _ h ↦ False.elim h)
  have e (X : Bounded A) : f X.hoClass = value X :=
    (hoRelations A).descend_cls v hv _ X.objClass
  exact ⟨f, e, fun _ h ↦ ho_hom_ext fun X ↦ (h X).trans (e X).symm⟩

variable (A)

def toHo : TriangleK₀ A →+ HoK₀ A :=
  (triangleRelations A).descend hoClass (fun _ _ _ h ↦ Triangle.ho_add h)
    (fun _ h ↦ False.elim h)

theorem toHo_cls (E : Bounded A) : toHo A E.triangleClass = E.hoClass :=
  (triangleRelations A).descend_cls _ _ _ _

theorem fromHo_exists :
    ∃! f : HoK₀ A →+ TriangleK₀ A, ∀ E : Bounded A, f E.hoClass = E.triangleClass :=
  ho_universal triangleClass
    (fun e ↦ (homotopyEquiv_iff_iso.mpr ⟨e⟩).triangleClass_eq) (fun c ↦ c.triangle.add)

def fromHo : HoK₀ A →+ TriangleK₀ A := (fromHo_exists A).exists.choose

theorem fromHo_cls (E : Bounded A) : fromHo A E.hoClass = E.triangleClass :=
  (fromHo_exists A).exists.choose_spec E

/-- The two triangle orderings give canonically isomorphic groups, independently
of the dimension of the space of one-forms. -/
def hoEquiv : TriangleK₀ A ≃+ HoK₀ A :=
  (toHo A).toAddEquiv (fromHo A)
    (by
      apply (triangleRelations A).hom_ext
      intro E
      change fromHo A (toHo A E.triangleClass) = _
      rw [toHo_cls, fromHo_cls]
      rfl)
    (by
      apply ho_hom_ext
      intro E
      change toHo A (fromHo A E.hoClass) = _
      rw [fromHo_cls, toHo_cls]
      rfl)

theorem hoEquiv_cls (E : Bounded A) : hoEquiv A E.triangleClass = E.hoClass := toHo_cls A E

/-- Extension of a coefficient complex along the unit. -/
def hoUnit : ComplexK₀ k →+ HoK₀ A := (toHo A).comp (unit A)

theorem hoUnit_cls (Z : Complexes k) :
    hoUnit A (complexClass Z) = (bare A Z).hoClass := by
  rw [hoUnit, AddMonoidHom.comp_apply, unit_cls, toHo_cls]

variable [Fintype ι]

/-- Reduction to the coefficient complex. -/
def hoAugmentation : HoK₀ A →+ ComplexK₀ k := (augmentation A).comp (fromHo A)

theorem hoAugmentation_cls (E : Bounded A) :
    hoAugmentation A E.hoClass = complexClass E.C := by
  rw [hoAugmentation, AddMonoidHom.comp_apply, fromHo_cls, augmentation_cls]

/-- The signed cohomology formula on categorical isomorphism classes. -/
theorem ho_euler (E : Bounded A) :
    E.hoClass = ∑ᶠ n, signed n (stalk 0 (E.flatCohomology n)).hoClass := by
  rw [← hoEquiv_cls, triangle_euler, AddEquiv.map_finsum]
  apply finsum_congr
  intro i
  rw [← hoEquiv_cls]
  exact signed_map (hoEquiv A).toAddMonoidHom i _

end CohesiveK.Bounded
