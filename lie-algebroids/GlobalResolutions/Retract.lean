module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Retract

@[expose] public section

/-!
# Restricting homotopy equivalences to summands

An arrow retract inherits a homotopy inverse by composing the ambient inverse
with the target inclusion and the source projection. For complexes of abelian
groups the fixed elements of commuting idempotents supply such a retract.
-/

open CategoryTheory HomologicalComplex

noncomputable section

namespace GlobalResolutions.Retract

universe u v w

variable {ι : Type w} {c : ComplexShape ι}

section General

variable {V : Type u} [Category.{v} V] [Preadditive V]
  {P Q P' Q' : HomologicalComplex V c} {f : P ⟶ Q} {g : P' ⟶ Q'}

/-- Transfer the inverse and both homotopies along the two commuting squares.
The projections land the transported inverse in the chosen summand. -/
def retractHomotopyEquiv (e : HomotopyEquiv P' Q') (r : RetractArrow f e.hom) :
    HomotopyEquiv P Q where
  hom := f
  inv := r.i.right ≫ e.inv ≫ r.r.left
  homotopyHomInvId := by
    rw [← Category.assoc, ← r.i_w]
    simpa only [Category.assoc, r.retract_left] using
      (e.homotopyHomInvId.compLeftId r.i.left).compRight r.r.left
  homotopyInvHomId := by
    rw [Category.assoc, Category.assoc, r.r_w]
    simpa only [Category.assoc, r.retract_right] using
      (e.homotopyInvHomId.compLeftId r.i.right).compRight r.r.right

theorem homotopyEquivalence_of_retract (r : RetractArrow f g)
    (hg : homotopyEquivalences V c g) : homotopyEquivalences V c f := by
  obtain ⟨e, rfl⟩ := hg
  exact ⟨retractHomotopyEquiv e r, rfl⟩

end General

section Fixed

variable {A B : AddCommGrpCat.{u}}

/-- The subgroup on which the given endomorphism acts as the identity. -/
def fixedSubgroup (e : A ⟶ A) : AddSubgroup A :=
  e.hom.eqLocus (AddMonoidHom.id A)

@[simp] theorem mem_fixedSubgroup (e : A ⟶ A) (x : A) :
    x ∈ fixedSubgroup e ↔ e x = x := Iff.rfl

def onFixed (f : A ⟶ B) (e : A ⟶ A) (d : B ⟶ B) (comm : e ≫ f = f ≫ d) :
    AddCommGrpCat.of (fixedSubgroup e) ⟶ AddCommGrpCat.of (fixedSubgroup d) :=
  AddCommGrpCat.ofHom ((f.hom.comp (fixedSubgroup e).subtype).codRestrict (fixedSubgroup d) <| by
    intro x
    have h := ConcreteCategory.congr_hom (C := AddCommGrpCat) comm x.val
    exact h.symm.trans (congrArg (fun y => f y) x.property))

variable {P Q : HomologicalComplex AddCommGrpCat.{u} c}
  (f : P ⟶ Q) (e : P ⟶ P) (d : Q ⟶ Q) (comm : e ≫ f = f ≫ d)

/-- Check the projector equation on the elements in each degree. -/
theorem idempotent_of_apply (h : ∀ i (x : P.X i), e.f i (e.f i x) = e.f i x) :
    e ≫ e = e := by
  apply HomologicalComplex.Hom.ext
  exact funext fun i => AddCommGrpCat.ext (h i)

theorem comm_of_apply (h : ∀ i (x : P.X i), f.f i (e.f i x) = d.f i (f.f i x)) :
    e ≫ f = f ≫ d := by
  apply HomologicalComplex.Hom.ext
  exact funext fun i => AddCommGrpCat.ext (h i)

/-- Fixed elements with the ambient differential. -/
def fixedComplex : HomologicalComplex AddCommGrpCat.{u} c where
  X i := AddCommGrpCat.of (fixedSubgroup (e.f i))
  d i j := onFixed (P.d i j) (e.f i) (e.f j) (e.comm i j)
  shape i j h := by
    apply AddCommGrpCat.ext
    intro x
    exact Subtype.ext (ConcreteCategory.congr_hom (C := AddCommGrpCat) (P.shape i j h) x.val)
  d_comp_d' i j k _ _ := by
    apply AddCommGrpCat.ext
    intro x
    exact Subtype.ext (ConcreteCategory.congr_hom (C := AddCommGrpCat) (P.d_comp_d i j k) x.val)

@[simp] theorem fixed_eq (i : ι) (x : (fixedComplex e).X i) : e.f i x.val = x.val :=
  x.property

@[simp] theorem fixedComplex_d_apply (i j : ι) (x : (fixedComplex e).X i) :
    ((fixedComplex e).d i j x).val = P.d i j x.val := rfl

/-- Restrict a commuting map to the two fixed subcomplexes. -/
def fixedMap : fixedComplex e ⟶ fixedComplex d where
  f i := onFixed (f.f i) (e.f i) (d.f i) (congr_hom comm i)
  comm' i j _ := by
    apply AddCommGrpCat.ext
    intro x
    exact Subtype.ext (ConcreteCategory.congr_hom (C := AddCommGrpCat) (f.comm i j) x.val)

@[simp] theorem fixedMap_apply (i : ι) (x : (fixedComplex e).X i) :
    ((fixedMap f e d comm).f i x).val = f.f i x.val := rfl

/-- Include the fixed subgroup in each degree. -/
def fixedInclusion : fixedComplex e ⟶ P where
  f i := AddCommGrpCat.ofHom (fixedSubgroup (e.f i)).subtype
  comm' _ _ _ := AddCommGrpCat.ext fun _ => rfl

@[simp] theorem fixedInclusion_apply (i : ι) (x : (fixedComplex e).X i) :
    (fixedInclusion e).f i x = x.val := rfl

variable (he : e ≫ e = e) (hd : d ≫ d = d)

/-- Project onto the fixed subcomplex using idempotence. -/
def fixedProjection : P ⟶ fixedComplex e where
  f i := AddCommGrpCat.ofHom ((e.f i).hom.codRestrict (fixedSubgroup (e.f i)) fun x =>
    ConcreteCategory.congr_hom (C := AddCommGrpCat) (congr_hom he i) x)
  comm' i j _ := by
    apply AddCommGrpCat.ext
    intro x
    exact Subtype.ext (ConcreteCategory.congr_hom (C := AddCommGrpCat) (e.comm i j) x)

@[simp] theorem fixedProjection_apply (i : ι) (x : P.X i) :
    ((fixedProjection e he).f i x).val = e.f i x := rfl

@[simp] theorem inclusion_projection :
    fixedInclusion e ≫ fixedProjection e he = 𝟙 (fixedComplex e) := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply AddCommGrpCat.ext
  intro x
  exact Subtype.ext x.property

@[simp] theorem projection_inclusion : fixedProjection e he ≫ fixedInclusion e = e := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact AddCommGrpCat.ext fun _ => rfl

theorem inclusion_comm :
    fixedInclusion e ≫ f = fixedMap f e d comm ≫ fixedInclusion d := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact AddCommGrpCat.ext fun _ => rfl

theorem projection_comm :
    fixedProjection e he ≫ fixedMap f e d comm = f ≫ fixedProjection d hd := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply AddCommGrpCat.ext
  intro x
  exact Subtype.ext (ConcreteCategory.congr_hom (C := AddCommGrpCat) (congr_hom comm i) x)

/-- The two inclusions and projections exhibit a retract in the arrow category. -/
def fixedRetract : RetractArrow (fixedMap f e d comm) f where
  i := Arrow.homMk (fixedInclusion e) (fixedInclusion d) (inclusion_comm f e d comm)
  r := Arrow.homMk (fixedProjection e he) (fixedProjection d hd) (projection_comm f e d comm he hd)
  retract := Arrow.hom_ext _ _ (inclusion_projection e he) (inclusion_projection d hd)

include he hd in
/-- A homotopy equivalence commuting with idempotents restricts to a homotopy
equivalence between their fixed subcomplexes. -/
theorem fixed_homotopyEquivalence (hf : homotopyEquivalences _ _ f) :
    homotopyEquivalences _ _ (fixedMap f e d comm) :=
  homotopyEquivalence_of_retract (fixedRetract f e d comm he hd) hf

end Fixed

end GlobalResolutions.Retract
