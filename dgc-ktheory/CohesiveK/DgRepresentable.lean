module

public import CohesiveK.DgLocalization

/-!
# Representable right dg modules

The action on the Hom complex is graded precomposition. The identification
of the two restrictions consequently applies to the actual representables
before and after localization.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga

open CategoryTheory

universe u v a b

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A} {I : Type a} {J : Type b}

namespace Space

/-- The cochain complex of all graded right-linear maps. -/
abbrev complex (X Y : Space B) : CochainComplex (ModuleCat.{v} k) ℤ :=
  CochainComplex.of (fun n ↦ ModuleCat.of k (X.hom Y 0 n))
    (fun n ↦ ModuleCat.ofHom (differential X Y 0 n)) fun _ ↦
      ModuleCat.hom_ext (LinearMap.ext delta_squared)

theorem complex_d {X Y : Space B} {n : ℤ} (f : X.hom Y 0 n) :
    (X.complex Y).d n (n + 1) f = delta f := by
  simp only [complex, CochainComplex.of, CochainComplex.of_d]
  rfl

end Space

namespace Presheaf

variable (C : I → Space B) (ι : J → I) (T : Space B)

/-- The right dg module Hom(−, T) restricted to C. -/
def representable : Presheaf.{v} C where
  value X := (C X).complex T
  act {X Y i j} := Space.composition (C X) (C Y) T 0 i j
  unit _ _ g := Space.ident_comp g
  assoc _ _ _ := rfl
  leibniz {X Y i j} f g := by
    change ((C X).complex T).d j (j + 1) (Space.comp f g) =
      Space.comp (Space.next f) (((C Y).complex T).d i (i + 1) g) +
        (-1 : k) ^ i • Space.comp (Space.delta f) g
    rw [Space.complex_d, Space.complex_d, Space.delta_comp, sub_zero]

theorem restrict_representable :
    (restriction C ι).obj (representable C T) = representable (C ∘ ι) T := rfl

/-- The same comparison after inverting objectwise quasi-isomorphisms. -/
def derivedRepresentableIso :
    (derivedRestriction C ι).obj ((weak C).Q.obj (representable C T)) ≅
      (weak (C ∘ ι)).Q.obj (representable (C ∘ ι) T) :=
  ((restrictionIso C ι).app (representable C T)).symm

end Presheaf

end CohesiveK.Dga
