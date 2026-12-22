module

public import CohesiveK.SimpleBasis

/-!
# Embedding the heart group into the group of arbitrary operators

The normalized one-form operators on a coefficient space need not be flat.
We compare their integral Euler classes in the category with no relations.
A simple object stays simple on forgetting the relations, and distinct simple
classes stay distinct.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Rep

open Function Module Finsupp

universe u v

variable {k : Type u} [Field k] {ι : Type v} {P : Set (FreeAlgebra k ι)}

/-- All simultaneous operators, with no equations imposed. -/
abbrev Systems (k : Type u) [Field k] (ι : Type v) :=
  Rep (∅ : Set (FreeAlgebra k ι))

/-- A family of endomorphisms as an unconstrained representation. -/
abbrev system {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (X : ι → Module.End k V) : Systems k ι where
  V := V
  X := X
  rel _ h := h.elim

/-- Forget the relations and keep all the operators. -/
abbrev underlying (M : Rep P) : Systems k ι := system M.X

theorem ShortExact.underlying {M N L : Rep P} (e : ShortExact M N L) :
    ShortExact M.underlying N.underlying L.underlying := by
  obtain ⟨i, p, hi, hp, inj, he, surj⟩ := e
  exact ⟨i, p, hi, hp, inj, he, surj⟩

/-- The same simple class in the larger category. -/
def underlyingLabel (s : Irr P) : Irr (∅ : Set (FreeAlgebra k ι)) :=
  Quotient.lift (fun S : Simples P ↦
    label (S := S.val.underlying) S.property)
    (fun S T h ↦ (label_eq_iff (A := S.val.underlying) (B := T.val.underlying)
      S.property T.property).mpr h) s

theorem underlyingLabel_injective (P : Set (FreeAlgebra k ι)) :
    Injective (underlyingLabel (P := P)) := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ S =>
    induction y using Quotient.inductionOn with
    | _ T =>
      intro h
      apply (label_eq_iff S.property T.property).mpr
      exact (label_eq_iff (A := S.val.underlying) (B := T.val.underlying)
        S.property T.property).mp h

/-- Forgetting a set of relations on exact K₀. -/
def relax (P : Set (FreeAlgebra k ι)) : K₀ P →+ K₀ (∅ : Set (FreeAlgebra k ι)) :=
  (relations P).descend (fun M ↦ cls M.underlying)
    (fun _ _ _ h ↦ (ShortExact.underlying h).add) (fun _ h ↦ False.elim h)

@[simp] theorem relax_cls (M : Rep P) : relax P (cls M) = cls M.underlying :=
  (relations P).descend_cls _ _ _ _

theorem relax_assemble (P : Set (FreeAlgebra k ι)) :
    (relax P).comp (assemble P) = (assemble _).comp (mapDomain.addMonoidHom underlyingLabel) := by
  apply Finsupp.addHom_ext
  intro s n
  induction s using Quotient.inductionOn with
  | _ S =>
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, mapDomain.addMonoidHom_apply,
      mapDomain_single, assemble_single, assemble_single, map_zsmul]
    exact congrArg (n • ·) (relax_cls S.val)

/-- The Euler invariant can detect all heart classes integrally, in all characteristics. -/
theorem relax_injective (P : Set (FreeAlgebra k ι)) : Injective (relax P) := by
  have h : Injective ((relax P).comp (assemble P)) := by
    rw [relax_assemble]
    exact (kZeroEquiv _).symm.injective.comp (mapDomain_injective (underlyingLabel_injective P))
  intro x y hxy
  obtain ⟨a, rfl⟩ := (kZeroEquiv P).symm.surjective x
  obtain ⟨b, rfl⟩ := (kZeroEquiv P).symm.surjective y
  exact congrArg (assemble P) (h hxy)

end CohesiveK.Rep
