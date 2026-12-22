module

public import CohesiveK.FreeFrame
public import CohesiveK.DgRepresentable

/-!
# Morita equivalence of finite free twists and cohesive modules

Proposition 2.3 of *Topological K-theory of cohesive modules* in finite
homogeneous coordinates. Import `CohesiveK.Morita` for the following results.

* `Dga.twistedCover` realizes every cohesive module as a strict dg summand
  of an object of the full dg category of finite free twists.
* `Dga.morita` proves that restriction induces an equivalence of the
  derived categories of right dg modules. `Dga.moritaEquivalence` packages it.
* `Dga.unitRepresentable` identifies the image of the representable of
  the rank-one free module with differential d under this equivalence.

The derived category here inverts objectwise quasi-isomorphisms of unbounded
cochain complexes. The compact comparison with the derived category of the
second kind and the application of topological K-theory are further steps.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga

open CategoryTheory Presheaf

universe w u v

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A] (B : Dga k A)

/-- All finite free twists, in the regular coefficient frames of the inclusion. -/
abbrev twists : B.Twisted → Space B := B.cohesive ∘ B.inclusion

/-- First split into the curvature-corrected double, then identify this
free twist with its regular coefficient frame. -/
def twistedCover : Cover B.cohesive B.inclusion where
  pick E := E.connection.twisted.object
  split E := (E.connection.retraction.toSplit E.connection.twisted).trans
    E.connection.twisted.object.asSummand

/-- In this situation even ordinary restriction on right dg modules
is an equivalence of categories. -/
theorem restriction_equivalence :
    (restriction.{w} B.cohesive B.inclusion).IsEquivalence :=
  B.twistedCover.equivalence

/-- Proposition 2.3. The restriction along the inclusion of finite free
twists into cohesive modules induces an equivalence of derived categories. -/
theorem morita : (derivedRestriction.{w} B.cohesive B.inclusion).IsEquivalence :=
  B.twistedCover.derived_equivalence

def moritaEquivalence :
    Derived.{w} B.cohesive ≌ Derived.{w} B.twists := by
  have := morita.{w} B
  exact (derivedRestriction B.cohesive B.inclusion).asEquivalence

theorem unit_d (x : Unit → A) (i : Unit) : (Twisted.unit B).D x i = B.d (x i) := by
  change (-1 : k) ^ (0 : ℤ) • B.d (x i) + 0 = _
  rw [zpow_zero, one_smul, add_zero]

/-- The rank-one representable is carried to the corresponding twisted
representable by this specific derived equivalence. -/
def unitRepresentable :
    B.moritaEquivalence.functor.obj
        ((weak B.cohesive).Q.obj (representable B.cohesive (B.twists (Twisted.unit B)))) ≅
      (weak B.twists).Q.obj
        (representable B.twists (B.twists (Twisted.unit B))) :=
  derivedRepresentableIso B.cohesive B.inclusion (B.twists (Twisted.unit B))

end CohesiveK.Dga
