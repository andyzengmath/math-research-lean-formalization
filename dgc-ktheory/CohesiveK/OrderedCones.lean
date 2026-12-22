module

public import CohesiveK.ConeMorphisms
public import CohesiveK.HomotopyCategory

/-!
# The cone of an arrow of H⁰ up to isomorphism

Every arrow admits a closed representative, and any two cones of such
representatives are isomorphic. Ordinary ordered cone triples on isomorphism
classes give exactly the rotated triples on objects up to homotopy equivalence.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open CategoryTheory

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} {E F G B C : Bounded A}

/-- All models for the mapping cone of a given morphism of the homotopy category. -/
def ConeOf (u : E ⟶ F) (C : Bounded A) : Prop :=
  ∃ (f : E.Space →ₗ[k] F.Space) (hf : Closed E F f) (t : ConeSplitting E F C),
    hf.hom = u ∧ MapCone E F C f t

theorem cone_exists (u : E ⟶ F) : ∃ C, ConeOf u C := by
  obtain ⟨f, hf, rfl⟩ := represent_hom u
  obtain ⟨C, t, c⟩ := hf.mapCone
  exact ⟨C, f, hf, t, rfl, c⟩

theorem ConeOf.iso {u : E ⟶ F} (b : ConeOf u B) (c : ConeOf u C) :
    Nonempty (B ≅ C) := by
  obtain ⟨f, hf, t, e, b⟩ := b
  obtain ⟨g, hg, s, d, c⟩ := c
  exact homotopyEquiv_iff_iso.mp (b.equiv_of_class_eq c hf hg (e.trans d.symm))

theorem ConeOf.triangle {u : E ⟶ F} (h : ConeOf u C) : Triangle E F C := by
  obtain ⟨f, hf, t, _, c⟩ := h
  exact c.triangle hf

/-- Objects modulo the categorical isomorphisms of H⁰. -/
abbrev HoObj (A : Positive k ι J) := Quotient (isIsomorphicSetoid (Bounded A))

def objClass (E : Bounded A) : HoObj A :=
  Quotient.mk (isIsomorphicSetoid (Bounded A)) E

theorem objClass_eq_iff : E.objClass = F.objClass ↔ Nonempty (E ≅ F) :=
  ⟨Quotient.exact, @Quotient.sound _ (isIsomorphicSetoid (Bounded A)) E F⟩

theorem objClass_eq : E.objClass = F.objClass ↔ HomotopyEquiv E F :=
  objClass_eq_iff.trans homotopyEquiv_iff_iso.symm

/-- The cone as an isomorphism class. -/
def coneClass (u : E ⟶ F) : HoObj A := (cone_exists u).choose.objClass

theorem ConeOf.coneClass_eq {u : E ⟶ F} (h : ConeOf u C) :
    coneClass u = C.objClass :=
  objClass_eq_iff.mpr ((cone_exists u).choose_spec.iso h)

/-- The object triples E, F, Cone(u), for every morphism u of H⁰. -/
def Ordered (x y z : HoObj A) : Prop :=
  ∃ (X Y : Bounded A) (u : X ⟶ Y), X.objClass = x ∧ Y.objClass = y ∧ coneClass u = z

theorem ordered_iff :
    Ordered E.objClass F.objClass G.objClass ↔ Triangle E F G := by
  constructor
  · rintro ⟨X, Y, u, hx, hy, hz⟩
    obtain ⟨C, hc⟩ := cone_exists u
    obtain ⟨X', Y', C', e, f, g, t⟩ := hc.triangle
    have he := hx.symm.trans (objClass_eq.mpr e)
    have hf := hy.symm.trans (objClass_eq.mpr f)
    have hg := (hz.symm.trans hc.coneClass_eq).trans (objClass_eq.mpr g)
    exact ⟨X', Y', C', objClass_eq.mp he, objClass_eq.mp hf, objClass_eq.mp hg, t⟩
  · rintro ⟨X, Y, Z, e, f, g, t⟩
    obtain ⟨p, C, s, hp, c, eq⟩ := t.exact.orderedCone
    have hc : ConeOf hp.hom C := ⟨p, hp, s, rfl, c⟩
    exact ⟨X, Y, hp.hom, (objClass_eq.mpr e).symm, (objClass_eq.mpr f).symm,
      hc.coneClass_eq.trans ((objClass_eq.mpr eq).trans (objClass_eq.mpr g).symm)⟩

end CohesiveK.Bounded
