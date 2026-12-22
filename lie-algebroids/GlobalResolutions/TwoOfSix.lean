module

public import Mathlib.Algebra.Homology.Homotopy

@[expose] public section

/-!
# Homotopy equivalences in the pullback argument

The two chosen homotopies in Theorem 8.3 need no compatibility.
We work with chain maps themselves and then apply any additive functor,
as in Corollary 8.4.
-/

open CategoryTheory HomologicalComplex

namespace GlobalResolutions

universe u v w

variable {V : Type u} [Category.{v} V] [Preadditive V] {ι : Type w}
  {c : ComplexShape ι} {A B C D : HomologicalComplex V c}

/-- Two-out-of-six for chain homotopy equivalences. -/
theorem two_of_six (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (hfg : homotopyEquivalences V c (f ≫ g)) (hgh : homotopyEquivalences V c (g ≫ h)) :
    homotopyEquivalences V c f ∧ homotopyEquivalences V c g ∧ homotopyEquivalences V c h := by
  have middle : homotopyEquivalences V c g := by
    obtain ⟨e, he⟩ := hfg
    obtain ⟨d, hd⟩ := hgh
    let r := e.inv ≫ f
    let l := h ≫ d.inv
    have hr : Homotopy (r ≫ g) (𝟙 C) := by
      simpa only [r, Category.assoc, he] using e.homotopyInvHomId
    have hl : Homotopy (g ≫ l) (𝟙 B) := by
      simpa only [l, hd, Category.assoc] using d.homotopyHomInvId
    have hrl : Homotopy r l :=
      (hl.compLeftId r).symm.trans (by simpa only [Category.assoc] using hr.compRightId l)
    exact ⟨⟨g, r, (hrl.compLeft g).trans hl, hr⟩, rfl⟩
  exact ⟨(homotopyEquivalences V c).of_postcomp f g middle hfg, middle,
    (homotopyEquivalences V c).of_precomp g h middle hgh⟩

/-- A degreewise additive operation such as sheafification followed by
global sections preserves the conclusion on the first arrow. -/
theorem map_first_of_two_of_six {W : Type*} [Category* W] [Preadditive W]
    (L : V ⥤ W) [L.Additive] (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (hfg : homotopyEquivalences V c (f ≫ g)) (hgh : homotopyEquivalences V c (g ≫ h)) :
    homotopyEquivalences W c ((L.mapHomologicalComplex c).map f) :=
  L.homotopyEquivalences_mapHomologicalComplex_map f (two_of_six f g h hfg hgh).1

end GlobalResolutions
