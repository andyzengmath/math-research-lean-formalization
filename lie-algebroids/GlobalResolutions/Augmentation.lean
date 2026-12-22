module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.Abelian

@[expose] public section

/-! The trivial fibration test for an augmentation in Theorem 5.2. -/

namespace GlobalResolutions

open CategoryTheory HomologicalComplex

/-- A quasi-isomorphism to a complex with zero differential is an epimorphism
in each degree. This applies to the augmentation to a degree-zero algebroid.
There is no connectivity or projectivity requirement on either complex. -/
theorem epi_of_quasiIso_to_zero_differential {V : Type*} [Category* V] [Abelian V]
    {ι : Type*} {c : ComplexShape ι} {X Y : HomologicalComplex V c}
    (p : X ⟶ Y) [QuasiIso p] (hd : ∀ i j, Y.d i j = 0) (i : ι) :
    Epi (p.f i) := by
  have : IsIso (Y.homologyπ i) := Y.isIso_homologyπ _ i rfl (hd _ _)
  have : IsIso (Y.iCycles i) := Y.isIso_iCycles i _ rfl (hd _ _)
  have : Epi (cyclesMap p i) := by
    rw [← epi_comp_iff_of_isIso _ (Y.homologyπ i), ← homologyπ_naturality]
    infer_instance
  exact epi_of_epi_fac (cyclesMap_i p i).symm

end GlobalResolutions
