module

public import GlobalResolutions.ScalarFamilyDifferential

@[expose] public section

/-!
# Simplex maps on jointly smooth families

The map on slices restricts to the joint image. Pullbacks include
degeneracies, with the usual contravariant composition rule.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    {p q r : ℕ} {U : Forms E ℝ p} (σ : SimplexMap p q)

theorem pull_mem_subalgebra (a : Space P p) :
    (fun x : P => (ScalarSlice.pullback σ x.val).hom (atParam x p a)) ∈ subalgebra P q := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  exact ⟨σ.pull U, hu.pullSimplex σ, funext fun x =>
    (ScalarSlice.pullback_ofForm σ (hu.slice x.property)).symm⟩

def pullback (P : Set E) : Balanced.ScalarMap (ringGrade P p) (ringGrade P q) where
  hom := (AlgHom.pi fun x : P =>
    (ScalarSlice.pullback σ x.val).hom.comp (atParam x p)).codRestrict
      (subalgebra P q) (pull_mem_subalgebra σ)
  preserves ha x := (ScalarSlice.pullback σ x.val).preserves (ha x)

theorem slice_pullback (x : P) (a : Space P p) :
    (slice x q).hom ((pullback σ P).hom a) =
      (ScalarSlice.pullback σ x.val).hom ((slice x p).hom a) := rfl

theorem pullback_ofForm (hu : SmoothForms P U) :
    (pullback σ P).hom (ofForm hu) = ofForm (hu.pullSimplex σ) :=
  ext fun x => ScalarSlice.pullback_ofForm σ (hu.slice x.property)

theorem pullback_commutes (P : Set E) :
    (pullback σ P).Commutes (dg P p) (dg P q) :=
  fun a => ext fun x => ScalarSlice.pullback_commutes σ x.val (atParam x p a)

theorem pullback_top (a : Space P p) : (pullback (Face.top p) P).hom a = a :=
  ext fun x => ScalarSlice.pullback_top (atParam x p a)

theorem pullback_comp (τ : SimplexMap q r) (a : Space P p) :
    (pullback (σ.comp τ) P).hom a = (pullback τ P).hom ((pullback σ P).hom a) :=
  ext fun x => ScalarSlice.pullback_comp σ τ (atParam x p a)

end GlobalResolutions.Kernel.Bar.ScalarFamily
