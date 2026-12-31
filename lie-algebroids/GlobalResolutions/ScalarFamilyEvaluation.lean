module

public import GlobalResolutions.ScalarFamilyChange

@[expose] public section

/-!
# Evaluation at parameters and points

Every single slice extends to the constant family on the parameter domain.
Evaluation at a parameter is an isomorphism for a singleton, and a family
on the empty domain has only one possible restriction.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    {p : ℕ} {U V : Forms E ℝ p}

theorem subsingleton_empty (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ) :
    Subsingleton (Space (∅ : Set E) p) :=
  ⟨fun _ _ => ext fun x => False.elim x.property⟩

theorem slice_surjective (x : P) (p : ℕ) : Function.Surjective (slice x p).hom := by
  intro a
  obtain ⟨U, hu, rfl⟩ := ScalarSlice.exists_rep a
  have h : SmoothParameter (fun _ : E => (0 : ℝ)) P univ :=
    SmoothParameter.of_contDiff (mapsTo_univ _ _) contDiff_const
  exact ⟨ofForm (hu.freeze.changeParameter h), rfl⟩

theorem slice_bijective_singleton (x : E) (p : ℕ) :
    Function.Bijective (slice (P := {x}) ⟨x, mem_singleton x⟩ p).hom := by
  refine ⟨fun a b h => ext fun y => ?_, slice_surjective _ _⟩
  have hy : y = ⟨x, mem_singleton x⟩ := Subtype.ext y.property
  rw [hy]
  exact h

def point (x : P) (t : ordered p) :
    Balanced.ScalarMap (ringGrade P p) (Balanced.RingGrade.base ℝ) :=
  (ScalarSlice.point x.val t).comp (slice x p)

theorem point_ofForm (hu : SmoothForms P U) (x : P) (t : ordered p) :
    (point x t).hom (ofForm hu) = U 0 (x.val, t.val) ![] := rfl

theorem point_commutes (x : P) (t : ordered p) :
    (point x t).Commutes (dg P p) ScalarSlice.realD :=
  fun a => ScalarSlice.point_commutes x.val t (atParam x p a)

theorem point_pullback {q : ℕ} (σ : SimplexMap p q) (x : P) (t : ordered q) (a : Space P p) :
    (point x t).hom ((pullback σ P).hom a) =
      (point x ⟨σ.map t, σ.mapsTo_ordered t.property⟩).hom a :=
  ScalarSlice.point_pullback σ t (atParam x p a)

theorem point_change {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set F} {g : F → E} (hg : SmoothParameter g Q P)
    (y : Q) (t : ordered p) (a : Space P p) :
    (point y t).hom ((change hg p).hom a) =
      (point ⟨g y, hg.maps y.property⟩ t).hom a := rfl

theorem ext_dimension_zero {a b : Space P 0} (t : ordered 0)
    (h : ∀ x : P, (point x t).hom a = (point x t).hom b) : a = b :=
  ext fun x => (ScalarSlice.point_bijective x.val t).1 (h x)

end GlobalResolutions.Kernel.Bar.ScalarFamily
