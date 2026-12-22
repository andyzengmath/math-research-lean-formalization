module

public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Abelian

@[expose] public section

/-!
# Anchored comparisons of projective resolutions

This is the argument on the first Taylor components in §§3 and 5.
The anchor is monic in the category of modules. There is no fiberwise
injectivity assumption and the resolved object need not be projective.
-/

open CategoryTheory ProjectiveResolution

namespace GlobalResolutions.LinearComparison

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] {F T : C}
  (ρ : F ⟶ T) (P Q : ProjectiveResolution F)

/-- The degree-zero part of the strict anchor condition. -/
def Anchored (f : P.complex ⟶ Q.complex) : Prop :=
  f.f 0 ≫ Q.π.f 0 ≫ ρ = P.π.f 0 ≫ ρ

/-- Cancellation takes place before any passage to fibers. -/
theorem anchored_iff [Mono ρ] (f : P.complex ⟶ Q.complex) :
    Anchored ρ P Q f ↔ f ≫ Q.π = P.π := by
  constructor
  · intro h
    apply HomologicalComplex.Hom.ext
    funext n
    cases n with
    | zero =>
      change f.f 0 ≫ Q.π.f 0 = P.π.f 0
      exact (cancel_mono ρ).mp (by rw [Category.assoc]; exact h)
    | succ n => simp
  · intro h
    have h₀ : f.f 0 ≫ Q.π.f 0 = P.π.f 0 := congrArg (fun g => g.f 0) h
    unfold Anchored
    rw [← Category.assoc, h₀]

/-- The identity on the resolved object has a lift over the anchor. -/
theorem lift_anchored : Anchored ρ P Q (lift (𝟙 F) P Q) := by
  unfold Anchored
  rw [← Category.assoc, lift_commutes_zero, Category.assoc]
  exact congrArg (fun a : F ⟶ T => P.π.f 0 ≫ a) (Category.id_comp ρ)

/-- The comparison is unique up to chain homotopy. -/
def homotopy [Mono ρ] (f g : P.complex ⟶ Q.complex)
    (hf : Anchored ρ P Q f) (hg : Anchored ρ P Q g) : Homotopy f g := by
  apply liftHomotopy (𝟙 F)
  · simpa using (anchored_iff ρ P Q f).mp hf
  · simpa using (anchored_iff ρ P Q g).mp hg

/-- A homotopy equivalence with the specified comparison as its actual forward map. -/
def equivalence [Mono ρ] (f : P.complex ⟶ Q.complex) (hf : Anchored ρ P Q f) :
    HomotopyEquiv P.complex Q.complex :=
  (homotopyEquiv P Q).copy (homotopy ρ P Q _ f (lift_anchored ρ P Q) hf)

/-- All anchor-preserving first components commute with both augmentations
and are quasi-isomorphisms. The reverse comparison also preserves the anchor. -/
theorem comparison [Mono ρ] (f : P.complex ⟶ Q.complex) (hf : Anchored ρ P Q f) :
    f ≫ Q.π = P.π ∧ QuasiIso f ∧
    ∃ g : Q.complex ⟶ P.complex, Anchored ρ Q P g ∧
      Nonempty (Homotopy (f ≫ g) (𝟙 _)) ∧ Nonempty (Homotopy (g ≫ f) (𝟙 _)) := by
  let e := equivalence ρ P Q f hf
  exact ⟨(anchored_iff ρ P Q f).mp hf, e.quasiIso_hom,
    e.inv, lift_anchored ρ Q P, ⟨e.homotopyHomInvId⟩, ⟨e.homotopyInvHomId⟩⟩

/-- In the category used for sections, the trivial fibration test on the
augmentation is valid in every degree, including degree zero. -/
theorem augmentation {R : Type u} [Ring R] {M : ModuleCat.{v} R}
    (X : ProjectiveResolution M) :
    QuasiIso X.π ∧ ∀ i, Function.Surjective (X.π.f i) :=
  ⟨inferInstance, fun i => (ModuleCat.epi_iff_surjective (X.π.f i)).mp inferInstance⟩

end

end GlobalResolutions.LinearComparison
