module

public import GlobalResolutions.Augmentation
public import GlobalResolutions.Mapping

@[expose] public section

/-!
# Comparison over the common anchor

This module assembles the mapping-space argument of Theorem 5.2. The scope is
relative to the strict-arrow presentation: the cobar source must lift against
all degreewise epic quasi-isomorphisms and the relative cotensor must preserve
that class. The carrier and anchor of the cotensor of the resolved object are
specified by the actual linear pullback of Lemma 5.1.
-/

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

universe u v w t

namespace GlobalResolutions

variable {C : Type u} [Category.{v} C] {Q Y Z : C}
    {V : Type*} [Category* V] [Abelian V]

/-- In the unbounded strict presentation these are precisely the trivial
fibrations, tested on the underlying complexes of modules. -/
def trivialFibrations (sections : C ⥤ ChainComplex V ℤ) : MorphismProperty C :=
  fun _ _ p => QuasiIso (sections.map p) ∧ ∀ i, Epi ((sections.map p).f i)

/-- Projectivity of the resolved object is unnecessary. -/
theorem augmentation_trivial (sections : C ⥤ ChainComplex V ℤ) (p : Y ⟶ Z)
    (hp : QuasiIso (sections.map p))
    (hZ : ∀ i : ℤ, i ≠ 0 → IsZero ((sections.obj Z).X i)) :
    trivialFibrations sections p := by
  refine ⟨hp, epi_of_quasiIso_to_zero_differential (sections.map p) ?_⟩
  intro i j
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · subst i j
      exact (sections.obj Z).shape _ _ (by simp)
    · exact (hZ j hj).eq_of_tgt _ _
  · exact (hZ i hi).eq_of_src _ _

/-- Mapping spaces of a strict cotensor presentation. Here Q is the
corepresenting object, a is its map to the common augmentation target, and
p is the second resolution. The projections to the anchor determine all maps
to the cotensors of Z, even on disconnected tests. -/
theorem mapping_space [HasPullbacks C]
    (S : Frame.{u,v,w} Q) (sections : C ⥤ ChainComplex V ℤ)
    (cofibrant : LiftsAgainst Q (trivialFibrations sections))
    (relative : S.RelativePreserves (trivialFibrations sections))
    (p : Y ⟶ Z) (hp : QuasiIso (sections.map p))
    (hZ : ∀ i : ℤ, i ≠ 0 → IsZero ((sections.obj Z).X i)) (a : Q ⟶ Z)
    (U : C ⥤ Type t) [U.Faithful] {k F T : Type t} [Field k]
    [AddCommGroup F] [Module k F] [AddCommGroup T] [Module k T]
    (anchor : U ⟶ (Functor.const C).obj T)
    (ρ : F →ₗ[k] T) (hρ : Function.Injective ρ)
    (Ω : ℕ → Type t) [∀ n, AddCommGroup (Ω n)] [∀ n, Module k (Ω n)]
    (e : ∀ n, Ω n)
    (ident : ∀ n, U.obj ((S.cell n).obj Z) ≃ Cotensor.pullback ρ (e n))
    (compatible : ∀ n x,
      Cotensor.projection ρ (e n) (ident n x) = anchor.app ((S.cell n).obj Z) x) :
    (∀ (K : SSet.{w}) (f : K ⟶ S.maps.obj Y),
      f ≫ S.maps.map p = SSet.const (S.vertex a)) ∧
    SSet.KanComplex (S.maps.obj Y) ∧
    ∃ y : (S.maps.obj Y) _⦋0⦌,
      Nonempty (SSet.Homotopy (𝟙 (S.maps.obj Y)) (SSet.const y)) :=
  S.comparison cofibrant relative p (augmentation_trivial sections p hp hZ) a
    (S.unique_over_anchor U anchor ρ hρ Ω e ident compatible)

end GlobalResolutions
