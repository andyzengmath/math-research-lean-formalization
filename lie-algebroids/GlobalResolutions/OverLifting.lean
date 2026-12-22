module

public import GlobalResolutions.EpicPullback
public import GlobalResolutions.ProjectiveLifting
public import Mathlib.CategoryTheory.Comma.Over.Basic

@[expose] public section

/-!
# Lifting in the slice of chain complexes

An ordinary lifting problem out of `Q.left` becomes a section problem over
`Q` after pullback. The pullback inherits its anchor from `Q`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace GlobalResolutions.Relative

variable {V : Type*} [Category* V] [Abelian V] {T : ChainComplex V ℤ}

/-- Lifting against epic quasi-isomorphisms in the slice is equivalent to
the lifting property of the underlying complex, in all integer degrees. -/
theorem over_lifts_iff (Q : Over T) :
    LiftsAgainst Q (trivialFibrations (Over.forget T)) ↔
      LiftsAgainst Q.left (trivialFibrations (𝟭 (ChainComplex V ℤ))) := by
  constructor
  · intro h Y Z p hp a
    change QuasiIso p ∧ ∀ i, Epi (p.f i) at hp
    have : Epi p := epi_of_epi_f p hp.2
    have : QuasiIso p := hp.1
    obtain ⟨hf, hq⟩ := epic_pullback (IsPullback.of_hasPullback a p)
    let q : Over.mk (pullback.fst a p ≫ Q.hom) ⟶ Q := Over.homMk (pullback.fst a p) rfl
    have hq' : trivialFibrations (Over.forget T) q := by
      change QuasiIso (pullback.fst a p) ∧ ∀ i, Epi ((pullback.fst a p).f i)
      exact ⟨hq, fun i => inferInstance⟩
    obtain ⟨s, hs⟩ := h q hq' (𝟙 Q)
    have hs' : s.left ≫ pullback.fst a p = 𝟙 Q.left := congrArg Over.Hom.left hs
    refine ⟨s.left ≫ pullback.snd a p, ?_⟩
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hs', Category.id_comp]
  · intro h Y Z p hp a
    obtain ⟨b, hb⟩ := h p.left hp a.left
    have wb : b ≫ Y.hom = Q.hom := by
      rw [← Over.w p, ← Category.assoc, hb, Over.w]
    exact ⟨Over.homMk b wb, Over.OverMorphism.ext hb⟩

/-- A bounded-below, degreewise projective complex with any anchor lifts
against all epic quasi-isomorphisms over the target. -/
theorem over_lifts_of_projective (Q : Over T) {d : ℤ}
    (hQ : ∀ i, i < d → IsZero (Q.left.X i)) (hP : ∀ i, Projective (Q.left.X i)) :
    LiftsAgainst Q (trivialFibrations (Over.forget T)) :=
  (over_lifts_iff Q).mpr (ProjectiveLifting.liftsAgainst_of_projective hQ hP)

end GlobalResolutions.Relative
