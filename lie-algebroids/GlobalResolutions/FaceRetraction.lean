module

public import GlobalResolutions.NerveFaces

@[expose] public section

/-!
# Retractions onto nonempty simplicial faces

The monotone retraction of a finite linear order onto a nonempty subset
gives a simplex operator fixing the corresponding face pointwise.
-/

open CategoryTheory
open scoped Simplicial

namespace GlobalResolutions.Poly

theorem face_retraction {n : ℕ} (S : Finset (Fin (n + 1))) (hs : S.Nonempty) :
    ∃ r : ⦋n⦌ ⟶ ⦋n⦌, (∀ i, r i ∈ S) ∧ (∀ i ∈ S, r i = i) := by
  obtain ⟨r, hr, hfix⟩ := Coherent.retract_exists (S : Set (Fin (n + 1))) hs.to_set
  exact ⟨SimplexCategory.mkHom r, hr, hfix⟩

theorem facet_retraction (n : ℕ) (i : Fin (n + 2)) :
    ∃ r : ⦋n + 1⦌ ⟶ ⦋n + 1⦌, (∀ j, r j ≠ i) ∧ (∀ j, j ≠ i → r j = j) := by
  have hs : (Finset.univ.erase i).Nonempty :=
    ⟨i.succAbove 0, Finset.mem_erase.mpr ⟨i.succAbove_ne 0, Finset.mem_univ _⟩⟩
  simpa using face_retraction _ hs

end GlobalResolutions.Poly
