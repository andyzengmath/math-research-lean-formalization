module

public import GlobalResolutions.BlockShuffle
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Factoring a permutation into a shuffle and two row permutations

Sort each row of labels. Its sorting permutation is unique since
the labels of a permutation are distinct, even when one row is empty.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.BlockShuffle

variable {a b k : ℕ}

/-- An injective tuple has a unique permutation putting its entries in increasing order. -/
theorem existsUnique_sort {α : Type*} [LinearOrder α] {f : Fin k → α}
    (hf : Function.Injective f) :
    ∃! p : Equiv.Perm (Fin k), StrictMono (f ∘ p) := by
  have h := Tuple.monotone_sort f
  refine ⟨Tuple.sort f, h.strictMono_of_injective (hf.comp (Tuple.sort f).injective), ?_⟩
  intro p hp
  exact Equiv.ext fun i => hf (congrFun (Tuple.unique_monotone hp.monotone h) i)

private theorem sorted_reorder (s : BlockShuffle a b) (u : Equiv.Perm (Fin a))
    (v : Equiv.Perm (Fin b)) :
    StrictMono ((s.reorder u v ∘ Fin.castAdd b) ∘ u.symm) ∧
      StrictMono ((s.reorder u v ∘ Fin.natAdd a) ∘ v.symm) := by
  simpa [Function.comp_def, first, second] using s.property

theorem reorder_bijective (a b : ℕ) :
    Function.Bijective (fun x : BlockShuffle a b × Equiv.Perm (Fin a) × Equiv.Perm (Fin b) =>
      x.1.reorder x.2.1 x.2.2) := by
  constructor
  · rintro ⟨s, u, v⟩ ⟨t, p, q⟩ h
    change s.reorder u v = t.reorder p q at h
    have hs := sorted_reorder s u v
    rw [h] at hs
    have ht := sorted_reorder t p q
    have hi := (t.reorder p q).injective
    have hu : u = p := Equiv.symm_bijective.1
      ((existsUnique_sort (hi.comp (Fin.castAdd_injective a b))).unique hs.1 ht.1)
    have hv : v = q := Equiv.symm_bijective.1
      ((existsUnique_sort (hi.comp (Fin.natAdd_injective b a))).unique hs.2 ht.2)
    subst p q
    exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
  · intro σ
    obtain ⟨u, hu, _⟩ := existsUnique_sort (σ.injective.comp (Fin.castAdd_injective a b))
    obtain ⟨v, hv, _⟩ := existsUnique_sort (σ.injective.comp (Fin.natAdd_injective b a))
    let s : BlockShuffle a b :=
      ⟨σ * finSumFinEquiv.permCongr (Equiv.sumCongr u v), by
        simpa [Function.comp_def] using And.intro hu hv⟩
    refine ⟨(s, u.symm, v.symm), ?_⟩
    change s.reorder u.symm v.symm = σ
    apply Equiv.ext
    intro x
    cases x using Fin.addCases with
    | left i => simp [s, first]
    | right j => simp [s, second]

/-- A permutation is uniquely a pair of internal permutations followed by a shuffle. -/
def reorderEquiv (a b : ℕ) :
    (BlockShuffle a b × Equiv.Perm (Fin a) × Equiv.Perm (Fin b)) ≃ Equiv.Perm (Fin (a + b)) :=
  Equiv.ofBijective _ (reorder_bijective a b)

@[simp] theorem reorderEquiv_apply (s : BlockShuffle a b) (u : Equiv.Perm (Fin a))
    (v : Equiv.Perm (Fin b)) : reorderEquiv a b (s, u, v) = s.reorder u v := rfl

end GlobalResolutions.Kernel.Bar.BlockShuffle
