module

public import GlobalResolutions.TwistBlocks
public import Mathlib.Data.List.OfFn

@[expose] public section

/-!
# Reading insertion counts from a word

A list of structure and morphism flags with k morphisms is equivalent
to the k + 1 insertion counts of Section 9. This permits cutting and
replacing subwords without a choice of coordinates for the new blocks.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

abbrev Counts (k : ℕ) := Fin (k + 1) → ℕ

/-- A true flag denotes a morphism. The count fixes the arity. -/
abbrev Shape (k : ℕ) := {l : List Bool // l.count true = k}

variable {k : ℕ}

private theorem add_structure (j : Counts k) :
    ∃ u : Counts k, blocks u = false :: blocks j := by
  cases k with
  | zero => exact ⟨fun _ => j 0 + 1, by simp [blocks, List.replicate_succ]⟩
  | succ k =>
    let u : Counts (k + 1) :=
      Fin.snoc (fun i : Fin (k + 1) => j i.castSucc) (j (Fin.last (k+1)) + 1)
    refine ⟨u, ?_⟩
    rw [blocks, blocks]
    simp [u, List.replicate_succ]

theorem exists_counts (l : List Bool) (hl : l.count true = k) :
    ∃ j : Counts k, blocks j = l := by
  induction l generalizing k with
  | nil =>
    simp only [List.count_nil] at hl
    subst k
    exact ⟨0, rfl⟩
  | cons b l ih =>
    cases b with
    | false =>
      have he : l.count true = k := by simpa using hl
      obtain ⟨j, hj⟩ := ih he
      rw [← hj]
      exact add_structure j
    | true =>
      rw [List.count_cons_self] at hl
      subst k
      obtain ⟨j, hj⟩ := ih (k := l.count true) rfl
      refine ⟨Fin.snoc j 0, ?_⟩
      rw [blocks]
      simp [hj]

def shapeEquiv (k : ℕ) : Counts k ≃ Shape k :=
  Equiv.ofBijective (fun j => ⟨blocks j, count_blocks j⟩)
    ⟨fun _ _ h => blocks_injective k (congrArg Subtype.val h), by
      intro w
      obtain ⟨j, hj⟩ := exists_counts w.val w.property
      exact ⟨j, Subtype.ext hj⟩⟩

theorem blocks_from_shape (l : List Bool) (h : l.count true = k) :
    blocks ((shapeEquiv k).symm ⟨l, h⟩) = l :=
  congrArg Subtype.val ((shapeEquiv k).apply_symm_apply ⟨l, h⟩)

end GlobalResolutions.Kernel.Bar
