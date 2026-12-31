module

public import GlobalResolutions.IgusaPath

@[expose] public section

/-!
# Ordered tails of the Igusa coordinates

Starting at the last coordinate, combine each shorter tail with the
preceding coordinate. The ordinary maximum recovers the Igusa path.
The same construction preserves order for a one-sided approximation.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Igusa

variable {d : ℕ}

/-- The shorter tail is the first argument of the operation. -/
def foldTail (join : ℝ → ℝ → ℝ) (y : Times (d + 1)) (i : Fin (d + 1)) : ℝ :=
  Fin.reverseInduction (motive := fun _ : Fin (d + 1) => ℝ) (y (Fin.last d))
    (fun j a => join a (y j.castSucc)) i

theorem foldTail_last (join : ℝ → ℝ → ℝ) (y : Times (d + 1)) :
    foldTail join y (Fin.last d) = y (Fin.last d) := by
  rw [foldTail, Fin.reverseInduction_last]

theorem foldTail_castSucc (join : ℝ → ℝ → ℝ) (y : Times (d + 1)) (j : Fin d) :
    foldTail join y j.castSucc = join (foldTail join y j.succ) (y j.castSucc) := by
  rw [foldTail, Fin.reverseInduction_castSucc]
  rfl

theorem foldTail_max (y : Times (d + 1)) (i : Fin (d + 1)) :
    foldTail max y i = tailMax y i := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [foldTail_last]
    exact (Finset.sup'_eq_of_forall Finset.nonempty_Ici y fun j hj =>
      congrArg y (le_antisymm (Fin.le_last j) (Finset.mem_Ici.mp hj))).symm
  | cast j ih =>
    rw [foldTail_castSucc, ih]
    apply le_antisymm
    · exact max_le
        (Finset.sup'_mono y (Finset.Ici_subset_Ici.mpr Fin.castSucc_lt_succ.le)
          Finset.nonempty_Ici)
        (Finset.le_sup' y (Finset.mem_Ici.mpr le_rfl))
    · refine Finset.sup'_le Finset.nonempty_Ici y fun k hk => ?_
      rcases (Finset.mem_Ici.mp hk).eq_or_lt with rfl | h
      · exact le_max_right _ _
      · have h' : j.succ ≤ k := h
        exact (Finset.le_sup' y (Finset.mem_Ici.mpr h')).trans (le_max_left _ _)

/-- A one-sided approximation keeps the tail coordinates in the ordered simplex. -/
theorem foldTail_mem_ordered {join : ℝ → ℝ → ℝ} (hl : ∀ a b, a ≤ join a b)
    (hu : ∀ a b, join a b ≤ max a b) {y : Times (d + 1)} (hy : y ∈ cube (d + 1)) :
    foldTail join y ∈ ordered (d + 1) := by
  constructor
  · intro i hi
    clear hi
    induction i using Fin.reverseInduction with
    | last =>
      rw [foldTail_last]
      exact hy _ (mem_univ _)
    | cast j ih =>
      rw [foldTail_castSucc]
      exact ⟨ih.1.trans (hl _ _), (hu _ _).trans (max_le ih.2 (hy _ (mem_univ _)).2)⟩
  · apply Fin.antitone_iff_succ_le.mpr
    intro j
    rw [foldTail_castSucc]
    exact hl _ _

/-- Both the input coordinates and the operation may depend on the parameter. -/
theorem foldTail_induction {α : Type*} (P : (α → ℝ) → Prop)
    (join : α → ℝ → ℝ → ℝ) (y : α → Times (d + 1))
    (hy : ∀ j, P (fun x => y x j))
    (hj : ∀ f g, P f → P g → P (fun x => join x (f x) (g x))) (i : Fin (d + 1)) :
    P (fun x => foldTail (join x) (y x) i) := by
  induction i using Fin.reverseInduction with
  | last =>
    simp only [foldTail_last]
    exact hy _
  | cast j ih =>
    simp only [foldTail_castSucc]
    exact hj _ _ ih (hy j.castSucc)

end GlobalResolutions.Kernel.Igusa
