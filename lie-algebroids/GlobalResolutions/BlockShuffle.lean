module

public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# Two increasing blocks of arguments

A shuffle assigns labels to the rows of an ordered wedge. Permuting
the arguments internally in either row gives the permutations counted
by the full alternation.
-/

namespace GlobalResolutions.Kernel.Bar

/-- A permutation that preserves order within each of two consecutive blocks. -/
abbrev BlockShuffle (a b : ℕ) :=
  {σ : Equiv.Perm (Fin (a + b)) //
    StrictMono (fun i : Fin a => σ (Fin.castAdd b i)) ∧
    StrictMono (fun j : Fin b => σ (Fin.natAdd a j))}

namespace BlockShuffle

variable {a b : ℕ}

/-- The labels of the first row in increasing order. -/
def first (s : BlockShuffle a b) (i : Fin a) : Fin (a + b) := s.val (Fin.castAdd b i)

/-- The labels of the second row in increasing order. -/
def second (s : BlockShuffle a b) (j : Fin b) : Fin (a + b) := s.val (Fin.natAdd a j)

/-- Each label in the second row contributes once for every larger first-row label. -/
def inversions (s : BlockShuffle a b) : ℕ :=
  ∑ i : Fin a, ∑ j : Fin b, if s.second j < s.first i then 1 else 0

/-- First permute the arguments within each row, then apply the shuffle. -/
def reorder (s : BlockShuffle a b) (u : Equiv.Perm (Fin a)) (v : Equiv.Perm (Fin b)) :
    Equiv.Perm (Fin (a + b)) :=
  s.val * finSumFinEquiv.permCongr (Equiv.sumCongr u v)

variable (s : BlockShuffle a b) (u : Equiv.Perm (Fin a)) (v : Equiv.Perm (Fin b))

@[simp] theorem reorder_castAdd (i : Fin a) :
    s.reorder u v (Fin.castAdd b i) = s.first (u i) := by
  simp [reorder, first]

@[simp] theorem reorder_natAdd (j : Fin b) :
    s.reorder u v (Fin.natAdd a j) = s.second (v j) := by
  simp [reorder, second]

theorem sign_reorder :
    Equiv.Perm.sign (s.reorder u v) =
      Equiv.Perm.sign s.val * (Equiv.Perm.sign u * Equiv.Perm.sign v) := by
  rw [reorder, map_mul, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

end BlockShuffle

end GlobalResolutions.Kernel.Bar
