module

public import GlobalResolutions.BarWedge
public import GlobalResolutions.BlockShuffleSign

@[expose] public section

/-!
# Interchange of two scalar forms

Swapping blocks preserves their internal orders and reverses all cross
pairs. The permutation sum for the wedge therefore gains one sign for
each pair, including the cases with an empty block.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarSlice

variable {E : Type*} {p a b : ℕ}

private def flipBlocks (a b : ℕ) : BlockShuffle a b := by
  refine ⟨finAddFlip.trans (finCongr (Nat.add_comm b a)), ?_, ?_⟩
  · intro i j hij
    simp only [Equiv.trans_apply, finAddFlip_apply_castAdd, finCongr_apply,
      Fin.cast_lt_cast, Fin.natAdd_lt_natAdd_iff]
    exact hij
  · intro i j hij
    simp only [Equiv.trans_apply, finAddFlip_apply_natAdd, finCongr_apply, Fin.cast_lt_cast]
    exact hij

private theorem inversions_flipBlocks (a b : ℕ) :
    (flipBlocks a b).inversions = a * b := by
  have cross (i : Fin a) (j : Fin b) : (flipBlocks a b).second j < (flipBlocks a b).first i := by
    simp only [BlockShuffle.second, BlockShuffle.first, flipBlocks, Equiv.trans_apply,
      finAddFlip_apply_natAdd, finAddFlip_apply_castAdd, finCongr_apply, Fin.cast_lt_cast]
    exact Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)
  simp [BlockShuffle.inversions, cross]

/-- Interchanging scalar forms of degrees a and b contributes the Koszul sign. -/
theorem wedge_comm (f : Form E ℝ p a) (g : Form E ℝ p b)
    (y : E × Times p) (v : Fin (a + b) → Times p) :
    wedge f g y v = (-1 : ℝ) ^ (a * b) •
      wedge g f y (fun i => v (Fin.cast (Nat.add_comm b a) i)) := by
  let e := finCongr (Nat.add_comm b a)
  let swap := e.permCongr.trans (Equiv.mulRight (flipBlocks a b).val)
  rw [wedge_apply, wedge_apply, ← Equiv.sum_comp swap,
    mul_comm (a.factorial : ℝ), smul_comm ((-1 : ℝ) ^ (a * b))]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [show swap σ = e.permCongr σ * (flipBlocks a b).val from rfl,
    map_mul, Equiv.Perm.sign_permCongr, mul_comm (Equiv.Perm.sign σ),
    mul_smul, BlockShuffle.sign_smul, inversions_flipBlocks]
  simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, flipBlocks, Equiv.trans_apply,
    finAddFlip_apply_castAdd, finAddFlip_apply_natAdd, e, Equiv.symm_apply_apply]
  simp only [finCongr_apply]
  rw [mul_comm (f y _)]

end GlobalResolutions.Kernel.Bar.ScalarSlice
