module

public import GlobalResolutions.BlockShuffleEquiv
public import GlobalResolutions.BlockShuffleProduct
public import GlobalResolutions.BlockShuffleSign

@[expose] public section

/-!
# The ordered wedge as a sum over increasing shuffles

The two internal signs cancel against alternation in their own rows.
The remaining summand occurs a! b! times, exactly the denominator in
the definition of the wedge. This also covers both empty rows.
-/

open scoped Classical

namespace GlobalResolutions.Kernel.Bar

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {a b p : ℕ}

/-- Each increasing shuffle contributes once, with the two values in word order. -/
theorem wedge_shuffle (f : Form E A p a) (g : Form E A p b)
    (y : E × Times p) (w : Fin (a + b) → Times p) :
    wedge f g y w =
      ∑ s : BlockShuffle a b, (-1 : ℝ) ^ s.inversions •
        (f y (fun i => w (s.first i)) * g y (fun j => w (s.second j))) := by
  rw [wedge_apply, ← Equiv.sum_comp (BlockShuffle.reorderEquiv a b),
    Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [BlockShuffle.reorderEquiv_apply, BlockShuffle.reorder_eval,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul]
  rw [inv_mul_cancel₀ (by positivity), one_smul, BlockShuffle.sign_smul]

/-- Pulling both letters back along one derivative uses the same shuffle,
even when the derivative has a kernel. -/
theorem wedge_shuffle_pullback {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Form E A p a) (g : Form E A p b) (y : E × Times p)
    (L : V →L[ℝ] Times p) (w : Fin (a + b) → V) :
    (wedge f g y).compContinuousLinearMap L w =
      ∑ s : BlockShuffle a b, (-1 : ℝ) ^ s.inversions •
        ((f y).compContinuousLinearMap L (fun i => w (s.first i)) *
          (g y).compContinuousLinearMap L (fun j => w (s.second j))) :=
  wedge_shuffle f g y (L ∘ w)

end GlobalResolutions.Kernel.Bar
