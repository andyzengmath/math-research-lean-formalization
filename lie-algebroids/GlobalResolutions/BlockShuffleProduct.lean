module

public import GlobalResolutions.BlockShuffle
public import GlobalResolutions.BarWedge

@[expose] public section

/-!
# Internal signs in a two-block shuffle

Alternating each block separately preserves the order of the two coefficient factors.
-/

namespace GlobalResolutions.Kernel.Bar.BlockShuffle

/-- Each row cancels its own permutation sign in the ordered wedge. -/
theorem reorder_eval {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {a b p : ℕ}
    (s : BlockShuffle a b) (u : Equiv.Perm (Fin a)) (v : Equiv.Perm (Fin b))
    (f : Times p [⋀^Fin a]→L[ℝ] A) (g : Times p [⋀^Fin b]→L[ℝ] A)
    (w : Fin (a + b) → Times p) :
    Equiv.Perm.sign (s.reorder u v) •
      (f (fun i => w (s.reorder u v (Fin.castAdd b i))) *
        g (fun j => w (s.reorder u v (Fin.natAdd a j)))) =
      Equiv.Perm.sign s.val • (f (fun i => w (s.first i)) * g (fun j => w (s.second j))) := by
  simp only [reorder_castAdd, reorder_natAdd]
  rw [sign_reorder, mul_smul, mul_smul, ← mul_smul_comm, ← smul_mul_assoc]
  exact congrArg (Equiv.Perm.sign s.val • ·) (congrArg₂ (· * ·)
    (f.toAlternatingMap.map_congr_perm (w ∘ s.first) u).symm
    (g.toAlternatingMap.map_congr_perm (w ∘ s.second) v).symm)

end GlobalResolutions.Kernel.Bar.BlockShuffle
