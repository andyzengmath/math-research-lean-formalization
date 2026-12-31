module

public import GlobalResolutions.CEBracketInputs
public import GlobalResolutions.CEUnshufflePerm
public import GlobalResolutions.CEPermutation
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

/-!
# The antisymmetric Jacobi expression of Section 2
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable (l : List (⨁ i, G i) → ⨁ i, G i)

/-- A first block of size k and a second of size n−k give inner
arity k and outer arity n−k+1. The Koszul sign uses the original degrees. -/
def jacobiTerm {n : ℕ} (w : Fin n → Σ i, G i)
    (k : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) : ⨁ i, G i :=
  let left := ((List.ofFn σ).take k.val).map w
  let right := ((List.ofFn σ).drop k.val).map w
  (koszul ((k.val : ℤ) * (n - k.val : ℕ)) * (σ.sign : ℤ) *
    koszul (inversionWeight (fun i => ((w i).1 : ℤ)) σ)) •
      l (l (slotInputs G left) :: slotInputs G right)

/-- Sum over positive inner arities and all order-preserving pairs of blocks. -/
def jacobiator {n : ℕ} (w : Fin n → Σ i, G i) : ⨁ i, G i :=
  ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun k => 0 < k.val),
    ∑ σ ∈ Finset.univ.filter (IsUnshuffle k), jacobiTerm G l w k σ

/-- The Jacobi identities start in arity two. The square of the unary
differential is a separate condition on the complex. -/
def JacobiIdentities : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ w : Fin n → Σ i, G i, jacobiator G l w = 0

end GlobalResolutions.Kernel.CE
