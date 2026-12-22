module

public import GlobalResolutions.Convolution

@[expose] public section

open CategoryTheory
open scoped Simplicial

namespace GlobalResolutions.Raw.Cochain

/-- Evaluate a finite sum of cochains at a fixed simplex. -/
theorem sum_val {X : SSet} {A ι : Type*} [Ring A] [Fintype ι]
    (F : ι → Cochain X A) (p : ℕ) (σ : X _⦋p⦌) :
    (∑ i, F i).val p σ = ∑ i, (F i).val p σ := by
  let ev : Cochain X A →+ A :=
    { toFun := fun c => c.val p σ
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum ev F Finset.univ

end GlobalResolutions.Raw.Cochain
