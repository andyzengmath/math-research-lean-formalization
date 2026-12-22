module

public import GlobalResolutions.AssignedProduct
public import GlobalResolutions.KernelSigns

@[expose] public section

/-!
# The top-degree coefficient in the Chen integral

Write the product of the pulled-back alternating forms in the ordered
basis by its shuffle formula. For each word only a sum over permutations
of the d cube directions survives. Its sign is still computed on the
full ordered basis, independently of the enumeration of the cube slots.
-/

open MeasureTheory
open scoped Classical

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle

variable {I E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {r : I → ℕ} {N d : ℕ}
    (f : ∀ i, Coefficient E A d (r i)) (l : Fin N → I)

/-- The coefficient of the oriented volume form in the wedge of the
joint pullbacks, with an additional sign exponent b. -/
def topValue (b : ℕ) (x : E) (t : Times N × Times d) : A :=
  ∑ e : Assignment (r ∘ l) d, if Increasing e then
    (-1 : ℝ) ^ (b + inversions e) • blockProduct f l e x t else 0

/-- Simultaneous reduction for all external parameters. Each permutation
contributes an ordered product of coefficient evaluations at the sampled jets. -/
theorem topValue_ae (a : (Σ i, Fin (r (l i))) ≃ Fin d) (b : ℕ) :
    ∀ᵐ t ∂measure N d, ∀ x, topValue f l b x t =
      ∑ σ : Equiv.Perm (Fin d), signMap A (weight b (attach a σ))
        (orderedProduct (fun i y =>
          sampleCoefficient f (label l a σ i) (y, (pathSamples d).atSlot i t)) x) := by
  filter_upwards [ae_slotPath N d, ae_slotPath_time N d] with t ht ht'
  intro x
  let φ := fun e : Assignment (r ∘ l) d => signMap A (weight b e) (blockProduct f l e x t)
  have support (e) (hne : φ e ≠ 0) : Increasing e ∧ Supports e := by
    constructor
    · by_contra h
      exact hne (by simp [φ, weight, h, signMap])
    · apply supports_of_ne_zero f l (fun i => (ht' i).2) e x
      intro he
      exact hne (by simp [φ, he])
  calc
    _ = ∑ e, φ e := by simp only [topValue, φ, signMap_weight]
    _ = ∑ σ, φ (attach a σ) := sum_attach a φ support
    _ = _ := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      exact congrArg (signMap A (weight b (attach a σ)))
        (blockProduct_attach f l a σ (fun i => (ht i).2.2) x)

end GlobalResolutions.Kernel.TimeShuffle
