module

public import GlobalResolutions.CollisionEquiv
public import GlobalResolutions.CollisionInversions
public import GlobalResolutions.CollisionFactors
public import GlobalResolutions.WordFactors
public import GlobalResolutions.IgusaTop

@[expose] public section

/-!
# The top coefficient with two equal jets

For each merged assignment, sum over the internal shuffle. The weight
from the surrounding labels is constant in that inner sum.
-/

open scoped Classical

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N n d m : ℕ} {E A V : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem jetTop_sorted {q : Fin N → ℕ} (f : ∀ j, Coefficient E A d (q j))
    (r : ℕ) (x : E) (v : Fin N ⊕ Fin m → V) (t : Fin N → TangentJet V d) :
    jetTop f r x v t = ∑ e : SortedAssignment q m,
      shuffleWeight r e.val • (List.ofFn (jetFactors f x v t e.val)).prod :=
  sum_sortedAssignment r (fun e => (List.ofFn (jetFactors f x v t e)).prod)

/-- With a common jet in the two adjacent slots, the shuffle sum on the
face is the top coefficient of the word with one wedge in their place. -/
theorem jetTop_merge {q : Fin (n + 1) → ℕ} (f : ∀ j, Coefficient E A d (q j))
    (r : ℕ) (x : E) (i : Fin n) (v : Fin n ⊕ Fin (m + 1) → V)
    (t : Fin n → TangentJet V d) :
    jetTop f r x (v ∘ faceAxis n m) (t ∘ foldSlot i) =
      jetTop (mergedWord f i) r x v t := by
  rw [jetTop_sorted, jetTop_sorted, ← Equiv.sum_comp (refinementEquiv q m i),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  let e := fun s => (refineSorted i u s).val
  rw [← sum_refined_product f x v t i u.val e (refineSorted_spec i u), Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [refinementEquiv_apply, (refineSorted_spec i u s).weight
    (refineSorted i u s).property u.property r, mul_smul]

end GlobalResolutions.Kernel.TimeShuffle.Raw
