module

public import GlobalResolutions.SignedWordFunction
public import GlobalResolutions.ScalarEdgeLists

@[expose] public section

/-!
# A scalar at one slot of the signed word integral

Use the position of the slot even if other factors are equal to it.
-/

open MeasureTheory

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem scale_slot (u : Fin N → A) (i : Fin N) (c : ℝ) :
    (List.ofFn fun j => (if j = i then c else 1) • u j).prod = c • (List.ofFn u).prod := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [Edge.replace_list u _ i (fun j h => by simp [h]),
      Edge.replace_list u u i (fun _ _ => rfl)]
    rw [ite_eq_left rfl, List.prod_append, List.prod_cons, smul_mul_assoc, mul_smul_comm,
      List.prod_append, List.prod_cons]

/-- A real factor at one marked slot leaves the order of multiplication intact. -/
theorem wordIntegral_smul_slot {q : Fin N → ℕ} (f : ∀ j, Coefficient E A d (q j))
    (x : E) (i : Fin N) (c : ℝ) :
    wordIntegral (fun j => (if j = i then c else 1) • f j) x = c • wordIntegral f x := by
  rw [wordIntegral, wordIntegral, smul_comm c, ← integral_smul c]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [topValue, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [smul_comm c]
  simp only [blockProduct, orderedProduct, block, Pi.smul_apply, smul_apply]
  exact congrArg (_ • ·) (scale_slot _ i c)

end GlobalResolutions.Kernel.TimeShuffle.Raw
