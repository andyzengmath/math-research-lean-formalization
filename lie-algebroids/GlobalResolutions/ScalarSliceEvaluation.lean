module

public import GlobalResolutions.ScalarSliceDifferential

@[expose] public section

/-!
# Evaluation of mixed scalar forms

In the sum over pairs of ordinary degrees there is no internal coefficient
sign. The top component contributes to products with functions, and the
zero component contributes to the derivative.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarSlice

variable {E : Type*} {p : ℕ} {x : E} {U V : Forms E ℝ p}

theorem mul_sum (hu : SmoothSliceAt U x) (hv : SmoothSliceAt V x) :
    ofForm hu * ofForm hv =
      ∑ a : Fin (p + 1), ofForm ((smooth_isolate hu a.val).product hv a.val) := by
  rw [← sum_isolate hu, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact mul_ofForm _ _ ((ofForm_mem _).mp (isolate_mem hu a.val))

/-- Ordinary wedge convolution for arbitrary mixed forms. -/
theorem eval_mul (hu : SmoothSliceAt U x) (hv : SmoothSliceAt V x) (k : Fin (p + 1))
    (t : ordered p) (v : Fin k.val → Times p) :
    eval k t (ofForm hu * ofForm hv) v =
      ∑ s : {s : Fin (p + 1) × Fin (p + 1) // s.1.val + s.2.val = k.val},
        wedge (U s.val.1) (V s.val.2) (x, t.val) (fun i => v (Fin.cast s.property i)) := by
  rw [mul_sum hu hv, map_sum, sum_apply]
  simp only [eval_ofForm, product_eval]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_eq_single s.val.1]
  · simp [isolate]
  · intro a ha
    simp [isolate, show s.val.1.val ≠ a.val from fun he => ha (Fin.ext he.symm), wedge_apply]

theorem eval_mul_zero (a b : Space x p) (t : ordered p) :
    eval 0 t (a * b) ![] = eval 0 t a ![] * eval 0 t b ![] := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  obtain ⟨V, hv, rfl⟩ := exists_rep b
  rw [mul_sum hu hv, map_sum]
  erw [sum_apply]
  simp only [eval_ofForm, product_zero_apply]
  rw [Fintype.sum_eq_single 0]
  · simp [isolate]
  · intro a ha
    rw [isolate, ite_eq_right (fun he => ha (Fin.ext he.symm))]
    exact zero_mul _

theorem eval_d_zero (a : Space x p) (t : ordered p) : eval 0 t (d x p a) = 0 := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  rw [d_ofForm, eval_ofForm, differential_zero]
  rfl

theorem eval_d_succ (hu : SmoothSliceAt U x) (k : Fin p) (t : ordered p) :
    eval k.succ t (d x p (ofForm hu)) =
      extDerivWithin (fun s => U k.castSucc (x, s)) (ordered p) t.val := by
  rw [d_ofForm]
  rfl

end GlobalResolutions.Kernel.Bar.ScalarSlice
