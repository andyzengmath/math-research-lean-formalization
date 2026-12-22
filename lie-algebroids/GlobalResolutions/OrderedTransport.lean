module

public import GlobalResolutions.BarEdgeBoundary
public import GlobalResolutions.BarEdgeInput
public import GlobalResolutions.LinearTransport

@[expose] public section

/-!
# Ordered integrals and inverse transport on an edge

After reversing time, the transport equation gives a boundary identity for
each repeated word. Multiplying the series by the endpoint transport on the
right leaves consecutive differences of absolutely summable remainders.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Edge

variable {A : Type*} [NormedRing A]

private theorem norm_eval_le (w : List (ℝ → A)) {M : ℝ}
    (hw : ∀ f ∈ w, ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ M)
    (t : Times w.length) (ht : t ∈ cube w.length) :
    ‖eval w t‖ ≤ M ^ w.length * ‖(1 : A)‖ := by
  induction w with
  | nil => simp [eval]
  | cons a w ih =>
    rw [List.length_cons, pow_succ', mul_assoc, eval_cons]
    have ha := hw a (by simp) _ (ht 0 (mem_univ _))
    exact (norm_mul_le _ _).trans (mul_le_mul ha
      (ih (fun f hf => hw f (List.mem_cons_of_mem _ hf)) _ (fun _ _ => ht _ (mem_univ _)))
      (norm_nonneg _) ((norm_nonneg _).trans ha))

variable [NormedAlgebra ℝ A]

/-- The simplex volume divides the product bound by the word factorial.
The empty word contributes the norm of the unit. -/
theorem norm_integral_le (w : List (ℝ → A)) {M : ℝ}
    (hw : ∀ f ∈ w, ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ M) :
    ‖integral w‖ ≤ M ^ w.length / w.length.factorial * ‖(1 : A)‖ := by
  have hv : volume (ordered w.length) < ⊤ := by
    rw [ordered_volume, ENNReal.inv_lt_top]
    exact_mod_cast Nat.factorial_pos w.length
  have h := norm_setIntegral_le_of_norm_le_const_ae hv
    ((ae_restrict_mem (measurable_ordered _)).mono fun t ht => norm_eval_le w hw t ht.1)
  rw [integral, div_mul_eq_mul_div]
  simpa only [measureReal_def, ordered_volume, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    div_eq_mul_inv] using h

variable {a u : ℝ → A}

private theorem summable_norm_replicate_append (r : List (ℝ → A)) {M : ℝ}
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ M)
    (hr : ∀ f ∈ r, ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ M) :
    Summable fun n => ‖integral (List.replicate n a ++ r)‖ := by
  have h := (Real.summable_pow_div_factorial M).mul_right ‖(1 : A)‖
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) ?_ ((summable_nat_add_iff r.length).mpr h)
  intro n
  have hw : ∀ f ∈ List.replicate n a ++ r, ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ M := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · rw [List.eq_of_mem_replicate hf]
      exact ha
    exact hr f hf
  simpa only [List.length_append, List.length_replicate] using norm_integral_le _ hw

/-- Absolute convergence of the ordered series for a continuous coefficient. -/
theorem summable_norm_replicate (ha : ContinuousOn a (Icc 0 1)) :
    Summable fun n => ‖integral (List.replicate n a)‖ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  simpa only [List.append_nil] using summable_norm_replicate_append [] hM (by simp)

variable [CompleteSpace A]

private theorem hasSum_mul_endpoint (ha : ContinuousOn a (Icc 0 1))
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (a s * u s) (Icc 0 1) s) :
    HasSum (fun n => integral (List.replicate n a) * u 0) (u 1) := by
  let R (n : ℕ) := integral (List.replicate n a ++ [a * u])
  have hd : ContinuousOn (a * u) (Icc 0 1) := ha.mul (HasDerivWithinAt.continuousOn hu)
  have hR : Summable R := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
    obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
    refine (summable_norm_replicate_append [a * u] (a := a) (M := max M N)
      (fun t ht => (hM t ht).trans (le_max_left _ _)) ?_).of_norm
    intro f hf t ht
    rw [List.mem_singleton.mp hf]
    exact (hN t ht).trans (le_max_right _ _)
  have boundary (n : ℕ) :
      -R n + mergeLeft (List.replicate n a) u [] =
        integral (List.replicate n a) * u 0 -
          if List.replicate n a = [] then u 1 else 0 := by
    have h := integral_boundary (List.replicate n a) u ((-1 : ℝ) • (a * u)) []
      (fun f hf => by rw [List.eq_of_mem_replicate hf]; exact ha)
      (by simp) (hd.const_smul _) (by
        intro s hs
        simpa only [Pi.smul_apply, neg_one_smul, Pi.mul_apply, neg_neg] using hu s hs)
    rw [integral_smul_slot, neg_one_smul, mergeRight, sub_zero, endpoints, ite_eq_left rfl,
      integral_nil, mul_one] at h
    exact h
  have first : u 1 - u 0 = R 0 := by
    have h := boundary 0
    simp only [List.replicate_zero, integral_nil, one_mul, mergeLeft, dite_true, add_zero,
      ite_true] at h
    exact neg_injective ((neg_sub _ _).trans h.symm)
  have step (n : ℕ) :
      integral (List.replicate (n + 1) a) * u 0 = R n - R (n + 1) := by
    have h := boundary (n + 1)
    rw [List.replicate_succ', mergeLeft, dite_eq_right (by simp), List.dropLast_concat,
      List.getLast_append_singleton, ite_eq_right (by simp), sub_zero, add_comm,
      ← sub_eq_add_neg] at h
    rw [List.replicate_succ']
    exact h.symm
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, List.replicate_zero, integral_nil,
    one_mul, first]
  simp_rw [step]
  simpa only [Finset.sum_range_one, sub_sub_cancel] using
    hR.hasSum.sub ((hasSum_nat_add_iff' 1).mpr hR.hasSum)

/-- With reversed sample times and the empty word included, the ordered
series sums to the inverse of the transport solving `U' = -K U`. -/
theorem hasSum_transport {K U : ℝ → A} (hK : ContinuousOn K (Icc 0 1))
    (hU : Cohesive.TransportOn (Icc 0 1) K U) :
    HasSum (fun n : ℕ => integral (List.replicate n (fun t => K (1 - t))))
      (Ring.inverse (U 1)) := by
  have hm : MapsTo (fun s => 1 - s) (Icc (0 : ℝ) 1) (Icc 0 1) :=
    fun _ hs => ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  have ha : ContinuousOn (fun s => K (1 - s)) (Icc 0 1) :=
    hK.comp (continuous_const.sub continuous_id).continuousOn hm
  have hu : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => U (1 - t)) (K (1 - s) * U (1 - s)) (Icc 0 1) s := by
    intro s hs
    simpa only [Function.comp_def, neg_one_smul, neg_neg] using
      (hU.equation _ (hm hs)).scomp s ((hasDerivAt_id' s).const_sub 1).hasDerivWithinAt hm
  have hs := hasSum_mul_endpoint ha hu
  simp only [sub_zero, sub_self, hU.initial] at hs
  simpa only [Ring.mul_inverse_cancel_right _ _ (hU.invertible 1 (by simp)), one_mul] using
    hs.mul_right (Ring.inverse (U 1))

end GlobalResolutions.Kernel.Bar.Edge
