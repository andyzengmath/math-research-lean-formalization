module

public import GlobalResolutions.BarSeries
public import GlobalResolutions.BarProductGrading
public import GlobalResolutions.BarFaceGrading
public import GlobalResolutions.BarOperands
public import GlobalResolutions.BarSuspension

@[expose] public section

/-!
# Matrix shifts of integrated bar words

The original object numbering may differ from the arity of a changed
word. A marked letter can remain in the same object or cross two objects.
The shifts of the distinguished letters add, and structure insertions
contribute zero. The simplex degree determines the remaining internal shift.
-/

open MeasureTheory
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Kernel.Twist.Grading
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar

open TimeShuffle

variable {p k l : ℕ}

/-- Giving each distinguished slot degree one plus its displacement
counts that displacement once in the sum of suspended degrees. -/
private theorem sum_input_step (step : Fin k → ℤ) (j : Counts k) :
    (∑ i, Sum.elim (fun _ => (0 : ℤ)) step (input j i)) = ∑ a, step a := by
  have h := sum_slotDegree_sub_one j (fun a => step a + 1)
  simp only [slotDegree_input, add_sub_cancel_right] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases input j i <;> simp

private theorem sum_input_degrees {d : ℕ} (m : Fin k → ℤ) (j : Counts k)
    (a : Fin (blocks j).length → Fin (d + 2))
    (ha : ∑ i, (a i).val = (blocks j).length + d) :
    (∑ i, (inputDegree m (input j i) - (a i).val)) = outputDegree m - (d + 1 : ℕ) := by
  have h := outputDegree_eq m j
  simp only [slotDegree_input, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ha]
  unfold inputDegree
  omega

/-- The quotient map kills the integrand almost everywhere, and hence the integral. -/
theorem integral_mem_submodule {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (S : Submodule ℝ V)
    {F : X → V} (h : ∀ᵐ y ∂μ, F y ∈ S) : (∫ y, F y ∂μ) ∈ S := by
  by_cases hF : (∫ y, F y ∂μ) = 0
  · rw [hF]
    exact S.zero_mem
  have : IsClosed (S : Set V) := S.isClosed_of_finiteDimensional
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQL (∫ y, F y ∂μ) = 0
  rw [← S.mkQL.integral_comp_comm (Integrable.of_integral_ne_zero hF)]
  exact integral_eq_zero_of_ae (h.mono fun _ hy => (Submodule.Quotient.mk_eq_zero S).mpr hy)

variable {E n : Type*} [Fintype n] [DecidableEq n] {obj : n → Fin (l + 1)}
    {grade : n → ℤ} {m step : Fin k → ℤ} {x : E}

/-- Each signed integral has the prescribed shifts, also when its degree
profile makes the contribution vanish. -/
private theorem raw_mem_shift {d : ℕ} {f : Input k → Forms E (Matrix n n ℝ) (d + 1)}
    (hf : ∀ i, HasShift obj grade (Sum.elim (fun _ => (0 : ℤ)) step i) (inputDegree m i) (f i) x)
    (j : Counts k) (a : Fin (blocks j).length → Fin (d + 2)) :
    rawTerm f (input j) (slotDegree j m) (chi j m) a x ∈
      shift obj grade (∑ i, step i) (outputDegree m - (d + 1 : ℕ)) := by
  by_cases hz : rawTerm f (input j) (slotDegree j m) (chi j m) a x = 0
  · rw [hz]
    exact Submodule.zero_mem _
  have ha := (rawTerm_support _ _ _ _ _ _ hz).2
  rw [rawTerm, ← sum_input_degrees m j a ha, ← sum_input_step step j]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (integral_mem_submodule _ ?_))
  filter_upwards [ae_all_iff.mpr fun i : Fin (blocks j).length => ae_sampleTime_mem d i]
    with w hw
  unfold Raw.topValue
  refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
  unfold Raw.blockProduct
  refine orderedProduct_mem_shift fun i => ?_
  exact hf (input j i) (a i) _ (theta_mem_ordered (hw i).1 (hw i).2) _

variable {f : Input k → Forms E (Matrix n n ℝ) p}
    (hf : ∀ i, HasShift obj grade (Sum.elim (fun _ => (0 : ℤ)) step i) (inputDegree m i) (f i) x)

include hf

theorem expanded_mem_shift (z : ExpansionIndex p k) :
    expanded m f z x ∈ shift obj grade (∑ a, step a) (outputDegree m - p) := by
  rcases z with ⟨j, a⟩
  cases p with
  | zero =>
    rw [expanded_zero, word_zero, vertexTerm]
    split
    · rename_i h
      change (blocks j).length = 1 at h
      refine Submodule.smul_mem _ _ ?_
      let u : Fin (blocks j).length := ⟨0, by omega⟩
      have hu : ∀ i : Fin (blocks j).length, i = u := fun i => Fin.ext (by omega)
      have hs := sum_input_step step j
      have hd := outputDegree_eq m j
      rw [Fintype.sum_eq_single u (fun i hi => (hi (hu i)).elim)] at hs hd
      rw [slotDegree_input] at hd
      have he : inputDegree m (input j u) = outputDegree m := by
        unfold inputDegree
        omega
      rw [← hs, Nat.cast_zero, sub_zero, ← he]
      exact (hf _).at_zero
    · exact Submodule.zero_mem _
  | succ d =>
    rw [expanded_succ, contribution]
    split
    · exact raw_mem_shift hf j a
    · exact Submodule.zero_mem _

theorem word_mem_shift (j : Counts k) :
    word m f j x ∈ shift obj grade (∑ a, step a) (outputDegree m - p) := by
  rw [word_eq_sum]
  exact Submodule.sum_mem _ fun a _ => expanded_mem_shift hf ⟨j, a⟩

theorem series_mem_shift :
    series m f x ∈ shift obj grade (∑ a, step a) (outputDegree m - p) :=
  tsum_mem (Submodule.isClosed_of_finiteDimensional _) (word_mem_shift hf)

end GlobalResolutions.Kernel.Bar
