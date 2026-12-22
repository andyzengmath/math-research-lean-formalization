module

public import GlobalResolutions.FormSamples
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# A slice of the ordered time simplex

Fixing all but one time leaves a closed interval between its two neighbors.
Integration in this coordinate gives two traces, including when the marked
position is first, last, or the only position.
-/

open Set MeasureTheory

noncomputable section

namespace GlobalResolutions.Kernel.OrderedSlice

variable {n : ℕ} (i : Fin (n + 1))

/-- Upper limit for the time inserted at position `i`. -/
def upper (t : Times n) : ℝ :=
  if h : 0 < i.val then t ⟨i.val - 1, by omega⟩ else 1

/-- Lower limit for the time inserted at position `i`. -/
def lower (t : Times n) : ℝ :=
  if h : i.val < n then t ⟨i.val, h⟩ else 0

variable {s : ℝ} {t : Times n}

theorem upper_mem (ht : t ∈ cube n) : upper i t ∈ Icc (0 : ℝ) 1 := by
  unfold upper
  split
  · exact ht _ (mem_univ _)
  · exact right_mem_Icc.mpr zero_le_one

theorem lower_mem (ht : t ∈ cube n) : lower i t ∈ Icc (0 : ℝ) 1 := by
  unfold lower
  split
  · exact ht _ (mem_univ _)
  · exact left_mem_Icc.mpr zero_le_one

theorem lower_le_upper (ht : t ∈ ordered n) : lower i t ≤ upper i t := by
  by_cases hl : i.val < n
  · by_cases hu : 0 < i.val
    · rw [lower, upper, dite_eq_left hl, dite_eq_left hu]
      exact ht.2 (by simp : (⟨i.val - 1, by omega⟩ : Fin n) ≤ ⟨i.val, hl⟩)
    · rw [upper, dite_eq_right hu]
      exact (lower_mem i ht.1).2
  · rw [lower, dite_eq_right hl]
    exact (upper_mem i ht.1).1

theorem insertNth_mem_cube (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ cube n) :
    i.insertNth s t ∈ cube (n + 1) := by
  intro j _
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
  · rwa [Fin.insertNth_apply_same]
  · rw [Fin.insertNth_apply_succAbove]
    exact ht _ (mem_univ _)

/-- The closed fiber is empty off the smaller ordered simplex. -/
theorem insertNth_mem_ordered_iff :
    i.insertNth s t ∈ ordered (n + 1) ↔ t ∈ ordered n ∧ s ∈ Icc (lower i t) (upper i t) := by
  constructor
  · intro h
    have hs : s ∈ Icc (0 : ℝ) 1 := by
      simpa using h.1 i (mem_univ _)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro j _
      simpa using h.1 (i.succAbove j) (mem_univ _)
    · intro j k hjk
      simpa using h.2 (i.strictMono_succAbove.monotone hjk)
    · unfold lower
      split
      next hi =>
        have hk := (i.lt_succAbove_iff_le_castSucc ⟨i.val, hi⟩).2 le_rfl
        simpa using h.2 hk.le
      exact hs.1
    · unfold upper
      split
      next hi =>
        have hj := (i.succAbove_lt_iff_castSucc_lt ⟨i.val - 1, by omega⟩).2 (by
          change i.val - 1 < i.val
          omega)
        simpa using h.2 hj.le
      exact hs.2
  · rintro ⟨ht, hl, hu⟩
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨(lower_mem i ht.1).1.trans hl, hu.trans (upper_mem i ht.1).2⟩
    refine ⟨insertNth_mem_cube i hs ht.1, ?_⟩
    intro a b hjk
    rcases i.eq_self_or_eq_succAbove a with ha | ⟨j, ha⟩ <;> subst a <;>
      rcases i.eq_self_or_eq_succAbove b with hb | ⟨k, hb⟩ <;> subst b
    · exact le_rfl
    · have hk : i.val ≤ k.val :=
        (i.lt_succAbove_iff_le_castSucc k).1 (lt_of_le_of_ne hjk (i.ne_succAbove k))
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
      rw [lower, dite_eq_left (lt_of_le_of_lt hk k.isLt)] at hl
      exact (ht.2 (show (⟨i.val, lt_of_le_of_lt hk k.isLt⟩ : Fin n) ≤ k from hk)).trans hl
    · have hj : j.val < i.val :=
        (i.succAbove_lt_iff_castSucc_lt j).1 (lt_of_le_of_ne hjk (i.succAbove_ne j))
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [upper, dite_eq_left (show 0 < i.val by omega)] at hu
      exact hu.trans (ht.2 (show j ≤ (⟨i.val - 1, by omega⟩ : Fin n) by
        change j.val ≤ i.val - 1
        omega))
    · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact ht.2 (Fin.succAbove_le_succAbove_iff.mp hjk)

theorem continuous_upper : Continuous (upper i) := by
  unfold upper
  split
  · exact continuous_apply _
  · exact continuous_const

theorem continuous_lower : Continuous (lower i) := by
  unfold lower
  split
  · exact continuous_apply _
  · exact continuous_const

theorem continuous_insertNth {X : Type*} [TopologicalSpace X] {a : X → ℝ} {b : X → Times n}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => i.insertNth (a x) (b x) : X → Times (n + 1)) := by
  apply continuous_pi
  intro j
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
  · simpa only [Fin.insertNth_apply_same] using ha
  · simp only [Fin.insertNth_apply_succAbove]
    exact (continuous_apply k).comp hb

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Fubini in the marked time, with the original order on all other coordinates. -/
theorem integral_slices {H : Times (n + 1) → A} (h : IntegrableOn H (ordered (n + 1))) :
    (∫ v in ordered (n + 1), H v) =
      ∫ t in ordered n, ∫ s in Icc (lower i t) (upper i t), H (i.insertNth s t) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have he := MeasurePreserving.symm e (volume_preserving_piFinSuccAbove _ i)
  have h' := (integrable_indicator_iff (measurable_ordered _)).2 h
  have hint := (he.integrable_comp_emb e.symm.measurableEmbedding).2 h'
  rw [← integral_indicator (measurable_ordered _), ← he.integral_comp',
    ← integral_indicator (measurable_ordered _)]
  rw [Measure.volume_eq_prod] at hint ⊢
  refine (integral_prod_symm _ hint).trans ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  change (∫ s, (ordered (n + 1)).indicator H (i.insertNth s t)) = _
  by_cases ht : t ∈ ordered n
  · rw [indicator_of_mem ht, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s => by
      simp only [indicator, insertNth_mem_ordered_iff, ht, true_and]
  · simp [indicator, insertNth_mem_ordered_iff, ht]

variable {F G : Times (n + 1) → A}

omit [NormedSpace ℝ A] in
private theorem integrableOn_trace (hF : ContinuousOn F (cube (n + 1)))
    {a : Times n → ℝ} (ha : Continuous a) (hm : MapsTo a (cube n) (Icc 0 1)) :
    IntegrableOn (fun t => F (i.insertNth (a t) t)) (ordered n) := by
  refine ContinuousOn.integrableOn_compact (isCompact_ordered _) ?_
  exact hF.comp (continuous_insertNth i ha continuous_id).continuousOn
    fun _ ht => insertNth_mem_cube i (hm ht.1) ht.1

/-- Fundamental theorem of calculus in one ordered time coordinate. For a
singleton tuple both traces integrate over the zero-dimensional simplex. -/
theorem integral_deriv [CompleteSpace A] (hF : ContinuousOn F (cube (n + 1)))
    (hG : ContinuousOn G (cube (n + 1)))
    (hD : ∀ t ∈ cube n, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u => F (i.insertNth u t)) (G (i.insertNth s t)) (Icc 0 1) s) :
    (∫ v in ordered (n + 1), G v) =
      (∫ t in ordered n, F (i.insertNth (upper i t) t)) -
        ∫ t in ordered n, F (i.insertNth (lower i t) t) := by
  have hg : IntegrableOn G (ordered (n + 1)) :=
    ContinuousOn.integrableOn_compact (isCompact_ordered _) (hG.mono fun _ h => h.1)
  rw [integral_slices i hg, ← integral_sub
    (integrableOn_trace i hF (continuous_upper i) (fun _ => upper_mem i))
    (integrableOn_trace i hF (continuous_lower i) (fun _ => lower_mem i))]
  apply setIntegral_congr_fun (measurable_ordered _)
  intro t ht
  have hl := lower_le_upper i ht
  have hc : Continuous (fun u : ℝ => i.insertNth u t : ℝ → Times (n + 1)) :=
    continuous_insertNth i continuous_id continuous_const
  have hs : Icc (lower i t) (upper i t) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (lower_mem i ht.1).1 (upper_mem i ht.1).2
  have hm : MapsTo (fun u : ℝ => i.insertNth u t) (Icc (lower i t) (upper i t)) (cube (n + 1)) :=
    fun _ hu => insertNth_mem_cube i (hs hu) ht.1
  dsimp only
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl (hF.comp hc.continuousOn hm) ?_
    (ContinuousOn.intervalIntegrable_of_Icc hl (hG.comp hc.continuousOn hm))
  intro u hu
  exact (hD t ht.1 u (hs (Ioo_subset_Icc_self hu))).hasDerivAt
    (Icc_mem_nhds ((lower_mem i ht.1).1.trans_lt hu.1)
      (hu.2.trans_le (upper_mem i ht.1).2))

end GlobalResolutions.Kernel.OrderedSlice
