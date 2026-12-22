module

public import GlobalResolutions.BarSeries
public import GlobalResolutions.BarLabels

@[expose] public section

/-!
# Restriction and scaling of a marked letter

At a fixed parameter only the coefficients on the closed ordered simplex
enter the series. A scalar on one morphism contributes exactly once,
regardless of the number of structure insertions.
-/

open MeasureTheory
open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

open TimeShuffle

variable {N d p k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {x : E}

private theorem prod_smul (w : Fin N → ℝ) (u : Fin N → A) :
    (List.ofFn fun i => w i • u i).prod = (∏ i, w i) • (List.ofFn u).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      Fin.prod_univ_succ, ih (fun i => w i.succ) (fun i => u i.succ),
      smul_mul_assoc, mul_smul_comm, smul_smul]

private theorem rawTerm_scale {f g : Components (Input k) E A d} (w : Input k → ℝ)
    (h : ∀ i a t, t ∈ ordered (d + 1) → f i a (x, t) = w i • g i a (x, t))
    (l : Fin N → Input k) (m : Fin N → ℤ) (χ : ℤ) (a : Fin N → Fin (d + 2)) :
    rawTerm f l m χ a x = (∏ i, w (l i)) • rawTerm g l m χ a x := by
  let c := ∏ i, w (l i)
  unfold rawTerm
  rw [smul_comm c, smul_comm c, ← integral_smul c]
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr fun i : Fin N => ae_sampleTime_mem d i] with t ht
  have he (i : Fin N) :
      f (l i) (a i) (x, slotPath d i t) = w (l i) • g (l i) (a i) (x, slotPath d i t) :=
    h _ _ _ (theta_mem_ordered (ht i).1 (ht i).2)
  unfold Raw.topValue
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [smul_comm c]
  simp only [Raw.blockProduct, orderedProduct, Raw.block, he,
    smul_apply, prod_smul, c]

variable (m : Fin k → ℤ) {f g : Input k → Forms E A p}

private theorem word_scale (w : Input k → ℝ)
    (h : ∀ i a t, t ∈ ordered p → f i a (x, t) = w i • g i a (x, t)) (j : Counts k) :
    word m f j x = (∏ i, w (input j i)) • word m g j x := by
  cases p with
  | zero =>
    rw [word_zero, word_zero, vertexTerm, vertexTerm]
    split
    · rename_i hu
      let u : Fin (blocks j).length := ⟨0, by omega⟩
      have h0 : (0 : Times 0) ∈ ordered 0 := by
        exact ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
      rw [Fintype.prod_eq_single u (fun i hi => (hi (Fin.ext (by omega))).elim),
        h _ _ _ h0, smul_apply, smul_comm]
    · rw [smul_zero]
  | succ d =>
    simp only [word_succ, blockTerm, fullWord]
    split
    · rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => rawTerm_scale w h _ _ _ a
    · rw [smul_zero]

/-- At a given parameter the value is independent of any extension off the simplex. -/
theorem series_congr (h : ∀ i a t, t ∈ ordered p → f i a (x, t) = g i a (x, t)) :
    series m f x = series m g x := by
  apply tsum_congr
  intro j
  simpa using word_scale m (f := f) (g := g) (x := x) (fun _ => 1)
    (fun i a t ht => by simpa using h i a t ht) j

/-- Scaling at a distinguished morphism commutes with the series. It suffices
to know the marked coefficient equality on the slice over the given parameter. -/
theorem series_smul_input_on (a : Fin k) (f g : Input k → Forms E A p) (c : ℝ)
    (he : ∀ i, i ≠ .inr a → g i = f i)
    (hs : ∀ b t, t ∈ ordered p → f (.inr a) b (x, t) = c • g (.inr a) b (x, t)) :
    series m f x = c • series m g x := by
  let w (i : Input k) := if i = .inr a then c else 1
  have hw (i b t) (ht : t ∈ ordered p) : f i b (x, t) = w i • g i b (x, t) := by
    by_cases hi : i = .inr a
    · subst i
      simpa [w] using hs b t ht
    · simp [w, hi, he i hi]
  unfold series
  rw [← tsum_const_smul'']
  refine tsum_congr fun j => ?_
  obtain ⟨r, hr, hu⟩ := unique_input j a
  rw [word_scale m w hw, Fintype.prod_eq_single r (fun i hi => ?_)]
  · simp [w, hr]
  · exact ite_eq_right (fun h => hi (hu i h))

theorem series_smul_input (a : Fin k) (f g : Input k → Forms E A p) (c : ℝ)
    (he : ∀ i, i ≠ .inr a → g i = f i) (hs : f (.inr a) = c • g (.inr a)) :
    series m f x = c • series m g x :=
  series_smul_input_on m a f g c he (fun _ _ _ => by rw [hs]; rfl)

/-- A marked zero on the closed simplex kills the whole series. -/
theorem series_zero_input (a : Fin k)
    (h : ∀ b t, t ∈ ordered p → f (.inr a) b (x, t) = 0) :
    series m f x = 0 := by
  simpa using series_smul_input_on m a f f 0 (fun _ _ => rfl)
    (x := x) (fun b t ht => by rw [h b t ht, zero_smul])

end GlobalResolutions.Kernel.Bar
