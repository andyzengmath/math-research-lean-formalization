module

public import GlobalResolutions.BarMarkedSlice
public import GlobalResolutions.BarDistribute
public import GlobalResolutions.BarChange

@[expose] public section

/-!
# A linear input in the inserted series

Normal convergence lets us sum a finite expansion of one morphism over
the insertion counts. This applies in particular to the marked slot
resulting from a differential or an adjacent merger.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

variable {E A B : Type*} {k b p : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] {P : Set E} {x : E}

theorem SmoothForms.add {v w : Forms E A p} (hv : SmoothForms P v) (hw : SmoothForms P w) :
    SmoothForms P (v + w) := fun a => (hv a).add (hw a)

theorem SmoothForms.smul {v : Forms E A p} (hv : SmoothForms P v) (s : ℝ) :
    SmoothForms P (s • v) := fun a => (hv a).smul s

theorem SmoothForms.neg {v : Forms E A p} (hv : SmoothForms P v) :
    SmoothForms P (-v) := by
  have h : (-1 : ℝ) • v = -v := by
    funext a t
    ext y
    simp [smul_apply]
  rw [← h]
  exact hv.smul (-1)

section Sum

variable [FiniteDimensional ℝ E] [CompleteSpace A] (m : Fin k → ℤ)

/-- Distribute the series over a finite sum at a fixed morphism input. -/
theorem series_sum_input [Fintype B] (a : Fin k)
    (f : Input k → Forms E A p) (g : B → Input k → Forms E A p)
    (hg : ∀ s i, SmoothForms P (g s i)) (he : ∀ i, i ≠ .inr a → ∀ s, g s i = f i)
    (hs : f (.inr a) = ∑ s, g s (.inr a)) (hP : UniqueDiffOn ℝ P) (hx : x ∈ P) :
    series m f x = ∑ s, series m (g s) x := by
  have h (s : B) := (normal_series m (g s) (hg s) hP).hasSum hx
  exact ((hasSum_sum (s := Finset.univ) (fun s _ => h s)).congr_fun
    (fun j => word_sum_input m j a f g hg he hs (unique_input j a) hx)).tsum_eq

theorem series_add_input (a : Fin k) (f g h : Input k → Forms E A p)
    (hg : ∀ i, SmoothForms P (g i)) (hh : ∀ i, SmoothForms P (h i))
    (he : ∀ i, i ≠ .inr a → g i = f i ∧ h i = f i)
    (hs : f (.inr a) = g (.inr a) + h (.inr a)) (hP : UniqueDiffOn ℝ P) (hx : x ∈ P) :
    series m f x = series m g x + series m h x := by
  let v (s : Bool) := if s then g else h
  have hv (s i) : SmoothForms P (v s i) := by
    cases s
    · exact hh i
    · exact hg i
  have hv' (i) (hi : i ≠ .inr a) (s) : v s i = f i := by
    cases s
    · exact (he i hi).2
    · exact (he i hi).1
  simpa [Fintype.sum_bool, v] using
    series_sum_input m a f v hv hv' (by simpa [Fintype.sum_bool, v] using hs) hP hx

end Sum

namespace Change

variable (c : Change k b) (m : Fin c.arity → ℤ) (f : Input k → Forms E A p)
    {v w : Forms E A p}

/-- Every unchanged slot is an original input and the new slot is v. -/
theorem smooth_replace (hf : ∀ i, SmoothForms P (f i)) (hv : SmoothForms P v)
    (i : Input c.arity) : SmoothForms P (c.replace f v i) := by
  unfold replace Pattern.replace
  cases origin c.1.total c.2 i with
  | none => exact hv
  | some j => exact hf j

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Flatness is required only on the closed simplex. -/
theorem series_zero (hv : ∀ a t, t ∈ ordered p → v a (x, t) = 0) :
    series m (c.replace f v) x = 0 := by
  apply series_zero_input m c.2
  simpa only [replace, Pattern.replace_at] using hv

theorem series_add [FiniteDimensional ℝ E] [CompleteSpace A]
    (hf : ∀ i, SmoothForms P (f i)) (hv : SmoothForms P v) (hw : SmoothForms P w)
    (hP : UniqueDiffOn ℝ P) (hx : x ∈ P) :
    series m (c.replace f (v + w)) x =
      series m (c.replace f v) x + series m (c.replace f w) x := by
  refine series_add_input m c.2 _ _ _ (c.smooth_replace f hf hv)
    (c.smooth_replace f hf hw) ?_ ?_ hP hx
  · exact fun i hi => ⟨c.1.replace_ne _ f _ _ i hi, c.1.replace_ne _ f _ _ i hi⟩
  · simp only [replace, Pattern.replace_at]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem series_smul (s : ℝ) (v : Forms E A p) (x : E) :
    series m (c.replace f (s • v)) x = s • series m (c.replace f v) x := by
  refine series_smul_input m c.2 _ _ s ?_ ?_
  · exact fun i hi => c.1.replace_ne _ f _ _ i hi
  · simp only [replace, Pattern.replace_at]

end Change

end GlobalResolutions.Kernel.Bar
