module

public import GlobalResolutions.FrameChangeWord
public import GlobalResolutions.BarFramedInputs
public import GlobalResolutions.BarSmoothSlice
public import GlobalResolutions.ClosedSlotHom

@[expose] public section

/-!
# Hypotheses for sliding one change of frame

The inserted map goes from the primed occurrence to the original
occurrence of the same object. All conditions are tested on the
closed simplex over a single parameter.
-/

open GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.FrameChange

variable {p k l : ℕ}

section Labels

variable {V : Type*} (f f' : Input k → V) (g : Fin (k + 1) → V) (i : Fin (k + 1))

private theorem objects_left (a a' : Fin (k + 1) → V) {i j : Fin (k + 1)} (h : j ≤ i) :
    objects a a' i j.castSucc = a' j := by
  rw [objects, dite_eq_left (show j.castSucc.val ≤ i.val from h)]
  rfl

private theorem objects_right (a a' : Fin (k + 1) → V) {i j : Fin (k + 1)} (h : i ≤ j) :
    objects a a' i j.succ = a j := by
  rw [objects, dite_eq_right (by simp [h])]
  rfl

@[simp] theorem word_mark : word f f' g i (.inr i) = g i := by
  simp [word, arrows]

@[simp] theorem word_before : word f f' g i (.inl i.castSucc) = f' (.inl i) :=
  objects_left (fun j => f (.inl j)) (fun j => f' (.inl j)) (le_refl i)

@[simp] theorem word_after : word f f' g i (.inl i.succ) = f (.inl i) :=
  objects_right (fun j => f (.inl j)) (fun j => f' (.inl j)) (le_refl i)

@[simp] theorem degrees_mark (m : Fin k → ℤ) (i : Fin (k + 1)) : degrees m i i = 0 := by
  simp [degrees]

end Labels

variable {E : Type*} {x : E} {m : Fin k → ℤ}

section Forms

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f f' : Input k → Forms E A p}
    {g : Fin (k + 1) → Forms E A p}

theorem word_flat (h : FlatAt f x) (h' : FlatAt f' x) (i : Fin (k + 1)) :
    FlatAt (word f f' g i) x := by
  intro j
  simp only [word, Sum.elim_inl, objects]
  split
  · exact h' _
  · exact h _

theorem word_smooth (h : ∀ j, SmoothSliceAt (f j) x) (h' : ∀ j, SmoothSliceAt (f' j) x)
    (hg : ∀ j, SmoothSliceAt (g j) x) (i : Fin (k + 1)) :
    ∀ j, SmoothSliceAt (word f f' g i j) x := by
  rintro (j | j)
  · simp only [word, Sum.elim_inl, objects]
    split
    · exact h' _
    · exact h _
  · refine Fin.succAboveCases i ?_ (fun a => ?_) j
    · rw [word_mark]
      exact hg i
    · simp only [word, Sum.elim_inr, arrows, Fin.insertNth_apply_succAbove]
      split
      · exact h' _
      · exact h _

theorem word_closed (hc : ∀ j d t, t ∈ ordered p →
    homDifferential 0 (f (.inl j)) (g j) (f' (.inl j)) d (x, t) = 0) (i : Fin (k + 1)) :
    HomClosedAt (degrees m i) (word f f' g i) i x := by
  intro d t ht
  rw [word_after, word_mark, word_before, degrees_mark]
  exact hc i d t ht

end Forms

theorem word_framed {n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {path path' : Fin (k + 1) → Fin (l + 1)}
    {f f' : Input k → Forms E (Matrix n n ℝ) p} {g : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    (h : FramedAt obj grade path m f x) (h' : FramedAt obj grade path' m f' x)
    (hz : ∀ j, ZeroFormAt (g j) x)
    (hb : ∀ j t, t ∈ ordered p → ∀ r c, g j 0 (x, t) ![] r c ≠ 0 →
      obj r = path j ∧ obj c = path' j ∧ grade r - grade c = 0)
    (i : Fin (k + 1)) :
    FramedAt obj grade (objects path path' i) (degrees m i) (word f f' g i) x := by
  rintro (j | j)
  · simp only [word, inputDegree, Sum.elim_inl, id_eq]
    unfold objects
    split
    · exact h' (.inl _)
    · exact h (.inl _)
  · refine Fin.succAboveCases i ?_ (fun a => ?_) j
    · simp only [word_mark, inputDegree, Sum.elim_inr, degrees_mark,
        objects_left _ _ (le_refl i), objects_right _ _ (le_refl i)]
      intro d t ht v r c hne
      by_cases hd : d = 0
      · subst d
        change Fin 0 → Times p at v
        rw [Subsingleton.elim v ![]] at hne
        exact hb i t ht r c hne
      · rw [hz i d hd t ht] at hne
        exact (hne rfl).elim
    · simp only [word, inputDegree, Sum.elim_inr, arrows, degrees, Fin.insertNth_apply_succAbove]
      rcases lt_or_ge a.castSucc i with ha | ha
      · rw [ite_eq_left ha, Fin.succAbove_of_castSucc_lt _ _ ha, Fin.succ_castSucc,
          objects_left path path' (show a.succ ≤ i from ha), objects_left path path' ha.le]
        exact h' (.inr a)
      · rw [ite_eq_right (not_lt.mpr ha), Fin.succAbove_of_le_castSucc _ _ ha, ← Fin.succ_castSucc,
          objects_right path path' ha, objects_right path path' (ha.trans a.castSucc_lt_succ.le)]
        exact h (.inr a)

end GlobalResolutions.Kernel.Bar.FrameChange
