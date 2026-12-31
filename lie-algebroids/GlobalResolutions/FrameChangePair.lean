module

public import GlobalResolutions.FrameChangeWord
public import GlobalResolutions.ClosedSlotLabels
public import GlobalResolutions.ClosedSlotProduct
public import GlobalResolutions.BarMarkedSlice

@[expose] public section

/-!
# Composing across an adjacent change of frame

Removing the intermediate object retains the same structure forms.
The two composite arrows agree on the closed simplex by the square.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.FrameChange

variable {k p : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {x : E}

private theorem on_faces (m : Fin k → ℤ) {u w : Input k → Forms E A p}
    (he : ∀ i d t, t ∈ ordered p → ∀ v, u i d (x, t) v = w i d (x, t) v) :
    faceSeries m u x = faceSeries m w x := by
  refine Face.ext_normalized (faceSeries_normalized _ _ _) (faceSeries_normalized _ _ _) ?_
  intro q e
  rw [faceSeries_apply, faceSeries_apply]
  refine series_congr m ?_
  intro i d t ht
  ext v
  rw [e.pull_apply, e.pull_apply, he _ _ _ (e.mapsTo_ordered ht)]

private theorem retained {B : Type*} (f f' : Input k → B) (g : Fin (k + 1) → B)
    (i : Fin (k + 1)) (j : Fin k) :
    word f f' g i (.inr (i.succAbove j)) =
      if j.castSucc < i then f' (.inr j) else f (.inr j) := by
  simp [word, arrows]

/-- The two mergers at the square for arrow a give the same cochain. -/
theorem pair_step {m : Fin (k + 1) → ℤ} {f f' : Input (k + 1) → Forms E A p}
    {g : Fin (k + 2) → Forms E A p} (hz : ∀ j, ZeroFormAt (g j) x)
    (hsq : ∀ (j : Fin (k + 1)) d t, t ∈ ordered p → ∀ v,
      g j.succ 0 (x, t) ![] * f' (.inr j) d (x, t) v =
        f (.inr j) d (x, t) v * g j.castSucc 0 (x, t) ![]) (a : Fin (k + 1)) :
    ClosedSlot.pairSeries (degrees m a.castSucc) (word f f' g a.castSucc) x a =
      ClosedSlot.pairSeries (degrees m a.succ) (word f f' g a.succ) x a := by
  rw [ClosedSlot.pairSeries_at _ _ _ a a.castSucc (by simp [degrees]) (Or.inl rfl),
    ClosedSlot.pairSeries_at _ _ _ a a.succ (by simp [degrees]) (Or.inr rfl)]
  simp only [degrees, Fin.insertNth_comp_succAbove, Fin.insertNth_apply_same]
  apply on_faces
  rintro (j | j) d t ht v
  · have hj : (a.succ.castSucc.succAbove j).val ≠ a.val + 1 :=
      fun h => Fin.succAbove_ne _ _ (Fin.ext h)
    simp only [word, Sum.elim_inl, objects, Fin.val_castSucc, Fin.val_succ]
    split <;> split <;> first | rfl | omega
  · rw [Sum.elim_inr, Sum.elim_inr]
    by_cases hj : j = a
    · subst j
      have hl := retained f f' g a.castSucc a
      have hr := retained f f' g a.succ a
      rw [Fin.succAbove_castSucc_self, ite_eq_right (lt_irrefl _)] at hl
      rw [Fin.succAbove_succ_self, ite_eq_left Fin.castSucc_lt_succ] at hr
      rw [Function.update_self, Function.update_self, hl, hr]
      simp only [word, Sum.elim_inr, arrows, Fin.insertNth_apply_same]
      rw [(hz a.castSucc).product_right _ _ _ ht, (hz a.succ).product_left _ _ ht]
      exact (hsq a d t ht v).symm
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, retained, retained]
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | omega

end GlobalResolutions.Kernel.Bar.FrameChange
