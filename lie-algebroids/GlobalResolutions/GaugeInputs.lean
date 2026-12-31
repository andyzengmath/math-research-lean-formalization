module

public import GlobalResolutions.BarMorphismSupport
public import GlobalResolutions.GaugeSlice
public import GlobalResolutions.GaugeTransform

@[expose] public section

/-!
# Smoothness and support of transformed inputs

Write the component equations as products of forms on the closed
simplex. The derivative of the comparison map keeps its block and
raises total degree by one.
-/

open GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.FrameChange

variable {p k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {x : E}
    {path path' : Fin (k + 1) → Fin (l + 1)} {m : Fin k → ℤ}
    {f f' : Input k → Forms E (Matrix n n ℝ) p}
    {g : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    {u : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    (h : FramedAt obj grade path m f x)
    (hs : ∀ j, SmoothSliceAt (f j) x)
    (hg : ∀ j, SmoothSliceAt (g j) x) (hz : ∀ j, ZeroFormAt (g j) x)
    (hb : ∀ j t, t ∈ ordered p → ∀ r c, g j 0 (x, t) ![] r c ≠ 0 →
      obj r = path j ∧ obj c = path' j ∧ grade r - grade c = 0)
    (hu : ∀ j, SmoothSliceAt (u j) x) (hzu : ∀ j, ZeroFormAt (u j) x)
    (hbu : ∀ j t, t ∈ ordered p → ∀ r c, u j 0 (x, t) ![] r c ≠ 0 →
      obj r = path' j ∧ obj c = path j ∧ grade r - grade c = 0)
    (hA : ∀ j d t, t ∈ ordered p → ∀ v, f' (.inl j) d (x, t) v =
      u j 0 (x, t) ![] * f (.inl j) d (x, t) v * g j 0 (x, t) ![] +
        u j 0 (x, t) ![] * differential (g j) d (x, t) v)
    (hφ : ∀ j d t, t ∈ ordered p → ∀ v, f' (.inr j) d (x, t) v =
      u j.succ 0 (x, t) ![] * f (.inr j) d (x, t) v * g j.castSucc 0 (x, t) ![])

include hz hzu hA hφ in
/-- The right factor g has form degree zero, so the equality holds for
any total degrees r before imposing the grading. -/
private theorem transform_eq (r : Fin k → ℤ) (i : Input k) (d : Fin (p + 1))
    (t : Times p) (ht : t ∈ ordered p) :
    transform r f g u i d (x, t) = f' i d (x, t) := by
  ext v
  cases i with
  | inl j => rw [transform_object hz hzu r f j d t ht, hA j d t ht]
  | inr j => rw [transform_arrow hz hzu r f j d t ht, hφ j d t ht]

include hs hg hz hu hzu hA hφ in
/-- Each transformed component admits local smooth extensions in simplex coordinates. -/
theorem gauge_smooth : ∀ i, SmoothSliceAt (f' i) x := by
  intro i
  apply SmoothSliceAt.congr _ (transform_eq hz hzu hA hφ 0 i)
  cases i with
  | inl j =>
    exact (((hu j).product (hs (.inl j)) 0).product (hg j) 1).add
      ((hu j).product (hg j).differential 0)
  | inr j =>
    exact ((hu j.succ).product (hs (.inr j)) 0).product (hg j.castSucc) 0

theorem function_slot {a b : Fin (l + 1)} {w : Forms E (Matrix n n ℝ) p}
    (hw : ZeroFormAt w x)
    (hsupp : ∀ t ∈ ordered p, ∀ r c, w 0 (x, t) ![] r c ≠ 0 →
      obj r = a ∧ obj c = b ∧ grade r - grade c = 0) :
    FramedSlot obj grade a b 0 w x := by
  intro d t ht v
  by_cases hd : d = 0
  · subst d
    rw [Subsingleton.elim (α := Fin 0 → Times p) v ![]]
    exact ⟨fun r c hrc => ⟨(hsupp t ht r c hrc).1, (hsupp t ht r c hrc).2.1⟩,
      fun r c hrc => ⟨by simp, (hsupp t ht r c hrc).2.2⟩⟩
  · rw [hw d hd t ht]
    exact Submodule.zero_mem _

theorem differential_slot {a b : Fin (l + 1)} {r : ℤ}
    {w : Forms E (Matrix n n ℝ) p} (hw : FramedSlot obj grade a b r w x)
    (hsw : SmoothSliceAt w x) : FramedSlot obj grade a b (r + 1) (differential w) x := by
  have H : FramedSlot obj grade a b r (changeParameter (fun _ : ℝ => x) w) (0 : ℝ) := hw
  have hd := H.differential hsw.freeze (Set.mem_univ _)
  rw [changeParameter_differential] at hd
  exact hd

include h hg hz hb hzu hbu hA hφ in
/-- The primed coefficients have their new endpoints and the original total degrees. -/
theorem gauge_framed : FramedAt obj grade path' m f' x := by
  have gSlot (j) := function_slot (hz j) (hb j)
  have uSlot (j) := function_slot (hzu j) (hbu j)
  intro i d t ht v r c hrc
  rw [← transform_eq hz hzu hA hφ m i d t ht] at hrc
  cases i with
  | inl j =>
    have conjugate := ((uSlot j).product (h.slot (.inl j))).product (gSlot j)
    have correction := (uSlot j).product (differential_slot (gSlot j) (hg j))
    have H : FramedSlot obj grade (path' j) (path' j) 1 (transform m f g u (.inl j)) x :=
      fun e s hs w => Submodule.add_mem _ (conjugate e s hs w) (correction e s hs w)
    exact H.support d t ht v r c hrc
  | inr j =>
    have left := (uSlot j.succ).product (h.slot (.inr j))
    rw [zero_add] at left
    have H := left.product (gSlot j.castSucc)
    rw [add_zero] at H
    exact H.support d t ht v r c hrc

include h hs in
/-- Project onto the summand before cancelling a change of frame. -/
theorem curvature_mem_block (a : Fin (k + 1)) (d : Fin (p + 1)) {t : Times p}
    (ht : t ∈ ordered p) (v : Fin d.val → Times p) :
    curvature (f (.inl a)) d (x, t) v ∈ matrixBlock obj (path a) (path a) := by
  have H := h.slot (.inl a)
  rw [curvature, Pi.add_apply, Pi.add_apply, add_apply]
  exact Submodule.add_mem _ (differential_slot H (hs (.inl a)) d t ht v).1
    (H.product H d t ht v).1

end GlobalResolutions.Kernel.Bar.FrameChange
