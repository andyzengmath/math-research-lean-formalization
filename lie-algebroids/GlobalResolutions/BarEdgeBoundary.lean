module

public import GlobalResolutions.BarEdgeBase
public import GlobalResolutions.OrderedSlice

@[expose] public section

/-!
# The ordered boundary formula for an edge word

Evaluate the list on the two sides of the marked slot separately. On the
lower trace the marked factor meets its right neighbor, or stays at time
zero after the last slot. The upper trace uses its left neighbor, or time one.
-/

open Set MeasureTheory
open scoped Classical

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Edge

variable {A : Type*} [NormedRing A] {n : ℕ}

private theorem eval_nil (t : Times 0) : eval ([] : List (ℝ → A)) t = 1 := by
  simp [eval]

private theorem eval_append (l r : List (ℝ → A)) (t : Times (l ++ r).length) :
    eval (l ++ r) t =
      eval l (fun j => t ⟨j.val, by simp; omega⟩) *
      eval r (fun j => t ⟨l.length + j.val, by simp⟩) := by
  induction l with
  | nil => simp [eval]
  | cons u l ih =>
    change eval (u :: (l ++ r)) t = _
    rw [eval_cons, ih, eval_cons, mul_assoc]
    congr 2
    apply congrArg (eval r)
    funext j
    apply congrArg t
    ext
    simp
    omega

theorem continuousOn_eval (w : List (ℝ → A))
    (hw : ∀ f ∈ w, ContinuousOn f (Icc 0 1)) :
    ContinuousOn (eval w) (cube w.length) := by
  induction w with
  | nil =>
    rw [funext (eval_nil (A := A))]
    exact continuousOn_const
  | cons u r ih =>
    rw [funext (eval_cons u r)]
    have h := ih (fun f hf => hw f (List.mem_cons_of_mem u hf))
    have htail : Continuous (fun t : Times (u :: r).length =>
        fun j : Fin r.length => t j.succ) := continuous_pi fun _ => continuous_apply _
    have hu : ContinuousOn (fun t : Times (u :: r).length => u (t 0)) (cube (u :: r).length) :=
      (hw u (by simp)).comp (continuous_apply _).continuousOn fun _ ht => ht _ (mem_univ _)
    exact hu.mul (h.comp htail.continuousOn (fun _ ht _ _ => ht _ (mem_univ _)))

private theorem continuousOn_evalCast (w : List (ℝ → A))
    (hw : ∀ f ∈ w, ContinuousOn f (Icc 0 1)) (h : w.length = n) :
    ContinuousOn (evalCast w h) (cube n) := by
  subst n
  exact continuousOn_eval w hw

private theorem integrableOn_evalCast (w : List (ℝ → A))
    (hw : ∀ f ∈ w, ContinuousOn f (Icc 0 1)) (h : w.length = n) :
    IntegrableOn (evalCast w h) (ordered n) :=
  ContinuousOn.integrableOn_compact (isCompact_ordered _)
    ((continuousOn_evalCast w hw h).mono fun _ ht => ht.1)

private def mark (l r : List (ℝ → A)) : Fin (l.length + r.length + 1) :=
  ⟨l.length, by omega⟩

/-- Inserting the value `c` leaves each neighboring time coordinate in order. -/
private def between (l r : List (ℝ → A)) (t : Times (l.length + r.length)) (c : A) : A :=
  eval l (fun j => t (j.castAdd r.length)) *
    (c * eval r (fun j => t (Fin.natAdd l.length j)))

private theorem evalCast_insert (l : List (ℝ → A)) (u : ℝ → A) (r : List (ℝ → A))
    (t : Times (l.length + r.length)) (s : ℝ) :
    evalCast (l ++ u :: r) (by simp [Nat.add_assoc] : _ = l.length + r.length + 1)
      ((mark l r).insertNth s t) = between l r t (u s) := by
  rw [evalCast, eval_append, eval_cons, between]
  have head : ∀ j : Fin l.length, (mark l r).succAbove (j.castAdd r.length) =
      (j.castAdd r.length).castSucc := fun j =>
    Fin.succAbove_of_castSucc_lt _ _ (show j.val < l.length from j.isLt)
  have tail : ∀ j : Fin r.length, (mark l r).succAbove (Fin.natAdd l.length j) =
      (Fin.natAdd l.length j).succ := fun j =>
    Fin.succAbove_of_le_castSucc _ _ (show l.length ≤ l.length + j.val from Nat.le_add_right _ _)
  apply congrArg₂ (· * ·)
  · apply congrArg (eval l)
    funext j
    have h := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (mark l r) s t (j.castAdd r.length)
    rw [head] at h
    exact h
  apply congrArg₂ (· * ·)
  · exact congrArg u (Fin.insertNth_apply_same (α := fun _ => ℝ) (mark l r) s t)
  apply congrArg (eval r)
  funext j
  have h := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (mark l r) s t (Fin.natAdd l.length j)
  rw [tail] at h
  exact h

variable [NormedAlgebra ℝ A]

open OrderedSlice (upper lower)

variable [CompleteSpace A]

private theorem integral_lower (l : List (ℝ → A)) (u : ℝ → A) (r : List (ℝ → A))
    (hl : ∀ f ∈ l, ContinuousOn f (Icc 0 1)) :
    (∫ t in ordered (l.length + r.length), between l r t (u (lower (mark l r) t))) =
      mergeRight l u r + if r = [] then integral l * u 0 else 0 := by
  cases r with
  | nil =>
    simp only [mergeRight, ite_true, zero_add]
    have hi := ((ContinuousLinearMap.mul ℝ A).flip (u 0)).integral_comp_comm
      (integrableOn_evalCast l hl rfl)
    rw [integral_evalCast] at hi
    refine Eq.trans ?_ hi
    apply setIntegral_congr_fun (measurable_ordered _)
    intro t _
    have h : lower (mark l ([] : List (ℝ → A))) t = 0 := by simp [lower, mark]
    dsimp only [between]
    rw [h]
    simp only [eval_nil, mul_one]
    rfl
  | cons a r =>
    simp only [mergeRight, List.cons_ne_nil, ite_false, add_zero]
    rw [← integral_evalCast (l ++ (u * a) :: r)
      (by simp : _ = l.length + (a :: r).length)]
    apply setIntegral_congr_fun (measurable_ordered _)
    intro t _
    dsimp only [between, evalCast]
    rw [eval_append, eval_cons, eval_cons, Pi.mul_apply, mul_assoc]
    rw [lower, dite_eq_left (show (mark l (a :: r)).val < l.length + (a :: r).length by
      simp [mark])]
    rfl

private theorem integral_upper (l : List (ℝ → A)) (u : ℝ → A) (r : List (ℝ → A))
    (hr : ∀ f ∈ r, ContinuousOn f (Icc 0 1)) :
    (∫ t in ordered (l.length + r.length), between l r t (u (upper (mark l r) t))) =
      mergeLeft l u r + if l = [] then u 1 * integral r else 0 := by
  cases l using List.reverseRecOn with
  | nil =>
    simp only [mergeLeft, dite_true, ite_true, zero_add]
    have hi := (ContinuousLinearMap.mul ℝ A (u 1)).integral_comp_comm
      (integrableOn_evalCast r hr (Nat.zero_add _).symm)
    rw [integral_evalCast] at hi
    refine Eq.trans ?_ hi
    apply setIntegral_congr_fun (measurable_ordered _)
    intro t _
    have h : upper (mark [] r) t = 1 := by simp [upper, mark]
    dsimp only [between]
    rw [h]
    simp only [eval_nil, one_mul]
    apply congrArg (u 1 * ·)
    apply congrArg (eval r)
    funext j
    apply congrArg t
    ext
    exact Nat.zero_add _
  | append_singleton l a =>
    rw [mergeLeft, dite_eq_right (by simp), List.dropLast_concat,
      List.getLast_append_singleton, ite_eq_right (by simp), add_zero]
    rw [← integral_evalCast (l ++ (a * u) :: r)
      (by simp; omega : _ = (l ++ [a]).length + r.length)]
    apply setIntegral_congr_fun (measurable_ordered _)
    intro t _
    dsimp only [between, evalCast]
    rw [eval_append, eval_cons, eval_append, eval_cons, Pi.mul_apply]
    rw [upper, dite_eq_left (show 0 < (mark (l ++ [a]) r).val by simp [mark])]
    simp only [eval_nil, mul_one, mul_assoc]
    congr 3
    · apply congrArg u
      apply congrArg t
      ext
      simp [mark]
    · apply congrArg (eval r)
      funext j
      apply congrArg t
      ext
      simp
      omega

/-- At reversed time the differentiated factor contributes `-du`. The two
interior traces multiply adjacent factors in their original order. -/
theorem integral_boundary (l : List (ℝ → A)) (u du : ℝ → A) (r : List (ℝ → A))
    (hl : ∀ f ∈ l, ContinuousOn f (Icc 0 1))
    (hr : ∀ f ∈ r, ContinuousOn f (Icc 0 1)) (hd : ContinuousOn du (Icc 0 1))
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (-du s) (Icc 0 1) s) :
    integral (l ++ du :: r) + mergeLeft l u r - mergeRight l u r = endpoints l u r := by
  have hc : ContinuousOn u (Icc 0 1) := fun s hs => (hu s hs).continuousWithinAt
  let F := evalCast (l ++ u :: r) (by simp [Nat.add_assoc] : _ = l.length + r.length + 1)
  let G := evalCast (l ++ du :: r) (by simp [Nat.add_assoc] : _ = l.length + r.length + 1)
  have hslot (a : ℝ → A) (ha : ContinuousOn a (Icc 0 1)) :
      ∀ f ∈ l ++ a :: r, ContinuousOn f (Icc 0 1) := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact hl f h
    rcases List.mem_cons.mp h with rfl | h
    · exact ha
    exact hr f h
  have hF : ContinuousOn F (cube (l.length + r.length + 1)) :=
    continuousOn_evalCast _ (hslot u hc) _
  have hG : ContinuousOn G (cube (l.length + r.length + 1)) :=
    continuousOn_evalCast _ (hslot du hd) _
  have hD : ∀ t ∈ cube (l.length + r.length), ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun a => F ((mark l r).insertNth a t))
        (-G ((mark l r).insertNth s t)) (Icc 0 1) s := by
    intro t _ s hs
    simp only [F, G, evalCast_insert, between]
    simpa only [neg_mul, mul_neg] using
      (((hu s hs).mul_const (eval r (fun j => t (Fin.natAdd l.length j)))).const_mul
        (eval l (fun j => t (j.castAdd r.length))))
  have h := OrderedSlice.integral_deriv (mark l r) hF hG.neg hD
  simp only [F, G, Pi.neg_apply, integral_neg, integral_evalCast, evalCast_insert] at h
  rw [integral_upper l u r hr, integral_lower l u r hl] at h
  rw [endpoints, neg_eq_iff_eq_neg.mp h]
  abel

end GlobalResolutions.Kernel.Bar.Edge
