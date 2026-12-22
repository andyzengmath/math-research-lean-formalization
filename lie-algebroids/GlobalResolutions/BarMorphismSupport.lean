module

public import GlobalResolutions.BarAlgebraInputForms
public import GlobalResolutions.BarChangeReading
public import GlobalResolutions.BarDifferentialGrading
public import GlobalResolutions.BarFramedInputs

@[expose] public section

/-!
# Endpoints and degrees after changing morphisms

A differentiated morphism keeps both endpoints. Composing consecutive
morphisms removes only their common object from the path. The path can
repeat objects, so specifying a displacement alone would lose the block.
-/

open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Kernel.Twist.Grading
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar

variable {p k l : ℕ} {n E : Type*} [Fintype n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {x : E}

/-- Support in one block with homogeneous internal degree. -/
private def FramedSlot (obj : n → Fin (l + 1)) (grade : n → ℤ) (a b : Fin (l + 1))
    (m : ℤ) (f : Forms E (Matrix n n ℝ) p) (x : E) : Prop :=
  ∀ (d : Fin (p + 1)) (z : Times p), z ∈ ordered p → ∀ v : Fin d.val → Times p,
    f d (x, z) v ∈ matrixBlock obj a b ⊓ shift (fun _ => (0 : Fin 1)) grade 0 (m - d.val)

private theorem FramedAt.slot {path : Fin (k + 1) → Fin (l + 1)} {m : Fin k → ℤ}
    {f : Input k → Forms E (Matrix n n ℝ) p} (h : FramedAt obj grade path m f x) (i : Input k) :
    FramedSlot obj grade (path (Sum.elim id Fin.succ i)) (path (Sum.elim id Fin.castSucc i))
      (inputDegree m i) (f i) x := by
  intro d z hz v
  exact ⟨fun r c hrc => ⟨(h i d z hz v r c hrc).1, (h i d z hz v r c hrc).2.1⟩,
    fun r c hrc => ⟨by simp, (h i d z hz v r c hrc).2.2⟩⟩

namespace FramedSlot

variable {a b c : Fin (l + 1)} {m m' : ℤ}
    {f g : Forms E (Matrix n n ℝ) p}

private theorem support (hf : FramedSlot obj grade a b m f x)
    (d : Fin (p + 1)) (z : Times p) (hz : z ∈ ordered p) (v : Fin d.val → Times p)
    (r t : n) (hrt : f d (x, z) v r t ≠ 0) :
    obj r = a ∧ obj t = b ∧ grade r - grade t = m - d.val := by
  have h := hf d z hz v
  exact ⟨(h.1 r t hrt).1, (h.1 r t hrt).2, (h.2 r t hrt).2⟩

private theorem hasShift (hf : FramedSlot obj grade a b m f x) :
    HasShift (fun _ => (0 : Fin 1)) grade 0 m f x := fun d z hz v => (hf d z hz v).2

private theorem product [DecidableEq n] (hf : FramedSlot obj grade a b m f x)
    (hg : FramedSlot obj grade b c m' g x) :
    FramedSlot obj grade a c (m + m') (product m f g) x := by
  intro d z hz v
  have he := hf.hasShift.product hg.hasShift d z hz v
  rw [zero_add] at he
  refine ⟨?_, he⟩
  rw [product_eval]
  refine Submodule.sum_mem _ fun s _ => ?_
  rw [wedge_apply]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ ?_))
  intro σ _
  refine Submodule.smul_of_tower_mem _ (Equiv.Perm.sign σ) ?_
  intro r t hrt
  rw [Matrix.mul_apply] at hrt
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrt
  exact ⟨((hf _ _ hz _).1 r i (left_ne_zero_of_mul hi)).1,
    ((hg _ _ hz _).1 i t (right_ne_zero_of_mul hi)).2⟩

/-- The quotient by a block kills every value on the simplex, hence also
every derivative within it, including at boundary points. -/
private theorem derivative_mem_block {u : Times p → Matrix n n ℝ} {z : Times p}
    (hz : z ∈ ordered p) (hd : DifferentiableWithinAt ℝ u (ordered p) z)
    (hu : ∀ t ∈ ordered p, u t ∈ matrixBlock obj a b) (v : Times p) :
    fderivWithin ℝ u (ordered p) z v ∈ matrixBlock obj a b := by
  let B := matrixBlock obj a b
  have : IsClosed (B : Set (Matrix n n ℝ)) := Submodule.isClosed_of_finiteDimensional _
  have he : Set.EqOn (B.mkQL ∘ u) 0 (ordered p) :=
    fun t ht => (Submodule.Quotient.mk_eq_zero B).mpr (hu t ht)
  apply (Submodule.Quotient.mk_eq_zero B).mp
  change (B.mkQL.comp (fderivWithin ℝ u (ordered p) z)) v = 0
  rw [← B.mkQL.fderivWithin_comp_left hd (uniqueDiffOn_ordered p z hz),
    fderivWithin_congr' he hz, fderivWithin_zero]
  rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

private theorem differential (hf : FramedSlot obj grade a b m f x)
    (hs : SmoothForms P f) (hx : x ∈ P) :
    FramedSlot obj grade a b (m + 1) (differential f) x := by
  intro d z hz v
  refine ⟨?_, hf.hasShift.differential hs hx d z hz v⟩
  cases d using Fin.cases with
  | zero =>
    rw [differential_zero]
    exact Submodule.zero_mem _
  | succ i =>
    rw [differential_succ, (hs i.castSucc).exteriorDerivative_apply hx hz]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_of_tower_mem _ _ ?_
    have hd := ((hs i.castSucc).contDiffWithinAt hx hz).differentiableWithinAt (by simp)
    exact derivative_mem_block hz (hd.continuousAlternatingMap_apply_const _)
      (fun t ht => (hf i.castSucc t ht _).1) _

private theorem homDifferential [DecidableEq n] {u w : Forms E (Matrix n n ℝ) p}
    (hf : FramedSlot obj grade a b m f x) (hu : FramedSlot obj grade a a 1 u x)
    (hw : FramedSlot obj grade b b 1 w x) (hs : SmoothForms P f) (hx : x ∈ P) :
    FramedSlot obj grade a b (m + 1) (homDifferential m u f w) x := by
  have hl := hu.product hf
  rw [add_comm (1 : ℤ) m] at hl
  intro d z hz v
  simp only [Bar.homDifferential, Pi.sub_apply, sub_apply, Pi.add_apply, add_apply,
    Pi.smul_apply, smul_apply]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (hf.differential hs hx d z hz v)
    (hl d z hz v)) (Submodule.smul_mem _ _ (hf.product hw d z hz v))

end FramedSlot

namespace FramedAt

variable [DecidableEq n]

/-- Raising the total degree of one morphism by one leaves the same object path. -/
theorem dMap [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    {path : Fin (k + 2) → Fin (l + 1)} {m : Fin (k + 1) → ℤ}
    {f : Input (k + 1) → Forms E (Matrix n n ℝ) p} (h : FramedAt obj grade path m f x)
    (a : Fin (k + 1)) (hs : SmoothForms P (f (.inr a))) (hx : x ∈ P) :
    FramedAt obj grade path ((Change.dMap a).degrees m (m a + 1))
      ((Change.dMap a).replace f
        (homDifferential (m a) (f (.inl a.succ)) (f (.inr a)) (f (.inl a.castSucc)))) x := by
  rw [Change.dMap_degrees, Change.dMap_replace]
  rintro (i | i)
  · rw [Function.update_of_ne (by simp)]
    exact h (.inl i)
  · simp only [inputDegree, Sum.elim_inr]
    by_cases hi : i = a
    · subst i
      rw [Function.update_self, Function.update_self]
      exact ((h.slot (.inr a)).homDifferential (h.slot (.inl a.succ))
        (h.slot (.inl a.castSucc)) hs hx).support
    · rw [Function.update_of_ne (by simpa using hi), Function.update_of_ne hi]
      exact h (.inr i)

private theorem target_after_omission {a i : Fin (k + 1)} (hi : i ≠ a) :
    a.succ.castSucc.succAbove i.succ = (a.succ.succAbove i).succ := by
  rcases hi.lt_or_gt with h | h
  · rw [Fin.succAbove_castSucc_of_lt _ _ (Fin.succ_lt_succ_iff.mpr h),
      Fin.succAbove_succ_of_le _ _ h.le]
    rfl
  · rw [Fin.succAbove_castSucc_of_le _ _ (Fin.succ_le_succ_iff.mpr h.le),
      Fin.succAbove_succ_of_lt _ _ h]

/-- The new slot runs from object a to object a+2, omitting object a+1. -/
theorem mapPair {path : Fin (k + 3) → Fin (l + 1)} {m : Fin (k + 2) → ℤ}
    {f : Input (k + 2) → Forms E (Matrix n n ℝ) p} (h : FramedAt obj grade path m f x)
    (a : Fin (k + 1)) :
    FramedAt obj grade (path ∘ a.succ.castSucc.succAbove)
      ((Change.mapPair (k := k + 2) a).degrees m (m a.succ + m a.castSucc))
      ((Change.mapPair (k := k + 2) a).replace f
        (product (m a.succ) (f (.inr a.succ)) (f (.inr a.castSucc)))) x := by
  rw [Change.mapPair_degrees, Change.mapPair_replace]
  rintro (i | i)
  · exact h (.inl (a.succ.castSucc.succAbove i))
  · simp only [inputDegree, Sum.elim_inr, Function.comp_apply, Fin.castSucc_succAbove_castSucc]
    by_cases hi : i = a
    · subst i
      rw [Function.update_self, Function.update_self, Fin.succAbove_castSucc_self,
        Fin.succAbove_succ_self]
      exact ((h.slot (.inr a.succ)).product (h.slot (.inr a.castSucc))).support
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, target_after_omission hi]
      exact h (.inr (a.succ.succAbove i))

end FramedAt

end GlobalResolutions.Kernel.Bar
