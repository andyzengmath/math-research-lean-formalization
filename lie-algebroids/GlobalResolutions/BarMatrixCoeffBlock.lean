module

public import GlobalResolutions.BarMatrixCoeff

@[expose] public section

/-!
# Endpoint blocks of Taylor series

The first and last factors of a nonempty word determine its target and
source blocks. This works for an arbitrary list of objects in a fixed
frame, even when objects repeat. At arity zero it singles out the
chosen diagonal block of the insertion series before adding the edge unit.
-/

open MeasureTheory
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Kernel.Twist.Grading
open scoped Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.Bar

open TimeShuffle

variable {n E : Type*} {k l p : ℕ}

/-- Matrices with target object a and source object b. -/
def matrixBlock (obj : n → Fin (l + 1)) (a b : Fin (l + 1)) :
    Submodule ℝ (Matrix n n ℝ) where
  carrier := {M | ∀ r c, M r c ≠ 0 → obj r = a ∧ obj c = b}
  zero_mem' := fun _ _ h => (h rfl).elim
  add_mem' := by
    intro M N hM hN r c h
    by_cases hm : M r c = 0
    · exact hN r c (by simpa [Matrix.add_apply, hm] using h)
    · exact hM r c hm
  smul_mem' := by
    intro t M hM r c h
    exact hM r c (fun hm => h (by rw [Matrix.smul_apply, hm, smul_zero]))

variable {obj : n → Fin (l + 1)} {grade : n → ℤ} {t : ℤ}
    {M : Matrix n n ℝ} {a b : Fin (l + 1)}

theorem mem_matrixBlock_of_shift (h : M ∈ shift obj grade l t) :
    M ∈ matrixBlock obj (Fin.last l) 0 := by
  intro r c hrc
  obtain ⟨hr, hc, _⟩ := endpoints h r c hrc
  exact ⟨hr, hc⟩

section Projectors

variable [DecidableEq n]

/-- Identity on the chosen summand and zero on all others. -/
def projector (obj : n → Fin (l + 1)) (a : Fin (l + 1)) : Matrix n n ℝ :=
  Matrix.diagonal fun i => if obj i = a then 1 else 0

theorem projector_mem_matrixBlock (obj : n → Fin (l + 1)) (a : Fin (l + 1)) :
    projector obj a ∈ matrixBlock obj a a := by
  intro r c h
  by_cases hrc : r = c
  · subst c
    have hr : obj r = a := by
      by_contra hn
      exact h (by simp [projector, hn])
    exact ⟨hr, hr⟩
  · exact (h (Matrix.diagonal_apply_ne _ hrc)).elim

theorem projector_mem_shift (obj : n → Fin (l + 1)) (grade : n → ℤ) (a : Fin (l + 1)) :
    projector obj a ∈ shift obj grade 0 0 := by
  intro r c h
  have hrc : r = c := by
    by_contra hn
    exact h (Matrix.diagonal_apply_ne _ hn)
  simp [hrc]

variable [Fintype n]

theorem projector_mul_of_mem_matrixBlock (h : M ∈ matrixBlock obj a b) :
    projector obj a * M = M := by
  ext r c
  rw [projector, Matrix.diagonal_mul]
  by_cases hrc : M r c = 0
  · rw [hrc, mul_zero]
  · rw [ite_eq_left (h r c hrc).1, one_mul]

theorem mul_projector_of_mem_matrixBlock (h : M ∈ matrixBlock obj a b) :
    M * projector obj b = M := by
  ext r c
  rw [projector, Matrix.mul_diagonal]
  by_cases hrc : M r c = 0
  · rw [hrc, zero_mul]
  · rw [ite_eq_left (h r c hrc).2, mul_one]

theorem projector_mul_self (obj : n → Fin (l + 1)) (a : Fin (l + 1)) :
    projector obj a * projector obj a = projector obj a :=
  projector_mul_of_mem_matrixBlock (projector_mem_matrixBlock obj a)

theorem projector_mul_of_shift (h : M ∈ shift obj grade l t) :
    projector obj (Fin.last l) * M = M :=
  projector_mul_of_mem_matrixBlock (mem_matrixBlock_of_shift h)

theorem mul_projector_of_shift (h : M ∈ shift obj grade l t) :
    M * projector obj 0 = M :=
  mul_projector_of_mem_matrixBlock (mem_matrixBlock_of_shift h)

end Projectors

private theorem target_first (j : Counts k) (i : Fin (blocks j).length) (hi : i.val = 0) :
    Sum.elim id Fin.succ (input j i) = Fin.last k := by
  have h : ((blocks j).drop i.val).count true = k := by
    rw [hi, List.drop_zero, count_blocks]
  simp only [List.drop_eq_getElem_cons i.isLt, List.count_cons, beq_iff_eq] at h
  apply Fin.ext
  unfold input
  split
  · rename_i ht
    change (blocks j)[i.val] = true at ht
    rw [ite_eq_left ht] at h
    exact h
  · rename_i ht
    change (blocks j)[i.val] ≠ true at ht
    rw [ite_eq_right ht, add_zero] at h
    exact h

private theorem source_last (j : Counts k) (i : Fin (blocks j).length)
    (hi : i.val + 1 = (blocks j).length) : Sum.elim id Fin.castSucc (input j i) = 0 := by
  have h : Twist.rank (blocks j) i = 0 := by simp [Twist.rank, hi]
  apply Fin.ext
  unfold input
  split <;> exact h

variable [Fintype n] [DecidableEq n] {x : E}

/-- In a nonzero entry of a product the row comes from its first
factor and the column from its last factor. -/
private theorem orderedProduct_mem_matrixBlock {N : ℕ} {g : Fin N → E → Matrix n n ℝ}
    {u v : Fin N → Fin (l + 1)} (hN : 0 < N)
    (hg : ∀ i, g i x ∈ matrixBlock obj (u i) (v i))
    (hu : ∀ i : Fin N, i.val = 0 → u i = a)
    (hv : ∀ i : Fin N, i.val + 1 = N → v i = b) :
    orderedProduct g x ∈ matrixBlock obj a b := by
  cases N with
  | zero => exact (Nat.lt_irrefl 0 hN).elim
  | succ N =>
    intro r c h
    constructor
    · rw [orderedProduct, List.ofFn_succ, List.prod_cons, Matrix.mul_apply] at h
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact (hg 0 r i (left_ne_zero_of_mul hi)).1.trans (hu 0 rfl)
    · rw [orderedProduct, List.ofFn_succ', List.prod_concat, Matrix.mul_apply] at h
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact (hg (Fin.last N) i c (right_ne_zero_of_mul hi)).2.trans (hv _ rfl)

section Series

variable (m : Fin k → ℤ) (path : Fin (k + 1) → Fin (l + 1))
    {f : Input k → Forms E (Matrix n n ℝ) p}
    (hf : ∀ (i : Input k) (d : Fin (p + 1)) (z : Times p), z ∈ ordered p →
      ∀ v : Fin d.val → Times p, f i d (x, z) v ∈
        matrixBlock obj (path (Sum.elim id Fin.succ i)) (path (Sum.elim id Fin.castSucc i)))

include hf

theorem word_mem_matrixBlock (j : Counts k) :
    word m f j x ∈ matrixBlock obj (path (Fin.last k)) (path 0) := by
  cases p with
  | zero =>
    rw [word_zero, vertexTerm]
    split
    · rename_i hj
      let i : Fin (blocks j).length := ⟨0, by omega⟩
      have hz : (0 : Times 0) ∈ ordered 0 := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      have h := hf (input j i) 0 0 hz ![]
      rw [target_first j i rfl, source_last j i hj.symm] at h
      exact Submodule.smul_mem _ _ h
    · exact Submodule.zero_mem _
  | succ d =>
    rw [word_succ, blockTerm, fullWord]
    split
    · rename_i hj
      refine Submodule.sum_mem _ fun s _ => ?_
      rw [rawTerm]
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (integral_mem_submodule _ ?_))
      filter_upwards [ae_all_iff.mpr fun i : Fin (blocks j).length => ae_sampleTime_mem d i]
        with w hw
      unfold Raw.topValue
      refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
      unfold Raw.blockProduct
      exact orderedProduct_mem_matrixBlock hj
        (fun i => hf (input j i) (s i) _ (theta_mem_ordered (hw i).1 (hw i).2) _)
        (fun i hi => congrArg path (target_first j i hi))
        (fun i hi => congrArg path (source_last j i hi))
    · exact Submodule.zero_mem _

/-- Any list of objects in the ambient frame gives the prescribed endpoint block. -/
theorem series_mem_matrixBlock :
    series m f x ∈ matrixBlock obj (path (Fin.last k)) (path 0) :=
  tsum_mem (Submodule.isClosed_of_finiteDimensional _) (word_mem_matrixBlock m path hf)

end Series

/-- Structure insertions alone stay in the chosen object, also on an edge. -/
theorem object_series_mem_matrixBlock (m : Fin 0 → ℤ)
    {f : Input 0 → Forms E (Matrix n n ℝ) p}
    (hf : ∀ (d : Fin (p + 1)) (z : Times p), z ∈ ordered p →
      ∀ v : Fin d.val → Times p, f (.inl 0) d (x, z) v ∈ matrixBlock obj a a) :
    series m f x ∈ matrixBlock obj a a := by
  apply series_mem_matrixBlock m (fun _ => a)
  rintro (i | i)
  · rw [Fin.eq_zero i]
    exact hf
  · exact Fin.elim0 i

end GlobalResolutions.Kernel.Bar
