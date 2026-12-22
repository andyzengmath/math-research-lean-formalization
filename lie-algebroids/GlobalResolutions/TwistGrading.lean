module

public import GlobalResolutions.TwistComponents
public import GlobalResolutions.TwistDegrees
public import GlobalResolutions.TwistMatrix
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

/-!
# The output block and degree of a framed twisted series

In a homogeneous frame of the direct sum, an entry of a structure form
stays in its own summand. A morphism entry moves up one summand. On a
word contributing in simplex degree d + 1 the sum of the form degrees
is the length plus d. The two resulting shifts survive the shuffle sum,
integration and summation over the block lengths.
-/

open MeasureTheory
open scoped Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.Twist.Grading

open TimeShuffle

variable {n E : Type*} [Fintype n] {k d : ℕ} {obj : n → Fin (k + 1)} {grade : n → ℤ}

/-- Each structure component has its diagonal block, and the component
of the morphism indexed by a has target a + 1 and source a. Internal
degree is total degree minus form degree. Only the values on the
closed simplex at the specified external parameter enter this condition. -/
def InputSupport (obj : n → Fin (k + 1)) (grade : n → ℤ) (m : Fin k → ℤ)
    (f : Components (Input k) E (Matrix n n ℝ) d) (x : E) : Prop :=
  ∀ (i : Input k) (a : Fin (d + 2)) (z : Times (d + 1)), z ∈ ordered (d + 1) →
    ∀ (v : Fin a.val → Times (d + 1)) (r c : n), f i a (x, z) v r c ≠ 0 →
      obj r = Sum.elim id Fin.succ i ∧ obj c = Sum.elim id Fin.castSucc i ∧
        grade r - grade c = Sum.elim (fun _ => (1 : ℤ)) m i - a.val

private theorem integral_mem_shift {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → Matrix n n ℝ} {s t : ℤ} (h : ∀ᵐ y ∂μ, F y ∈ shift obj grade s t) :
    (∫ y, F y ∂μ) ∈ shift obj grade s t := by
  by_cases hF : (∫ y, F y ∂μ) = 0
  · rw [hF]
    exact Submodule.zero_mem _
  intro r c hn
  let e : Matrix n n ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ r c)
  by_contra hc
  apply hn
  change e (∫ y, F y ∂μ) = 0
  refine (e.integral_comp_comm (Integrable.of_integral_ne_zero hF)).symm.trans ?_
  refine integral_eq_zero_of_ae (h.mono fun y hy => ?_)
  change F y r c = 0
  by_contra he
  exact hc (hy r c he)

private def step (j : Fin (k + 1) → ℕ) (i : Fin (blocks j).length) : ℤ :=
  if isMap (blocks j) i = true then 1 else 0

private theorem sum_step (j : Fin (k + 1) → ℕ) : (∑ i, step j i) = k := by
  have hc := (card_maps (blocks j)).trans (count_blocks j)
  rw [Finset.card_filter] at hc
  simp only [step]
  exact_mod_cast hc

variable {m : Fin k → ℤ} {x : E} {f : Components (Input k) E (Matrix n n ℝ) d}

private theorem input_mem_shift (hf : InputSupport obj grade m f x)
    (j : Fin (k + 1) → ℕ) (i : Fin (blocks j).length) (a : Fin (d + 2))
    {z : Times (d + 1)} (hz : z ∈ ordered (d + 1)) (v : Fin a.val → Times (d + 1)) :
    f (input j i) a (x, z) v ∈ shift obj grade (step j i) (slotDegree j m i - a.val) := by
  intro r c h
  obtain ⟨hr, hc, hg⟩ := hf _ _ _ hz v r c h
  rw [hr, hc, slotDegree_input]
  refine ⟨?_, hg⟩
  rw [step, ← distinguished_input]
  cases input j i <;> simp [distinguished]

private theorem sum_degrees (j : Fin (k + 1) → ℕ)
    (a : Fin (blocks j).length → Fin (d + 2))
    (ha : ∑ i, (a i).val = (blocks j).length + d) :
    (∑ i, (slotDegree j m i - (a i).val)) = (∑ i, m i) - k - d := by
  have hs := sum_slotDegree_sub_one j m
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ha]
  omega

variable [DecidableEq n]

/-- Every integrated homogeneous component has the full object shift
and the expected internal degree, including the vanishing profiles. -/
theorem rawTerm_mem_shift (hf : InputSupport obj grade m f x)
    (j : Fin (k + 1) → ℕ) (a : Fin (blocks j).length → Fin (d + 2)) :
    rawTerm f (input j) (slotDegree j m) (chi j m) a x ∈
      shift obj grade k ((∑ i, m i) - k - d) := by
  by_cases hz : rawTerm f (input j) (slotDegree j m) (chi j m) a x = 0
  · rw [hz]
    exact Submodule.zero_mem _
  have ha := (rawTerm_support _ _ _ _ _ _ hz).2
  rw [rawTerm, ← sum_degrees (m := m) j a ha, ← sum_step j]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (integral_mem_shift ?_))
  filter_upwards [ae_all_iff.mpr fun i : Fin (blocks j).length => ae_sampleTime_mem d i]
    with w hw
  unfold Raw.topValue
  refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
  unfold Raw.blockProduct
  refine orderedProduct_mem_shift fun i => ?_
  exact input_mem_shift hf j i (a i) (theta_mem_ordered (hw i).1 (hw i).2) _

theorem fullWord_mem_shift (hf : InputSupport obj grade m f x) (j : Fin (k + 1) → ℕ) :
    fullWord f (input j) (slotDegree j m) (chi j m) x ∈
      shift obj grade k ((∑ i, m i) - k - d) := by
  unfold fullWord
  split
  · exact Submodule.sum_mem _ fun a _ => rawTerm_mem_shift hf j a
  · exact Submodule.zero_mem _

/-- In output simplex degree d + 1, the framed series takes values in
the (k, 0) block of internal degree ∑ m − k − d. -/
theorem block_support (hf : InputSupport obj grade m f x) (r c : n)
    (h : (∑' j : Fin (k + 1) → ℕ,
      fullWord f (input j) (slotDegree j m) (chi j m) x) r c ≠ 0) :
    obj r = Fin.last k ∧ obj c = 0 ∧ grade r - grade c = (∑ i, m i) - k - d := by
  refine endpoints ?_ r c h
  exact tsum_mem (Submodule.isClosed_of_finiteDimensional _) (fullWord_mem_shift hf)

end GlobalResolutions.Kernel.Twist.Grading
