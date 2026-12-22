module

public import GlobalResolutions.TwistComponents
public import GlobalResolutions.TwistDegrees
public import GlobalResolutions.EdgeKernel

@[expose] public section

/-!
# The twisted object series on an edge

Only the one-form component contributes to a nonempty object word.
Reversing time cancels the scalar sign, leaving the factors in the
order of the original word. The identity edge is a separate term.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace GlobalResolutions.Kernel.Twist

open TimeShuffle

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (f : Components (Input 0) E A 0)

/-- Evaluate the connection on the positive unit tangent at the reversed time. -/
def edgeFactor (x : E) (s : ℝ) : A :=
  f (.inl 0) 1 (x, fun _ => 1 - s) (fun _ => 1)

private theorem object_input (j : Fin 1 → ℕ) :
    input j = fun _ => .inl 0 := by
  funext i
  cases input j i with
  | inl a => rw [Fin.eq_zero a]
  | inr a => exact Fin.elim0 a

/-- The complete homogeneous degree expansion on an edge reduces to one
ordered integral of the connection. -/
theorem fullWord_edge (j : Fin 1 → ℕ) (m : Fin 0 → ℤ) (hj : 0 < j 0) (x : E) :
    fullWord f (input j) (slotDegree j m) (chi j m) x =
      ∫ t, orderedProduct (fun i y => edgeFactor f y (t.1 i)) x ∂measure (j 0) 0 := by
  have hslot : slotDegree j m = fun _ => 1 := by
    funext i
    rw [slotDegree_input, object_input]
    rfl
  have hχ : chi j m = 0 := by simp [chi]
  have hN : (blocks j).length = j 0 := by simp [blocks]
  rw [object_input, hslot, hχ, hN, fullWord, ite_eq_left hj,
    Fintype.sum_eq_single (fun _ => (1 : Fin 2))]
  · simp only [rawTerm, zpow_zero, one_smul, Fin.val_one, Nat.cast_one, sub_self,
      Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    let c : Unit → Coefficient E A 0 0 := fun _ => f (.inl 0) 1
    let l : Fin (j 0) → Unit := fun _ => ()
    have hsign : chenExponent (fun _ : Fin (j 0) => 0) = j 0 := by simp [chenExponent]
    refine integral_congr_ae ?_
    filter_upwards [topValue_edge_ae c l] with t ht
    rw [hsign] at ht
    exact (Raw.topValue_succ (r := fun _ : Unit => 0) c l (j 0) x t).trans (ht x)
  · intro a ha
    by_contra h
    have hp := (rawTerm_support _ _ _ _ a x h).1
    apply ha
    funext i
    exact Fin.eq_one_of_ne_zero (a i) (hp i)

variable [CompleteSpace A]

/-- A constant edge connection gives the power in the exponential series. -/
theorem fullWord_edge_const (j : Fin 1 → ℕ) (m : Fin 0 → ℤ) (hj : 0 < j 0)
    (x : E) (X : A) (h : ∀ s ∈ Icc (0 : ℝ) 1, edgeFactor f x s = X) :
    fullWord f (input j) (slotDegree j m) (chi j m) x =
      ((j 0).factorial : ℝ)⁻¹ • X ^ (j 0) := by
  rw [fullWord_edge f j m hj]
  calc
    _ = ∫ _ in domain (j 0) 0, X ^ (j 0) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem ((measurable_ordered (j 0)).prod (measurable_cube 0))]
        with t ht
      have hc : (fun i => edgeFactor f x (t.1 i)) = fun _ => X := by
        funext i
        exact h _ (ht.1.1 i (mem_univ i))
      simp only [orderedProduct, hc, List.ofFn_const, List.prod_replicate]
    _ = _ := by
      rw [setIntegral_const, measureReal_def, domain_volume, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]

theorem fullWord_edge_zero (j : Fin 1 → ℕ) (m : Fin 0 → ℤ) (hj : 0 < j 0)
    (x : E) (h : ∀ s ∈ Icc (0 : ℝ) 1, edgeFactor f x s = 0) :
    fullWord f (input j) (slotDegree j m) (chi j m) x = 0 := by
  rw [fullWord_edge_const f j m hj x 0 h, zero_pow hj.ne', smul_zero]

/-- At zero connection the identity one-cochain supplies the entire edge. -/
theorem object_edge_zero (m : Fin 0 → ℤ) (x : E)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, edgeFactor f x s = 0) :
    1 + (∑' j : Fin 1 → ℕ, fullWord f (input j) (slotDegree j m) (chi j m) x) = 1 := by
  have vanishes (j : Fin 1 → ℕ) : fullWord f (input j) (slotDegree j m) (chi j m) x = 0 := by
    by_cases hj : 0 < j 0
    · exact fullWord_edge_zero f j m hj x h
    · rw [fullWord, ite_eq_right (by simpa only [blocks, List.length_replicate] using hj)]
  simp only [vanishes, tsum_zero, add_zero]

end GlobalResolutions.Kernel.Twist
