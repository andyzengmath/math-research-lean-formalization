module

public import GlobalResolutions.BarZeroFormFaces

@[expose] public section

/-!
# Proper cuts through a word with a zero-form morphism

The cut index counts morphisms on the right. A factor containing the
marked morphism can survive only in arity one. At each end this singles
out one cut, while an interior mark kills all products.
-/

open CategoryTheory
open scoped Simplicial
open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ClosedSlot

variable {p k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {x : E}

theorem frontSeries_zero (m : Fin k → ℤ) {f : Input k → Forms E A p}
    (a : Fin (k + 1)) (i : Fin k) (h : ZeroFormAt (f (.inr i)) x)
    (hi : a.val ≤ i.val) (ha : 2 ≤ k - a.val) : frontSeries m f x a = 0 := by
  let j : Fin (k - a.val) := ⟨i.val - a.val, by omega⟩
  have e : frontInput a (.inr j) = .inr i :=
    congrArg Sum.inr (Fin.ext (Nat.sub_add_cancel hi))
  unfold frontSeries
  apply faceSeries_zeroForm_higher _ j _ ha
  rw [e]
  exact h

theorem backSeries_zero (m : Fin k → ℤ) {f : Input k → Forms E A p}
    (a : Fin (k + 1)) (i : Fin k) (h : ZeroFormAt (f (.inr i)) x)
    (hi : i.val < a.val) (ha : 2 ≤ a.val) : backSeries m f x a = 0 := by
  unfold backSeries
  exact faceSeries_zeroForm_higher _ ⟨i.val, hi⟩ h ha

/-- The exponent of the cut isolating a degree-zero target morphism. -/
theorem target_exponent (m : Fin (k + 2) → ℤ) (hm : m (Fin.last (k + 1)) = 0) :
    cutExponent m (Fin.last k).succ.castSucc = (k : ℤ) := by
  have he : frontDegrees m (Fin.last k).succ.castSucc = 0 := by
    funext i
    have hi := i.isLt
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at hi
    exact (congrArg m (Fin.ext (by simp; omega))).trans hm
  rw [cutExponent, he]
  simp [outputDegree]

variable [Raw.Coeff A]

/-- The proper-cut sum in the positive-arity Taylor equation. -/
def properCuts (m : Fin (k + 1) → ℤ) (f : Input (k + 1) → Forms E A p) (x : E) :
    Raw.Cochain (Δ[p] : SSet.{0}) A :=
  ∑ i : Fin k, koszul (cutExponent m i.succ.castSucc) •
    (frontSeries m f x i.succ.castSucc * backSeries m f x i.succ.castSucc)

theorem properCuts_one (m : Fin 1 → ℤ) (f : Input 1 → Forms E A p) (x : E) :
    properCuts m f x = 0 := by simp [properCuts]

theorem properCuts_source (m : Fin (k + 2) → ℤ) {f : Input (k + 2) → Forms E A p}
    (h : ZeroFormAt (f (.inr 0)) x) :
    properCuts m f x = frontSeries m f x (0 : Fin (k + 1)).succ.castSucc *
      backSeries m f x (0 : Fin (k + 1)).succ.castSucc := by
  rw [properCuts, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp [cutExponent]
  · intro j _ hj
    have hv : j.val ≠ 0 := fun e => hj (Fin.ext e)
    rw [backSeries_zero m _ 0 h (by simp) (by simp; omega), mul_zero, smul_zero]

theorem properCuts_target (m : Fin (k + 2) → ℤ) {f : Input (k + 2) → Forms E A p}
    (h : ZeroFormAt (f (.inr (Fin.last (k + 1)))) x) (hm : m (Fin.last (k + 1)) = 0) :
    properCuts m f x = koszul (k : ℤ) •
      (frontSeries m f x (Fin.last k).succ.castSucc *
        backSeries m f x (Fin.last k).succ.castSucc) := by
  rw [properCuts, Finset.sum_eq_single_of_mem (Fin.last k) (Finset.mem_univ _)]
  · rw [target_exponent m hm]
  · intro j _ hj
    have hv : j.val ≠ k := fun e => hj (Fin.ext e)
    rw [frontSeries_zero m _ _ h (by simp; omega) (by simp; omega), zero_mul, smul_zero]

theorem properCuts_interior (m : Fin (k + 3) → ℤ) {f : Input (k + 3) → Forms E A p}
    (i : Fin (k + 1)) (h : ZeroFormAt (f (.inr i.succ.castSucc)) x) :
    properCuts m f x = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hij : j.val ≤ i.val
  · rw [frontSeries_zero m _ _ h (by simp [hij]) (by simp; omega), zero_mul, smul_zero]
  · rw [backSeries_zero m _ _ h (by simp; omega) (by simp; omega), mul_zero, smul_zero]

end GlobalResolutions.Kernel.Bar.ClosedSlot
