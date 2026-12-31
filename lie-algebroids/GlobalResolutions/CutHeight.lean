module

public import GlobalResolutions.CutDegreeSupport
public import GlobalResolutions.CutTrace

@[expose] public section

/-!
# Support of the upper height sum

Each cut allows at most one height. In the two extreme cuts
this must be the first or the last height, respectively.
-/

open Set GlobalResolutions.Kernel.Upper

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

open Cut

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i))
    (s : ℕ) (x : E) {j j' : Fin (m + 1)} {k : Fin (n + 2)}

theorem upperProduct_support (h : upperProduct f s x j k ≠ 0) :
    prefixSurplus q k.val = (j.val : ℤ) ∧
      surplus q - prefixSurplus q k.val = ((m - j.val : ℕ) : ℤ) :=
  support_of_productOfEq_ne_zero (split_length k) (split_length j) f s x h

theorem upperProduct_unique_height (h : upperProduct f s x j k ≠ 0)
    (h' : upperProduct f s x j' k ≠ 0) : j = j' :=
  Fin.ext (Int.ofNat_inj.mp
    ((upperProduct_support f s x h).1.symm.trans (upperProduct_support f s x h').1))

/-- Before slot i the one-based common vertex equals one plus the prefix degree. -/
theorem upperProduct_vertex (i : Fin (n + 1)) (h : upperProduct f s x j i.castSucc ≠ 0) :
    (j.val : ℤ) + 1 = 1 + suspendedPrefix q i := by
  have hj := (upperProduct_support f s x h).1
  rw [Fin.val_castSucc, prefixSurplus_val] at hj
  rw [hj, add_comm]

theorem upperProduct_first (h : upperProduct f s x j 0 ≠ 0) : j = 0 := by
  have hj := (upperProduct_support f s x h).1
  simp only [Fin.val_zero, prefixSurplus_zero] at hj
  exact Fin.ext (Int.ofNat_inj.mp hj.symm)

theorem upperProduct_last (h : upperProduct f s x j (Fin.last (n + 1)) ≠ 0) : j = Fin.last m := by
  have hj := (upperProduct_support f s x h).2
  rw [Fin.val_last, prefixSurplus_end, sub_self] at hj
  apply Fin.ext
  rw [Fin.val_last]
  omega

theorem upperCut_support [CompleteSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P)
    (h : upperCut theta f s x j k ≠ 0) :
    prefixSurplus q k.val = (j.val : ℤ) ∧
      surplus q - prefixSurplus q k.val = ((m - j.val : ℕ) : ℤ) := by
  rw [upperCut_eq_product hf hx] at h
  exact upperProduct_support f s x h

end GlobalResolutions.Kernel.TimeShuffle.Raw
