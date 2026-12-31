module

public import GlobalResolutions.CutAssignment
public import GlobalResolutions.WordExponent

@[expose] public section

/-!
# Degree support on the two sides of a cut

Each time consumes one ordinary degree. The resulting suspended
degree counts the required heights and can be negative for words
containing zero-forms.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Cut

variable {N l r : ℕ}

/-- Total suspended degree, including the contribution −1 of each zero-form. -/
def surplus (q : Fin N → ℕ) : ℤ := ∑ i, ((q i : ℤ) - 1)

theorem surplus_eq (q : Fin N → ℕ) : surplus q = (↑(∑ i, q i) : ℤ) - N := by
  simp [surplus, Finset.sum_sub_distrib]

theorem surplus_eq_iff (q : Fin N → ℕ) (d : ℕ) :
    surplus q = (d : ℤ) ↔ ∑ i, q i = N + d := by
  rw [surplus_eq]
  omega

theorem surplus_split (q : Fin (l + r) → ℕ) :
    surplus q = surplus (frontDegree q) + surplus (backDegree q) :=
  Fin.sum_univ_add (fun i => (q i : ℤ) - 1)

/-- The prefix sum also applies to a cut after the final slot. -/
theorem surplus_front (q : Fin (l + r) → ℕ) :
    surplus (frontDegree q) = ∑ i : Fin (l + r) with i.val < l, ((q i : ℤ) - 1) := by
  rw [Finset.sum_filter, Fin.sum_univ_add]
  simp [surplus, frontDegree]

theorem suspendedPrefix_eq_front (q : Fin (l + r) → ℕ) (i : Fin (l + r)) (hi : i.val = l) :
    suspendedPrefix q i = surplus (frontDegree q) := by
  rw [surplus_front, suspendedPrefix, ← Finset.filter_gt_eq_Iio]
  simp only [Fin.lt_def, hi]

theorem surplus_front_of_eq (q : Fin N → ℕ) (hn : l + r = N) :
    surplus (frontDegree (q ∘ Fin.cast hn)) =
      ∑ i : Fin N with i.val < l, ((q i : ℤ) - 1) := by
  subst N
  exact surplus_front q

/-- With the total degree fixed, either side's degree condition determines the other. -/
theorem surplus_front_iff_back (q : Fin (l + r) → ℕ) {a b : ℕ}
    (h : (∑ i, q i) = l + r + (a + b)) :
    surplus (frontDegree q) = (a : ℤ) ↔ surplus (backDegree q) = (b : ℤ) := by
  have ht := (surplus_eq_iff q (a + b)).mpr h
  rw [surplus_split] at ht
  omega

theorem degree_front_iff_back (q : Fin (l + r) → ℕ) {a b : ℕ}
    (h : (∑ i, q i) = l + r + (a + b)) :
    (∑ i, frontDegree q i) = l + a ↔ (∑ i, backDegree q i) = r + b := by
  rw [← surplus_eq_iff, ← surplus_eq_iff]
  exact surplus_front_iff_back q h

end GlobalResolutions.Kernel.TimeShuffle.Raw.Cut
