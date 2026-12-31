module

public import GlobalResolutions.InsertAssignment
public import GlobalResolutions.RaisedInversions

@[expose] public section

/-!
# The signed sum over marked arguments

A missing axis determines an argument in the enlarged assignment.
Its alternating sign splits off after reindexing the product sum.
-/

open scoped Classical

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N m : ℕ} {q : Fin N → ℕ} {A : Type*}
    [AddCommMonoid A] [Module ℝ A]

/-- Move the axis being differentiated inside the chosen row, with the
ordinary prefix degree outside the sum over enlarged assignments. -/
theorem sum_inserted (i : Fin N) (r : ℕ)
    (F : Fin (N + m + 1) → Assignment q m → A)
    (G : Assignment (raised q i) (m + 1) → Fin (q i + 1) → A)
    (h : ∀ a e u b, Inserts i a e u b → F a e = G u b) :
    (∑ a : Fin (N + m + 1), (-1 : ℝ) ^ a.val •
      ∑ e : SortedAssignment q m, shuffleWeight r e.val • F a e.val) =
      (-1 : ℝ) ^ (∑ j ∈ Finset.Iio i, q j) •
        ∑ u : SortedAssignment (raised q i) (m + 1), shuffleWeight r u.val •
          ∑ b : Fin (q i + 1), (-1 : ℝ) ^ b.val • G u.val b := by
  let s := (-1 : ℝ) ^ (∑ j ∈ Finset.Iio i, q j)
  let left (p : Fin (N + m + 1) × SortedAssignment q m) :=
    ((-1 : ℝ) ^ p.1.val * shuffleWeight r p.2.val) • F p.1 p.2.val
  let right (p : SortedAssignment (raised q i) (m + 1) × Fin (q i + 1)) :=
    (s * shuffleWeight r p.1.val * (-1 : ℝ) ^ p.2.val) • G p.1.val p.2
  have he : (∑ p, left p) = ∑ p, right p := by
    apply Fintype.sum_equiv (insertEquiv q m i)
    rintro ⟨a, e⟩
    have ins := insertEquiv_spec i a e
    dsimp only [left, right, s]
    rw [h _ _ _ _ ins, ins.weight e.property (insertEquiv q m i (a, e)).1.property r]
  simp only [Fintype.sum_prod_type, left, right, s] at he
  simpa only [Finset.smul_sum, ← mul_smul, ← mul_assoc] using he

end GlobalResolutions.Kernel.TimeShuffle.Raw
