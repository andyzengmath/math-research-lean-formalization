module

public import GlobalResolutions.TwistInsertions
public import GlobalResolutions.TwistSigns

@[expose] public section

/-!
# Degrees and signs of homogeneous Taylor inputs

The number of morphisms in the suffix identifies the coefficient at each
slot. Subtracting the chosen form degree from its total degree gives the
integer grading used in the matrix crossings.
-/

namespace GlobalResolutions.Kernel.Twist

/-- The left summand labels the structure forms `A₀, …, Aₖ`.
The right summand labels each morphism by its source. -/
abbrev Input (k : ℕ) := Fin (k + 1) ⊕ Fin k

variable {k d : ℕ} (j : Fin (k + 1) → ℕ) (m : Fin k → ℤ)

/-- The morphism slots are distinguished in every form degree. -/
def distinguished : Input k → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

/-- The input appearing at position `i` of the block word. -/
def input (i : Fin (blocks j).length) : Input k :=
  if h : isMap (blocks j) i = true then
    .inr ⟨rank (blocks j) i, by simpa only [count_blocks] using rank_lt (blocks j) i h⟩
  else
    .inl ⟨rank (blocks j) i, by
      apply Nat.lt_succ_of_le
      simpa only [count_blocks] using rank_le (blocks j) i⟩

theorem distinguished_input (i : Fin (blocks j).length) :
    distinguished (input j i) = isMap (blocks j) i := by
  cases h : isMap (blocks j) i <;> simp [input, h, distinguished]

theorem slotDegree_input (i : Fin (blocks j).length) :
    slotDegree j m i = Sum.elim (fun _ => (1 : ℤ)) m (input j i) := by
  unfold slotDegree input
  split <;> rfl

variable (r : Fin (blocks j).length → Fin (d + 1))

/-- The form at slot `i` has ordinary degree `r i + 1`. -/
def internalDegree (i : Fin (blocks j).length) : ℤ :=
  slotDegree j m i - ((r i).val + 1 : ℕ)

theorem internalDegree_add_surplus (i : Fin (blocks j).length) :
    internalDegree j m r i + (r i).val = slotDegree j m i - 1 := by
  unfold internalDegree
  omega

/-- In output simplex degree `d + 1`, the total cochain degree is
one plus the sum of the suspended morphism degrees. -/
theorem sum_internalDegree (hr : ∑ i, (r i).val = d) :
    (∑ i, internalDegree j m r i) = (∑ a, m a) - (k : ℤ) - (d : ℤ) := by
  have h := sum_slotDegree_sub_one j m
  simp_rw [← internalDegree_add_surplus j m r] at h
  rw [Finset.sum_add_distrib, ← Nat.cast_sum, hr, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  omega

/-- Splitting each total degree into its form and matrix degrees recovers
the unsuspension exponent of the original morphism word plus χ. -/
theorem insertion_unsuspension :
    unsuspension (fun i => (r i).val) (internalDegree j m r) =
      (∑ a : Fin k, (a.val : ℤ) * (m a - 1)) + chi j m := by
  unfold unsuspension
  simp_rw [internalDegree_add_surplus]
  exact weighted_slotDegree_sub_one j m

/-- The additional sign in the ordered integral comes from forms-first
braiding and unsuspension of the original morphisms. -/
theorem insertion_phase :
    (-1 : ℝ) ^ phase (fun i => (r i).val) (internalDegree j m r) (chi j m) =
      (-1 : ℝ) ^ conjugateSign (fun i => (r i).val) (internalDegree j m r) *
        (-1 : ℝ) ^ (∑ a : Fin k, (a.val : ℤ) * (m a - 1)) :=
  phase_braiding _ _ _ (insertion_unsuspension j m r)

/-- On edges, object words have no extra sign beyond the scalar Chen sign. -/
theorem phase_edge (j : Fin 1 → ℕ) (m : Fin 0 → ℤ) (r : Fin (blocks j).length → Fin 1) :
    phase (fun i => (r i).val) (internalDegree j m r) (chi j m) = 0 := by
  rw [phase, insertion_unsuspension]
  simp [suspendedMatrixSign, chi]

end GlobalResolutions.Kernel.Twist
