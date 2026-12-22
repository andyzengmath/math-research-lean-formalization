module

public import GlobalResolutions.BarCutLabels

@[expose] public section

/-!
# Suspensions and the sign at a cut

Use the simultaneous negatives of the two bar differentials in
Section 9. Unsuspend the original morphism word once. A cut then
uses the two inserted words, the sign of the binary bar component
and the graded cup product from Section 7.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {k : ℕ} (m : Fin k → ℤ)

/-- The exponent for the k input morphisms alone, in descending slot order. -/
def bare : ℤ := ∑ i, (i.val : ℤ) * (m i - 1)

/-- Exponent for the full word including all structure insertions. -/
def inserted (j : Counts k) : ℤ :=
  ∑ i, (((blocks j).length - (i.val + 1) : ℕ) : ℤ) * (slotDegree j m i - 1)

theorem inserted_eq (j : Counts k) : inserted m j = bare m + chi j m :=
  weighted_slotDegree_sub_one j m

/-- Total degree of the unsuspended output. -/
def outputDegree : ℤ := 1 + ∑ i, (m i - 1)

theorem outputDegree_eq (j : Counts k) :
    1 + (∑ i, (slotDegree j m i - 1)) = outputDegree m := by
  rw [sum_slotDegree_sub_one]
  rfl

variable (a : Fin (k + 1))

def frontDegrees (i : Fin (k - a.val)) : ℤ := m ⟨i.val + a.val, by omega⟩

def backDegrees (i : Fin a.val) : ℤ := m ⟨i.val, by omega⟩

/-- The front factor of total degree t and simplex degree p has internal
degree t − p. The last term accounts for crossing the back q-form. -/
def cutSign (p q : ℕ) : ℤ :=
  let t := outputDegree (frontDegrees m a)
  bare m + bare (frontDegrees m a) + bare (backDegrees m a) + t + (t - p) * q

/-- After extracting the two ordinary twist signs, no individual block
length appears in the exponent left over at a cut. -/
theorem cutSign_eq (p q : ℕ) (j : Counts (k - a.val)) (l : Counts a.val) :
    let f := frontDegrees m a
    let g := backDegrees m a
    let t := 1 + ∑ i, (slotDegree j f i - 1)
    bare m + inserted f j + inserted g l + t + (t - p) * q =
      cutSign m a p q + chi j f + chi l g := by
  dsimp only [cutSign]
  rw [inserted_eq, inserted_eq, outputDegree_eq]
  omega

end GlobalResolutions.Kernel.Bar
