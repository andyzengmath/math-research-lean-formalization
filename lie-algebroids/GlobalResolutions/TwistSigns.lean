module

public import GlobalResolutions.KernelTop
public import Mathlib.Data.Int.ModEq

@[expose] public section

/-!
# Matrix signs for the twisted kernel

At each positive-degree slot, `r i` is the form degree minus one and
`q i` is the integer degree of its matrix. The matrix order is the order
of the factors in the word. The argument below compares the forms-first
braiding, the two suspension conventions and the extra phase of the
ordered integral in Section 9.
-/

open MeasureTheory
open scoped Classical

noncomputable section

namespace GlobalResolutions.Kernel.Twist

open TimeShuffle

variable {N : ℕ} (r : Fin N → ℕ) (q : Fin N → ℤ)

/-- Collect suspended scalar forms in front of the matrices. -/
def suspendedMatrixSign : ℤ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, q i * (r j : ℤ)

/-- In the unsuspended convention, matrix i crosses the entire degree of form j. -/
def matrixSign : ℤ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, q i * ((r j : ℤ) + 1)

/-- Exponent obtained by forms-first braiding and the AAS suspension identification.
The output form degree is the sum of the input form degrees plus one minus N. -/
def conjugateSign : ℤ :=
  (∑ i, ((r i : ℤ) + 1 + 1) * q i) +
    (∑ i, ∑ j ∈ Finset.Ioi i, (r i : ℤ) * q j) +
    ((∑ i, ((r i : ℤ) + 1)) + 1 - N + 1) * ∑ i, q i

private theorem total_product (u v : Fin N → ℤ) :
    (∑ i, u i) * (∑ i, v i) = (∑ i, u i * v i) +
      (∑ i, ∑ j ∈ Finset.Ioi i, u i * v j) + ∑ i, ∑ j ∈ Finset.Ioi i, v i * u j := by
  simp only [← Finset.filter_lt_eq_Ioi, Finset.sum_filter]
  have swap : (∑ i, ∑ j, if i < j then v i * u j else 0) =
      ∑ i, ∑ j, if j < i then u i * v j else 0 := by
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [swap, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have diagonal : u i * v i = ∑ j, if i = j then u i * v j else 0 := by simp
  rw [Finset.mul_sum, diagonal, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, h.not_gt]
  · subst j
    simp
  · simp [h, h.ne', h.not_gt]

/-- The three braiding terms in the manuscript have the suspended matrix sign. -/
theorem conjugateSign_modEq :
    conjugateSign r q ≡ suspendedMatrixSign r q [ZMOD 2] := by
  have first : (∑ i, ((r i : ℤ) + 1 + 1) * q i) =
      (∑ i, (r i : ℤ) * q i) + 2 * ∑ i, q i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_assoc, add_mul, one_add_one_eq_two]
  have last : ((∑ i, ((r i : ℤ) + 1)) + 1 - N + 1) =
      (∑ i, (r i : ℤ)) + 2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    omega
  unfold conjugateSign suspendedMatrixSign Int.ModEq
  rw [first, last, add_mul, total_product (fun i => (r i : ℤ)) q]
  omega

/-- Every suspended degree contributes once for each later slot. -/
def unsuspension : ℤ :=
  ∑ i, ((N - (i.val + 1) : ℕ) : ℤ) * (q i + r i)

/-- Contribution from the suspended scalar forms alone. -/
def scalarUnsuspension : ℕ :=
  ∑ i, (N - (i.val + 1)) * r i

theorem chenExponent_eq :
    chenExponent r = (∑ i, (r i + 1)) + scalarUnsuspension r := by
  rw [chenExponent, Finset.sum_add_distrib]
  rfl

/-- The change in the matrix exponent is exactly the contribution of the
internal degrees to unsuspension. -/
theorem unsuspension_identity :
    suspendedMatrixSign r q + unsuspension r q = matrixSign r q + scalarUnsuspension r := by
  unfold suspendedMatrixSign unsuspension matrixSign scalarUnsuspension
  rw [Nat.cast_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const, Fin.card_Ioi,
    nsmul_eq_mul, Nat.cast_mul, Nat.sub_sub, Nat.add_comm 1, add_assoc]

/-- Extra exponent relative to the suspended scalar Chen kernel. Subtracting
the insertion contribution restores the original morphism word's exponent.
Reduce modulo two before converting to a natural number. -/
def phase (χ : ℤ) : ℕ :=
  ((suspendedMatrixSign r q + unsuspension r q - χ) % 2).toNat

theorem phase_of_insertion (χ : ℤ) {original : ℤ}
    (h : unsuspension r q = original + χ) :
    (phase r q χ : ℤ) ≡ suspendedMatrixSign r q + original [ZMOD 2] := by
  unfold phase Int.ModEq
  rw [h]
  omega

/-- Starting from the forms-first braid and unsuspending the original
morphisms gives exactly the sign chosen for the inserted word. -/
theorem phase_braiding (χ : ℤ) {original : ℤ}
    (h : unsuspension r q = original + χ) :
    (-1 : ℝ) ^ phase r q χ = (-1 : ℝ) ^ conjugateSign r q * (-1 : ℝ) ^ original := by
  have hmod := (phase_of_insertion r q χ h).trans
    ((conjugateSign_modEq r q).symm.add (Int.ModEq.refl original))
  unfold Int.ModEq at hmod
  rw [← zpow_natCast, ← zpow_add₀ (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0))]
  simp only [neg_one_zpow_eq_ite, Int.even_iff, hmod]

/-- In the unsuspended matrix convention, the extra phase removes the scalar
prefix sign and includes the matrix crossings and the insertion sign. -/
theorem phase_modEq (χ : ℤ) :
    (phase r q χ : ℤ) ≡ (scalarUnsuspension r : ℤ) + matrixSign r q + χ [ZMOD 2] := by
  unfold phase Int.ModEq
  rw [unsuspension_identity]
  omega

/-- The Chen and matrix phases together leave the ordinary scalar sign
with the unsuspended matrix crossings and the insertion sign. -/
theorem sign_phase (χ : ℤ) :
    (-1 : ℝ) ^ (chenExponent r + phase r q χ) =
      (-1 : ℝ) ^ χ * (-1 : ℝ) ^ matrixSign r q * (-1 : ℝ) ^ (∑ i, (r i + 1)) := by
  have hz : (-1 : ℝ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h := phase_modEq r q χ
  unfold Int.ModEq at h
  have hmod : ((↑(chenExponent r + phase r q χ) : ℤ) % 2) =
      (χ + matrixSign r q + (↑(∑ i, (r i + 1)) : ℤ)) % 2 := by
    rw [chenExponent_eq]
    omega
  rw [← zpow_natCast, ← zpow_natCast (-1 : ℝ) (∑ i, (r i + 1)),
    ← zpow_add₀ hz, ← zpow_add₀ hz]
  simp only [neg_one_zpow_eq_ite, Int.even_iff, hmod]

variable {I E A : Type*} {d : ℕ} [NormedRing A] [NormedAlgebra ℝ A] {deg : I → ℕ}
    (f : ∀ i, Coefficient E A d (deg i)) (l : Fin N → I)

/-- The shuffle inversions and the ordered matrix product are the same
on the two sides of the suspension comparison. -/
theorem topValue_phase (q : Fin N → ℤ) (χ : ℤ) (x : E) (t : Times N × Times d) :
    topValue f l (chenExponent (deg ∘ l) + phase (deg ∘ l) q χ) x t =
      (-1 : ℝ) ^ χ • (-1 : ℝ) ^ matrixSign (deg ∘ l) q •
        topValue f l (∑ i, (deg (l i) + 1)) x t := by
  simp only [topValue, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : Increasing e
  · simp only [he, ↓reduceIte]
    rw [pow_add, sign_phase, pow_add]
    simp only [mul_smul, Function.comp_apply]
  · simp [he]

/-- The phase for a signed word gives the unsuspended scalar integral
multiplied by the insertion and matrix signs in that order. -/
theorem integral_phase (q : Fin N → ℤ) (χ : ℤ) (x : E) :
    (∫ t, topValue f l (chenExponent (deg ∘ l) + phase (deg ∘ l) q χ) x t ∂measure N d) =
      (-1 : ℝ) ^ χ • (-1 : ℝ) ^ matrixSign (deg ∘ l) q •
        ∫ t, topValue f l (∑ i, (deg (l i) + 1)) x t ∂measure N d := by
  simp_rw [topValue_phase]
  rw [integral_smul, integral_smul]

end GlobalResolutions.Kernel.Twist
