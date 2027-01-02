module

public import Resolution.Algebra.Hilbert
public import Resolution.Quadratic.Complex
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# The Hilbert series of the quadratic-orbit foliation

For a family `B` of quadratic forms on `ℝⁿ` the anchor maps the bivectors with polynomial
coefficients to vertical polynomial vector fields. A bivector with constant coefficients has weight
zero. Over a parameter `s` at which the corank of `B` is at most one, the exterior complex `⋀² ← ⋀³
← ⋯ ← ⋀ⁿ` resolves the image of the anchor, and `⋀ᵖ` has weight `p - 2`. So the dimension `h_d` of
the part of weight `d` of this image is an alternating sum of numbers of monomials, and

`∑ h_d Tᵈ = (∑_{p = 2}^{n} (-1)ᵖ⁻² (n choose p) Tᵖ⁻²) / (1 - T)ⁿ`.

This is the Hilbert series in the proof of Theorem 9.1 of the paper. It is the same for all
parameters `s` at which the corank is at most one.

* `quadraticComplex_hilbertSeries`: the Hilbert series of the quadratic-orbit foliation, multiplied
  by `(1 - T)ⁿ`.
* `quadraticComplex_hilbert_eq`: the coefficients are `h_d = (d + 1) (n + d choose d + 2)`.
* `quadraticComplex_hilbert_of_neg`: the image of the anchor has no elements of negative weight, so
  the series contains the dimensions of all its parts.

The rank condition is used only at the parameter `s`, and the symmetry of `B` is not used.
-/

@[expose] public section

noncomputable section

open MvPolynomial TopologicalSpace
open scoped Matrix PowerSeries

namespace Resolution

/-! ### The image of the anchor -/

section Quadratic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {n : ℕ}
  {B : Matrix (Fin n) (Fin n) (smoothOn V)} {s : V}

/-- The dimension of the weight-`D` part of the image of the anchor is the alternating sum of the
numbers of the monomials of weight `D` in the terms `⋀², ⋀³, …, ⋀ⁿ`, which have the weights
`0, 1, …, n - 2`. -/
theorem quadraticComplex_hilbert_eq_sum (hB : n ≤ (B.map (evalAt s)).rank + 1) (D : ℤ) :
    (hilbert ((quadraticComplex B).weight 1) (((quadraticComplex B).d 0).map (fibre s)) D : ℤ) =
      ∑ i ∈ Finset.range (n - 1),
        (-1) ^ i * (Fintype.card (Slot n (fun _ : Fin (n.choose (i + 2)) ↦ (i : ℤ)) D) : ℤ) := by
  refine ((quadraticComplex B).hilbert_eq_sum (quadraticComplex_fibreExact_of_rank hB) D).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  have weight : (quadraticComplex B).weight (i + 1) =
      fun _ : Fin (n.choose (i + 2)) ↦ (i : ℤ) := by
    funext a
    change ((i + 1 : ℕ) : ℤ) - 1 = i
    push_cast
    ring
  rw [weight]
  rfl

/-- **The Hilbert series of the quadratic-orbit foliation** (proof of Theorem 9.1). Let the corank
of the matrix `B(s)` be at most one. The image of the anchor in the vertical polynomial vector
fields over the parameter `s` is graded by the weight, where a bivector with constant coefficients
has weight zero. Let `h_d` be the dimension of the part of weight `d`. Then `(1 - T)ⁿ ∑ h_d Tᵈ =
∑_{p = 2}^{n} (-1)ᵖ⁻² (n choose p) Tᵖ⁻²`. -/
theorem quadraticComplex_hilbertSeries (hB : n ≤ (B.map (evalAt s)).rank + 1) :
    (1 - PowerSeries.X) ^ n * PowerSeries.mk (fun d : ℕ ↦ (hilbert ((quadraticComplex B).weight 1)
        (((quadraticComplex B).d 0).map (fibre s)) d : ℤ)) =
      ∑ p ∈ Finset.Icc 2 n, (-1) ^ (p - 2) * (n.choose p : ℤ⟦X⟧) * PowerSeries.X ^ (p - 2) := by
  have eq : PowerSeries.mk (fun d : ℕ ↦ (hilbert ((quadraticComplex B).weight 1)
        (((quadraticComplex B).d 0).map (fibre s)) d : ℤ)) =
      ∑ i ∈ Finset.range (n - 1), ((-1 : ℤ) ^ i) • PowerSeries.mk (fun d : ℕ ↦
        (Fintype.card (Slot n (fun _ : Fin (n.choose (i + 2)) ↦ (i : ℤ)) d) : ℤ)) := by
    ext d
    rw [PowerSeries.coeff_mk, quadraticComplex_hilbert_eq_sum hB, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, PowerSeries.coeff_mk, smul_eq_mul]
  rw [eq, Finset.mul_sum]
  refine Finset.sum_nbij' (· + 2) (· - 2) (fun i hi ↦ ?_) (fun p hp ↦ ?_) (fun i _ ↦ by simp)
    (fun p hp ↦ ?_) fun i _ ↦ ?_
  · rw [Finset.mem_range] at hi
    exact Finset.mem_Icc.mpr (by lia)
  · rw [Finset.mem_Icc] at hp
    exact Finset.mem_range.mpr (by lia)
  · rw [Finset.mem_Icc] at hp
    lia
  · rw [mul_smul_comm, one_sub_pow_mul_mk_card_slot_const, zsmul_eq_mul, Nat.add_sub_cancel,
      mul_assoc]
    push_cast
    rfl

/-- The product of `T²` and the generating function of the numbers `(d + 1) (m + 1 + d choose d +
2)` is `1 - (1 - (m + 1) T) / (1 - T)ᵐ⁺¹`. -/
private theorem X_sq_mul_mk_closed (m : ℕ) :
    PowerSeries.X ^ 2 *
        PowerSeries.mk (fun d : ℕ ↦ (((d + 1) * (m + 1 + d).choose (d + 2) : ℕ) : ℤ)) =
      ((m + 1 : ℕ) : ℤ⟦X⟧) * (PowerSeries.X * (PowerSeries.invOneSubPow ℤ (m + 1)).val) -
        (PowerSeries.invOneSubPow ℤ (m + 1)).val + 1 := by
  ext i
  rw [PowerSeries.coeff_X_pow_mul', map_add, map_sub, PowerSeries.coeff_natCast_mul,
    PowerSeries.coeff_one]
  obtain _ | _ | d := i
  · simp [coeff_invOneSubPow]
  · rw [zero_add, show PowerSeries.coeff 1 (PowerSeries.X *
      (PowerSeries.invOneSubPow ℤ (m + 1)).val) = _ from PowerSeries.coeff_succ_X_mul 0 _,
      coeff_invOneSubPow, coeff_invOneSubPow]
    simp
  · rw [PowerSeries.coeff_succ_X_mul, coeff_invOneSubPow, coeff_invOneSubPow]
    have next := congrArg (Nat.cast (R := ℤ)) (Nat.choose_succ_right_eq (m + 1 + d) (d + 1))
    rw [show m + 1 + d - (d + 1) = m by lia] at next
    rw [show m + 1 + (d + 1) - 1 = m + 1 + d by lia,
      show m + 1 + (d + 1 + 1) - 1 = m + 1 + d + 1 by lia,
      Nat.choose_succ_succ (m + 1 + d) (d + 1), ite_eq_left (by lia), ite_eq_right (by lia),
      PowerSeries.coeff_mk, show d + 1 + 1 - 2 = d by lia]
    push_cast at next ⊢
    linear_combination next

/-- The generating function of the numbers `(d + 1) (n + d choose d + 2)`. -/
private theorem one_sub_pow_mul_mk_closed (n : ℕ) :
    (1 - PowerSeries.X) ^ n *
        PowerSeries.mk (fun d : ℕ ↦ (((d + 1) * (n + d).choose (d + 2) : ℕ) : ℤ)) =
      ∑ p ∈ Finset.Icc 2 n, (-1) ^ (p - 2) * (n.choose p : ℤ⟦X⟧) * PowerSeries.X ^ (p - 2) := by
  obtain _ | m := n
  · ext d
    simp [Nat.choose_eq_zero_of_lt (show d < d + 2 by lia)]
  refine mul_left_cancel₀ (pow_ne_zero 2 PowerSeries.X_ne_zero) ?_
  have left : PowerSeries.X ^ 2 * ((1 - PowerSeries.X) ^ (m + 1) * PowerSeries.mk
      (fun d : ℕ ↦ (((d + 1) * (m + 1 + d).choose (d + 2) : ℕ) : ℤ))) =
        ((m + 1 : ℕ) : ℤ⟦X⟧) * PowerSeries.X - 1 + (1 - PowerSeries.X) ^ (m + 1) := by
    rw [mul_left_comm, X_sq_mul_mk_closed]
    linear_combination (((m + 1 : ℕ) : ℤ⟦X⟧) * PowerSeries.X - 1) *
      one_sub_pow_mul_invOneSubPow (m + 1)
  have right : (1 - PowerSeries.X : ℤ⟦X⟧) ^ (m + 1) =
      1 - ((m + 1 : ℕ) : ℤ⟦X⟧) * PowerSeries.X + PowerSeries.X ^ 2 * ∑ p ∈ Finset.Icc 2 (m + 1),
        (-1) ^ (p - 2) * ((m + 1).choose p : ℤ⟦X⟧) * PowerSeries.X ^ (p - 2) := by
    rw [sub_eq_neg_add, add_pow, ← Finset.sum_range_add_sum_Ico _ (show 2 ≤ m + 1 + 1 by lia),
      Finset.sum_range_succ, Finset.sum_range_one, Finset.mul_sum]
    congr 1
    · simp
      ring
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hp).1
      rw [Nat.add_sub_cancel, one_pow, mul_one, neg_pow, pow_add, pow_add]
      ring
  rw [left, right]
  ring

/-- **The Hilbert function of the quadratic-orbit foliation.** If the corank of `B(s)` is at most
one, the part of weight `d` of the image of the anchor over the parameter `s` has the dimension
`(d + 1) (n + d choose d + 2)`. -/
theorem quadraticComplex_hilbert_eq (hB : n ≤ (B.map (evalAt s)).rank + 1) (d : ℕ) :
    hilbert ((quadraticComplex B).weight 1) (((quadraticComplex B).d 0).map (fibre s)) d =
      (d + 1) * (n + d).choose (d + 2) := by
  have same := (quadraticComplex_hilbertSeries hB).trans (one_sub_pow_mul_mk_closed n).symm
  have cancel := congrArg ((PowerSeries.invOneSubPow ℤ n).val * ·) same
  simp only [← mul_assoc, mul_comm _ ((1 - PowerSeries.X : ℤ⟦X⟧) ^ n),
    one_sub_pow_mul_invOneSubPow, one_mul] at cancel
  have coefficient := congrArg (PowerSeries.coeff d) cancel
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk] at coefficient
  exact_mod_cast coefficient

/-- The image of the anchor has no elements of negative weight. This holds for every family `B`. -/
theorem quadraticComplex_hilbert_of_neg {D : ℤ} (hD : D < 0) :
    hilbert ((quadraticComplex B).weight 1) (((quadraticComplex B).d 0).map (fibre s)) D = 0 := by
  have homogeneous : Homogeneous ((quadraticComplex B).weight 0) ((quadraticComplex B).weight 1)
      (((quadraticComplex B).d 0).map (fibre s)) := ((quadraticComplex B).homogeneous 0).map _
  -- there are no bivectors of negative weight
  have : IsEmpty (Slot n ((quadraticComplex B).weight 1) D) := ⟨fun x ↦ by
    have weight : (x.1.2.degree : ℤ) = D - (((1 : ℕ) : ℤ) - 1) := x.2
    lia⟩
  rw [hilbert_eq_rank homogeneous D]
  exact Nat.le_zero.mp ((Matrix.rank_le_card_width _).trans_eq Fintype.card_eq_zero)

end Quadratic

end Resolution
