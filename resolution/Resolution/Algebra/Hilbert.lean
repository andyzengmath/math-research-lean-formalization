module

public import Resolution.Algebra.Graded
public import Mathlib.RingTheory.PowerSeries.WellKnown
import Resolution.Algebra.Minors
import Mathlib.Data.Sym.Card

/-!
# Hilbert functions of exact complexes of graded free modules

If a complex of graded free modules over polynomials is exact over a parameter, the dimensions of
the graded parts of the image of its first differential are alternating sums of numbers of monomials
(`GradedComplex.hilbert_eq_sum`). In `k` frame vectors of weight `w` over the polynomials in `c`
variables there are `k` times `c + (d - w) - 1` choose `d - w` monomials of weight `d ≥ w`
(`card_slot_const`), and their generating function is `k Xʷ / (1 - X)ᶜ`
(`one_sub_pow_mul_mk_card_slot_const`).
-/

@[expose] public section

noncomputable section

open MvPolynomial TopologicalSpace
open scoped Matrix PowerSeries

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c : ℕ}

/-- If a complex of graded free modules is exact over the parameter `s`, the dimension of the
weight-`D` part of the image of the first differential is the alternating sum of the numbers of the
monomials of weight `D` in the terms `F₁, F₂, …`. -/
theorem GradedComplex.hilbert_eq_sum (K : GradedComplex V c) {s : V} (exact : K.FibreExact s)
    (D : ℤ) :
    (hilbert (K.weight 1) ((K.d 0).map (fibre s)) D : ℤ) =
      ∑ i ∈ Finset.range K.length,
        (-1) ^ i * (Fintype.card (Slot c (K.weight (i + 1)) D) : ℤ) := by
  have homogeneous (i : ℕ) :
      Homogeneous (K.weight i) (K.weight (i + 1)) ((K.d i).map (fibre s)) :=
    (K.homogeneous i).map _
  let r (i : ℕ) : ℤ := (slotMatrix (K.weight i) (K.weight (i + 1)) ((K.d i).map (fibre s)) D).rank
  have step (i : ℕ) : r i + r (i + 1) = Fintype.card (Slot c (K.weight (i + 1)) D) :=
    (Nat.cast_add _ _).symm.trans (congrArg Nat.cast (rank_add_rank_of_exact
      ((exact_iff_slotMatrix (homogeneous i) (homogeneous (i + 1))).mp (exact i) D)))
  have partial_sum (m : ℕ) : r 0 = ∑ i ∈ Finset.range m,
      (-1) ^ i * (Fintype.card (Slot c (K.weight (i + 1)) D) : ℤ) + (-1) ^ m * r m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, ← step m, pow_succ]
      ring
  have last : r K.length = 0 := by
    have : IsEmpty (Slot c (K.weight (K.length + 1)) D) :=
      ⟨fun x ↦ (Fin.cast (K.rank_eq_zero _ K.length.lt_succ_self) x.1.1).elim0⟩
    have none := step K.length
    rw [Fintype.card_eq_zero] at none
    have nonneg (i : ℕ) : 0 ≤ r i := Int.natCast_nonneg _
    have := nonneg K.length
    have := nonneg (K.length + 1)
    lia
  rw [hilbert_eq_rank (homogeneous 0) D]
  refine (partial_sum K.length).trans ?_
  rw [last, mul_zero, add_zero]

/-- The number of the monomials of weight `d` in `k` frame vectors of weight `w` over the
polynomials in `c` variables. It is `k` times the binomial coefficient `c + (d - w) - 1` choose
`d - w` if `w ≤ d`, and zero otherwise. -/
theorem card_slot_const (c k w d : ℕ) :
    Fintype.card (Slot c (fun _ : Fin k ↦ (w : ℤ)) d) =
      if w ≤ d then k * (c + (d - w) - 1).choose (d - w) else 0 := by
  split_ifs with h
  · -- the monomials of degree `d - w` are the multisets of `d - w` variables
    have e : Slot c (fun _ : Fin k ↦ (w : ℤ)) d ≃ Fin k × Sym (Fin c) (d - w) :=
      (Equiv.subtypeProdEquivSigmaSubtype fun _ (m : Fin c →₀ ℕ) ↦ (m.degree : ℤ) = d - w).trans <|
        (Equiv.sigmaEquivProd _ _).trans <| .prodCongrRight fun _ ↦
          (Equiv.subtypeEquivRight fun m ↦ by change _ ↔ m.degree = d - w; lia).trans
            (Sym.equivNatSum (Fin c) (d - w)).symm
    rw [Fintype.card_congr e, Fintype.card_prod, Sym.card_sym_eq_choose, Fintype.card_fin,
      Fintype.card_fin]
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun x ↦ by have := x.2; lia⟩

/-- The coefficients of `(1 - X)⁻ᶜ`. -/
theorem coeff_invOneSubPow (c m : ℕ) :
    PowerSeries.coeff m (PowerSeries.invOneSubPow ℤ c).val = ((c + m - 1).choose m : ℤ) := by
  obtain _ | c := c
  · rw [PowerSeries.invOneSubPow_zero, Units.val_one, PowerSeries.coeff_one]
    obtain _ | m := m
    · simp
    · rw [ite_eq_right m.succ_ne_zero, Nat.choose_eq_zero_of_lt (by lia), Nat.cast_zero]
  · rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      show c + 1 + m - 1 = c + m by lia, Nat.choose_symm_add]

/-- The power series `(1 - X)ᶜ` and `(1 - X)⁻ᶜ` are inverse to each other. -/
theorem one_sub_pow_mul_invOneSubPow (c : ℕ) :
    (1 - PowerSeries.X) ^ c * (PowerSeries.invOneSubPow ℤ c).val = 1 := by
  rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℤ c, Units.inv_val]

/-- The numbers of the monomials in `k` frame vectors of weight `w` over the polynomials in `c`
variables have the generating function `k Xʷ / (1 - X)ᶜ`. -/
theorem one_sub_pow_mul_mk_card_slot_const (c k w : ℕ) :
    (1 - PowerSeries.X) ^ c *
        PowerSeries.mk (fun d : ℕ ↦ (Fintype.card (Slot c (fun _ : Fin k ↦ (w : ℤ)) d) : ℤ)) =
      (k : ℤ⟦X⟧) * PowerSeries.X ^ w := by
  have eq : PowerSeries.mk (fun d : ℕ ↦
      (Fintype.card (Slot c (fun _ : Fin k ↦ (w : ℤ)) d) : ℤ)) =
        (PowerSeries.invOneSubPow ℤ c).val * ((k : ℤ⟦X⟧) * PowerSeries.X ^ w) := by
    ext d
    rw [PowerSeries.coeff_mk, card_slot_const, mul_comm (PowerSeries.invOneSubPow ℤ c).val,
      mul_assoc, PowerSeries.coeff_natCast_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [coeff_invOneSubPow]
  rw [eq, ← mul_assoc, one_sub_pow_mul_invOneSubPow, one_mul]

end Resolution
