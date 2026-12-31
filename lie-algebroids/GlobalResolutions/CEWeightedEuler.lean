module

public import GlobalResolutions.CEContractionLaws
public import GlobalResolutions.CELowDegrees

@[expose] public section

/-!
# The weighted Euler identity

Multiplying a contraction by a letter of the same slot removes the
Koszul sign from its product rule.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (E : ℕ → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

variable (m : ℕ → ℕ) (u : ∀ i, Fin (m i) → E i) (l : ∀ i, Fin (m i) → (E i →ₗ[A] A))

/-- The sum of the slotwise Euler operators, weighted by generator degrees. -/
theorem weighted_euler
    (hu : ∀ i x, (∑ k, l i k x • u i k) = x)
    (n : ℕ) {x : Split A E} (hx : Homogeneous A E n x) :
    (∑ i : Fin n, degree i.val •
      ∑ k, symbol A E i.val (u i.val k) * contract A E i.val (l i.val k) x) = (n : ℤ) • x := by
  suffices h : ∀ {d : ℤ} {z : Split A E}, Homogeneous A E d z → d ≤ n →
      (∑ i : Fin n, degree i.val •
        ∑ k, symbol A E i.val (u i.val k) * contract A E i.val (l i.val k) z) = d • z from
    h hx le_rfl
  intro d z hz
  induction hz with
  | zero =>
    intro _
    simp only [map_zero, mul_zero, Finset.sum_const_zero, zsmul_zero]
  | coeff a =>
    intro _
    simp only [contract_coeff, mul_zero, Finset.sum_const_zero, zsmul_zero, zero_zsmul]
  | gen j v =>
    intro hj
    have hjn : j < n := by
      unfold degree at hj
      omega
    rw [Finset.sum_eq_single_of_mem (⟨j, hjn⟩ : Fin n) (Finset.mem_univ _)]
    · apply congrArg (degree j • ·)
      calc
        _ = ∑ k, symbol A E j (l j k v • u j k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [contract_symbol, map_smul, Algebra.smul_def, Algebra.commutes]
        _ = _ := by rw [← map_sum, hu]
    · intro i _ hi
      have hij : i.val ≠ j := fun h => hi (Fin.ext h)
      simp only [contract_symbol_ne A E i.val _ hij, mul_zero, Finset.sum_const_zero, zsmul_zero]
  | add _ _ ihx ihy =>
    intro hd
    simp only [map_add, mul_add, Finset.sum_add_distrib, zsmul_add, ihx hd, ihy hd]
  | @mul d e x y hx hy ihx ihy =>
    intro hde
    by_cases hd : d < 0
    · simp only [hx.neg hd, zero_mul, map_zero, mul_zero, Finset.sum_const_zero, zsmul_zero]
    by_cases he : e < 0
    · simp only [hy.neg he, mul_zero, map_zero, Finset.sum_const_zero, zsmul_zero]
    have h (i : ℕ) (k : Fin (m i)) :
        symbol A E i (u i k) * contract A E i (l i k) (x * y) =
          symbol A E i (u i k) * contract A E i (l i k) x * y +
            x * (symbol A E i (u i k) * contract A E i (l i k) y) := by
      rw [contract_mul A E i _ hx, mul_add, ← mul_assoc, mul_smul_comm, ← mul_assoc,
        symbol_comm A E i _ hx, smul_mul_assoc, ← mul_smul, koszul_sq, one_smul, mul_assoc x]
    rw [add_zsmul, ← smul_mul_assoc, ← mul_smul_comm, ← ihx (by omega), ← ihy (by omega)]
    simp only [h, Finset.sum_add_distrib, zsmul_add, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm]

end GlobalResolutions.Kernel.CE
