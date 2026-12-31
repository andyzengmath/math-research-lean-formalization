module

public import GlobalResolutions.BalancedModule

@[expose] public section

/-!
# Parity and the square of a degree-one derivation

Parity accounts for the sign in the Leibniz rule on a sum of homogeneous
elements. Anticommutation with parity cancels the two cross terms when
the derivation acts twice.
-/

namespace GlobalResolutions.Kernel.CE

variable {R : Type*} [Ring R] [Algebra ℝ R] (γ : Balanced.RingGrade R)

theorem parity_mul (x y : R) :
    γ.grade.parity (x * y) = γ.grade.parity x * γ.grade.parity y := by
  induction x using γ.grade.induction with
  | add u v hu hv => simp only [add_mul, map_add, hu, hv]
  | hom i x hx =>
    induction y using γ.grade.induction with
    | add u v hu hv => simp only [mul_add, map_add, hu, hv]
    | hom j y hy =>
      rw [γ.grade.parity_of_mem (γ.mul_mem hx hy), γ.grade.parity_of_mem hx,
        γ.grade.parity_of_mem hy, smul_mul_assoc, mul_smul_comm, smul_smul, koszul_add]

theorem parity_twice (x : R) : γ.grade.parity (γ.grade.parity x) = x := by
  induction x using γ.grade.induction with
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | hom i x hx =>
    rw [γ.grade.parity_of_mem hx, map_zsmul, γ.grade.parity_of_mem hx,
      smul_smul, koszul_sq, one_smul]

variable (D : R →ₗ[ℝ] R)
    (degree : ∀ {i : ℤ} {x : R}, x ∈ γ.grade.part i → D x ∈ γ.grade.part (i + 1))
    (leibniz : ∀ {i : ℤ} {x : R}, x ∈ γ.grade.part i → ∀ y,
      D (x * y) = D x * y + koszul i • (x * D y))

include leibniz in
theorem leibniz_mixed (x y : R) :
    D (x * y) = D x * y + γ.grade.parity x * D y := by
  induction x using γ.grade.induction with
  | hom i x hx => rw [leibniz hx, γ.grade.parity_of_mem hx, smul_mul_assoc]
  | add u v hu hv =>
    simp only [add_mul, map_add, hu, hv]
    exact add_add_add_comm _ _ _ _

include degree in
theorem parity_anticommute (x : R) : D (γ.grade.parity x) = -γ.grade.parity (D x) := by
  induction x using γ.grade.induction with
  | add u v hu hv => simp only [map_add, hu, hv, neg_add]
  | hom i x hx =>
    rw [γ.grade.parity_of_mem hx, map_zsmul, γ.grade.parity_of_mem (degree hx),
      koszul_add_one, neg_smul, neg_neg]

include degree leibniz in
theorem square_leibniz (x y : R) :
    D (D (x * y)) = D (D x) * y + x * D (D y) := by
  rw [leibniz_mixed γ D leibniz x y, map_add, leibniz_mixed γ D leibniz (D x),
    leibniz_mixed γ D leibniz (γ.grade.parity x), parity_twice,
    parity_anticommute γ D degree, neg_mul, add_assoc, add_neg_cancel_left]

end GlobalResolutions.Kernel.CE
