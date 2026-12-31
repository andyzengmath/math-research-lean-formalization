module

public import HolFol.Derivations

/-!
# Commutators of combinations of commuting derivations

The commutator of two combinations of commuting derivations is a combination of these derivations.
The file contains the formula for its coefficients.
-/

@[expose] public section

noncomputable section

open HolFol

namespace Resolution

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {ι : Type*} [Fintype ι]

/-- The coefficients of the commutator of two combinations of commuting derivations `D`. -/
def frameBracket (D : ι → Derivation k R R) (u v : ι → R) : ι → R :=
  fun a ↦ ∑ b, (u b * D b (v a) - v b * D b (u a))

theorem lie_sum_smul {D : ι → Derivation k R R} (comm : ∀ a b, ⁅D a, D b⁆ = 0) (u v : ι → R) :
    ⁅∑ a, u a • D a, ∑ a, v a • D a⁆ = ∑ a, frameBracket D u v a • D a := by
  have h (a b : ι) : ⁅u a • D a, v b • D b⁆ =
      (u a * D a (v b)) • D b - (v b * D b (u a)) • D a := by
    rw [smul_lie_derivation, LieRinehartRing.leibniz_smul_right, Derivation.bracket_eq_fun, comm,
      smul_zero, zero_add, smul_smul, _root_.smul_apply, smul_eq_mul]
  simp only [sum_lie, lie_sum, h, Finset.sum_sub_distrib, frameBracket, sub_smul, Finset.sum_smul]
  congr 1
  exact Finset.sum_comm

end Resolution
