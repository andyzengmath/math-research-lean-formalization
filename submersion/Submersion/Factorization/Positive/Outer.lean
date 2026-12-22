module

public import Submersion.Factorization.Gram

/-!
# A nonzero positive rank-one operator is a real outer product
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

open Module
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem outer (A : H →L[ℝ] H)
    (symm : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (pos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ)
    (rank : finrank ℝ (LinearMap.range A.toLinearMap) = 1) :
    ∃ w : H, w ≠ 0 ∧ ∀ x, A x = ⟪w, x⟫_ℝ • w := by
  obtain ⟨v, nv, line⟩ := finrank_eq_one_iff'.mp rank
  have nz : v.val ≠ 0 := fun z ↦ nv (Subtype.ext z)
  have p := real_inner_self_pos.mpr nz
  have span (x : H) : ∃ c : ℝ, A x = c • v.val := by
    obtain ⟨c, h⟩ := line ⟨A x, x, rfl⟩
    exact ⟨c, congrArg Subtype.val h.symm⟩
  obtain ⟨α, e⟩ := span v.val
  have nn := pos v.val
  rw [e, real_inner_smul_left] at nn
  have n : α ≠ 0 := by
    obtain ⟨x, hx⟩ := v.property
    change A x = v.val at hx
    intro z
    have g := symm x v.val
    rw [hx, e, z, zero_smul, inner_zero_right] at g
    exact p.ne' g
  have ap := lt_of_le_of_ne (nonneg_of_mul_nonneg_left nn p) n.symm
  let q := α / ⟪v.val, v.val⟫_ℝ
  have qp : 0 < q := div_pos ap p
  refine ⟨√q • v.val, smul_ne_zero (Real.sqrt_pos.mpr qp).ne' nz, ?_⟩
  intro x
  obtain ⟨c, hc⟩ := span x
  have h := symm x v.val
  rw [hc, e, real_inner_smul_left, real_inner_smul_right, real_inner_comm v.val x] at h
  rw [hc, real_inner_smul_left, smul_smul, mul_right_comm, ← sq, Real.sq_sqrt qp.le]
  congr 1
  unfold q
  rw [div_mul_eq_mul_div, eq_div_iff p.ne']
  exact h

end Submersion.Factorization.Positive
