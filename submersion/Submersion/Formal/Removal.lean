module

public import Submersion.Formal.Image

/-!
# Exact formal removal with fixed columns

The formal multipliers lift simultaneously. Subtracting the
resulting smooth combination gives an exact syzygy, with every
entry in the extended base-flat ideal.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

variable {d q s : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a : Fin q → Base d} {c : Fin s → Fin q → Base d}

theorem Columns.formal (h : Columns a c) (B : Fin q → Joint d P)
    (rel : ∑ i, pointProjection _ P (a i) * B i = 0) :
    ∃ H : Fin s → Uniform (Fin d) P, ∀ i, jointMap d P (B i) =
      ∑ j, constant (Fin d) P (baseMap d (c j i)) * H j := by
  choose F eq using fun i ↦ germ_surjective _ (B i)
  have z : ∑ i, pointProjection _ P (a i) * germ (𝓝 0) (F i) = 0 := by
    simpa only [eq] using rel
  apply lift_uniform (F := fun i ↦ joint d P (F i)) _ _ univ_mem
    (fun i ↦ joint_regular (F i) univ)
  · intro i
    rw [← eq i, jointMap_germ]
    rfl
  filter_upwards [sliced_relation a F z] with y hy
  rw [← h.span] at hy
  exact span_columns.mp hy

theorem Columns.combination (h : Columns a c) (H : Fin s → Joint d P) :
    (∑ i, pointProjection _ P (a i) * ∑ j, pointProjection _ P (c j i) * H j) = 0 := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp_rw [← map_mul, ← Finset.sum_mul, ← map_sum, h.relation, map_zero, zero_mul]

variable [FiniteDimensional ℝ P]

theorem Columns.remove (h : Columns a c) (B : Fin q → Joint d P)
    (rel : ∑ i, pointProjection _ P (a i) * B i = 0) :
    ∃ (H : Fin s → Joint d P) (R : Fin q → Joint d P),
      (∀ i, B i = (∑ j, pointProjection _ P (c j i) * H j) + R i) ∧
      (∑ i, pointProjection _ P (a i) * R i) = 0 ∧ ∀ i, R i ∈ extended d P := by
  obtain ⟨u, eq⟩ := h.formal B rel
  choose H lift using fun j ↦ joint_surjective d P (u j)
  let R (i) := B i - ∑ j, pointProjection _ P (c j i) * H j
  refine ⟨H, R, fun i ↦ (add_sub_cancel _ _).symm, ?_, ?_⟩
  · simp only [R, mul_sub, Finset.sum_sub_distrib, rel, h.combination H, sub_zero]
  intro i
  rw [← uniform_kernel, RingHom.mem_ker]
  simp only [R, map_sub, map_sum, map_mul, compatible, eq, lift, sub_self]

/-- The number of columns is the minimum number of generators of the
Taylor image, chosen independently of the parameter and the joint relation. -/
theorem exact_formal_removal (a : Fin q → Base d) :
    ∃ c : Fin (count a) → Fin q → Base d, Columns a c ∧
      ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
        (B : Fin q → Joint d P), (∑ i, pointProjection _ P (a i) * B i) = 0 →
        ∃ (H : Fin (count a) → Joint d P) (R : Fin q → Joint d P),
          (∀ i, B i = (∑ j, pointProjection _ P (c j i) * H j) + R i) ∧
          (∑ i, pointProjection _ P (a i) * R i) = 0 ∧ ∀ i, R i ∈ extended d P := by
  obtain ⟨c, h⟩ := minimal_columns a
  exact ⟨c, h, fun _ _ _ _ ↦ h.remove⟩

end Submersion.Formal
