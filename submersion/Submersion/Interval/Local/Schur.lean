module

public import Submersion.Interval.Assembly

/-!
# Rank reduction with one nonzero scalar entry

Keep the original Hilbert domain for the Schur complement. Subtracting
a multiple of the chosen input vector gives the required lift through
the hyperplane where the pivot row vanishes.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {d n : ℕ}
  (i : Fin (d+1)) (w : H) (A : Rows H (d+1))

theorem rank_drop (p : A i w ≠ 0) (Y : Rows H d)
    (lift : ∀ u, ∃ v : H, A i v = 0 ∧ ∀ j, Y j u = A (i.succAbove j) v) :
    rowRank Y < rowRank A := by
  let T := (ContinuousLinearMap.pi A).toLinearMap
  let P : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  let Q : (Fin (d+1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    LinearMap.pi fun j ↦ LinearMap.proj (i.succAbove j)
  let K := LinearMap.range T ⊓ LinearMap.ker P
  have lt : K < LinearMap.range T := by
    refine lt_of_le_of_ne inf_le_left fun e ↦ ?_
    have h : T w ∈ K := e.symm ▸ LinearMap.mem_range_self T w
    exact p h.2
  have sub : LinearMap.range (ContinuousLinearMap.pi Y).toLinearMap ≤ K.map Q := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨v, hv, eq⟩ := lift u
    exact ⟨T v, ⟨LinearMap.mem_range_self T v, hv⟩, funext fun j ↦ (eq j).symm⟩
  exact ((Submodule.finrank_mono sub).trans (Submodule.finrank_map_le Q K)).trans_lt
    (Submodule.finrank_lt_finrank_of_lt lt)

def pivot : H →L[ℝ] ℝ := (A i w)⁻¹ • A i

def schur : Rows H d := fun j ↦ A (i.succAbove j) - A (i.succAbove j) w • pivot i w A

theorem schur_apply (j : Fin d) (u : H) :
    schur i w A j u = A (i.succAbove j) u - A (i.succAbove j) w * pivot i w A u := rfl

theorem pivot_apply (p : A i w ≠ 0) (u : H) : A i w * pivot i w A u = A i u :=
  mul_inv_cancel_left₀ p _

theorem schur_lift (p : A i w ≠ 0) (u : H) :
    ∃ v : H, A i v = 0 ∧ ∀ j, schur i w A j u = A (i.succAbove j) v := by
  refine ⟨u - pivot i w A u • w, ?_, fun j ↦ ?_⟩
  · rw [map_sub, map_smul, smul_eq_mul, mul_comm, pivot_apply i w A p, sub_self]
  · rw [schur_apply, map_sub, map_smul, smul_eq_mul, mul_comm]

theorem schur_rank (p : A i w ≠ 0) : rowRank (schur i w A) < rowRank A :=
  rank_drop i w A p _ (schur_lift i w A p)

def left (D : Mat d n) : Mat (d+1) (n+1) :=
  fun j ↦ Fin.cons (A j w) (i.insertNth (α := fun _ ↦ Fin n → ℝ) 0 D j)

def right (L : Rows H n) : Rows H (n+1) := Fin.cons (pivot i w A) L

theorem restore_product (p : A i w ≠ 0) (D : Mat d n) (L : Rows H n)
    (prod : ∀ u j, schur i w A j u = ∑ k, D j k * L k u) (u : H) :
    ∀ j, A j u = ∑ k, left i w A D j k * right i w A L k u := by
  rw [Fin.forall_iff_succAbove i]
  constructor
  · rw [Fin.sum_univ_succ]
    simp [left, right, pivot_apply i w A p]
  · intro j
    rw [Fin.sum_univ_succ]
    simp only [left, right, Fin.cons_zero, Fin.cons_succ, Fin.insertNth_apply_succAbove,
      ← prod u j, schur_apply]
    ring

theorem restore_image (p : A i w ≠ 0) (D : Mat d n)
    (im : ∀ k, ∃ u : H, ∀ j, D j k = schur i w A j u) :
    ∀ k, ∃ v : H, ∀ j, left i w A D j k = A j v := by
  rw [Fin.forall_fin_succ]
  refine ⟨⟨w, fun _ ↦ rfl⟩, fun k ↦ ?_⟩
  obtain ⟨u, hu⟩ := im k
  obtain ⟨v, hv, eq⟩ := schur_lift i w A p u
  refine ⟨v, ?_⟩
  rw [Fin.forall_iff_succAbove i]
  simp [left, hv, hu, eq]

end Submersion.Interval.Local
