module

public import Submersion.Interval.Local.Prepared

/-!
# Schur reduction without division by the monic polynomial

Multiplying through by the pivot gives a residual operator on the
original Hilbert space. Its lift remains valid at the roots. Lower-rank
columns can therefore be used in the reconstruction at those points.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {d n : ℕ} (i : Fin (d+1)) (w : H) (X : Rows H (d+1))

def tail : Rows H d := fun j ↦ X (i.succAbove j)

def residual (u h : ℝ) : Rows H d := fun j ↦
  h • tail i X j - tail i X j w • (u • X i)

theorem residual_apply (u h : ℝ) (j : Fin d) (v : H) :
    residual i w X u h j v = h * X (i.succAbove j) v -
      X (i.succAbove j) w * (u * X i v) := rfl

theorem residual_lift {u h : ℝ} (monic : h = u * X i w) (v : H) :
    ∃ v' : H, X i v' = 0 ∧ ∀ j, residual i w X u h j v = X (i.succAbove j) v' := by
  refine ⟨h • v - (u * X i v) • w, ?_, fun j ↦ ?_⟩
  · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, monic]
    ring
  · rw [residual_apply, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring

def columns (D : Mat d n) : Mat d (n+1) :=
  fun j ↦ Fin.cons (X (i.succAbove j) w) (D j)

def rows (u : ℝ) (L : Rows H n) : Rows H (n+1) := Fin.cons (u • X i) L

theorem compatible {u h : ℝ} {D : Mat d n} {L : Rows H n}
    (prod : ∀ v j, residual i w X u h j v = ∑ k, D j k * L k v) :
    Compatible h (columns i w X D) (rows i X u L) (tail i X) := by
  intro v j
  rw [Fin.sum_univ_succ]
  simp only [columns, rows, Fin.cons_zero, Fin.cons_succ, ← prod v j, residual_apply]
  change h * X (i.succAbove j) v = X (i.succAbove j) w * (u * X i v) +
    (h * X (i.succAbove j) v - X (i.succAbove j) w * (u * X i v))
  ring

def recover (v : ℝ) (A : Mat (n+1) (n+1)) (C : Mat d (n+1)) : Mat (d+1) (n+1) :=
  i.insertNth (α := fun _ ↦ Fin (n+1) → ℝ) (fun j ↦ v * A 0 j) C

variable {u v h : ℝ} {D : Mat d n} {L : Rows H n} {A : Mat (n+1) (n+1)}
  {C : Mat d (n+1)} {R : Rows H (n+1)}

theorem recovered_product (cancel : v*u = 1)
    (red : Reduction h (columns i w X D) (rows i X u L) (tail i X) A C R) (y : H) :
    ∀ j, X j y = ∑ k, recover i v A C j k * R k y := by
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp only [recover, Fin.insertNth_apply_same, mul_assoc, ← Finset.mul_sum, ← red.top y 0]
    change X i y = v * (u * X i y)
    rw [← mul_assoc, cancel, one_mul]
  · intro j
    simp only [recover, Fin.insertNth_apply_succAbove, ← red.bottom y j]
    rfl

theorem recovered_image (monic : h = u * X i w) (cancel : v*u = 1)
    (im : ∀ k, ∃ y, ∀ j, D j k = residual i w X u h j y)
    (red : Reduction h (columns i w X D) (rows i X u L) (tail i X) A C R) :
    ∀ k, ∃ y, ∀ j, recover i v A C j k = X j y := by
  have lift (k) : ∃ y : H, X i y = 0 ∧ ∀ j, D j k = X (i.succAbove j) y := by
    obtain ⟨z, hz⟩ := im k
    obtain ⟨y, hy, eq⟩ := residual_lift i w X monic z
    exact ⟨y, hy, fun j ↦ (hz j).trans (eq j)⟩
  choose z zero val using lift
  intro k
  obtain ⟨e, y, top, bot⟩ := red.image k
  refine ⟨e 0 • w + (∑ l, e l.succ • z l) + y, ?_⟩
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp only [recover, Fin.insertNth_apply_same, top, map_add, map_sum, map_smul,
      zero, mul_zero, Finset.sum_const_zero, add_zero, smul_eq_mul]
    change v * (h * e 0 + u * X i y) = e 0 * X i w + X i y
    rw [monic, mul_assoc u, ← mul_add, ← mul_assoc, cancel, one_mul, mul_comm _ (e 0)]
  · intro j
    simp only [recover, Fin.insertNth_apply_succAbove, bot, map_add, map_sum, map_smul,
      smul_eq_mul, ← val, tail, Fin.sum_univ_succ, columns, Fin.cons_zero, Fin.cons_succ]
    simp only [mul_comm]

end Submersion.Interval.Local
