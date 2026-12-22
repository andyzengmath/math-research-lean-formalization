module

public import HomDescent.FormScale

/-!
# Extending homogeneous estimates to the full shifted product

Sum the bounds on the finitely many grades. The multiplication estimate
below also applies when the output and the two inputs use different levels.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FormScale

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ} (F : FormScale D b N)

/-- The two coefficient bounds used to construct the shifted algebra. -/
structure AlgebraBounds (F : FormScale D b N) : Prop where
  product : ∀ (i j r : ℕ), i + j ≤ N → b ≤ r → ∃ M : ℝ, 0 ≤ M ∧
    ∀ x y, x ∈ D.grade i → y ∈ D.grade j →
      F.p (i + j) r (x * y) ≤ M * F.p i r x * F.p j r y
  differential : ∀ (i r : ℕ), i < N → b + 1 ≤ r → ∃ M : ℝ, 0 ≤ M ∧
    ∀ x, x ∈ D.grade i → F.p (i + 1) (r - 1) (D.d x) ≤ M * F.p i r x

/-- Sum fixed-degree operator estimates for the maximum norm. -/
theorem linear_bound (n m : ℕ) (f : A →ₗ[ℂ] A)
    (h : ∀ q : Fin (N + 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ x, x ∈ D.grade q.val →
      ‖F.read m (f x)‖ ≤ M * ‖F.read n x‖) :
    ∃ M : ℝ, ∀ x, ‖F.read m (f x)‖ ≤ M * ‖F.read n x‖ := by
  let C := fun q ↦ (h q).choose
  refine ⟨∑ q, C q, fun x ↦ ?_⟩
  have decomp : F.read m (f x) = ∑ q : Fin (N + 1), F.read m (f (F.part q.val x)) := by
    rw [← map_sum, ← map_sum, F.sum_parts]
  rw [decomp, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact ((h i).choose_spec.2 _ (F.mem i.val x)).trans
    (mul_le_mul_of_nonneg_left (F.part_le n _ _) (h i).choose_spec.1)

/-- Extend a homogeneous operator from an estimate on each input grade. -/
def lift (n m : ℕ) (f : A →ₗ[ℂ] A)
    (h : ∃ M : ℝ, ∀ x, ‖F.read m (f x)‖ ≤ M * ‖F.read n x‖) : F.V n →L[ℂ] F.V m :=
  (F.total n).extend ((F.read m).comp f) h

theorem lift_read (n m : ℕ) (f : A →ₗ[ℂ] A) (h) (x : A) :
    F.lift n m f h (F.read n x) = F.read m (f x) :=
  (F.total n).extend_read ((F.read m).comp f) h x

theorem parity_bound (n : ℕ) :
    ∃ M : ℝ, ∀ x, ‖F.read n (D.parity x)‖ ≤ M * ‖F.read n x‖ := by
  refine F.linear_bound n n D.parity.toLinearMap fun i ↦ ⟨1, zero_le_one, ?_⟩
  intro x hx
  change ‖F.read n (D.parity x)‖ ≤ _
  rw [D.sign _ _ hx, map_smul, norm_smul, norm_zpow, norm_neg, norm_one, one_zpow]

variable {F} (B : F.AlgebraBounds)

include B in
theorem AlgebraBounds.d_bound (n : ℕ) :
    ∃ M : ℝ, ∀ x, ‖F.read n (D.d x)‖ ≤ M * ‖F.read n x‖ := by
  refine F.linear_bound n n D.d.toLinearMap fun i ↦ ?_
  by_cases hi : i.val < N
  · have base : b + 1 ≤ F.index n i.val := by unfold index; omega
    obtain ⟨M, hM, h⟩ := B.differential _ _ hi base
    refine ⟨M, hM, fun x hx ↦ ?_⟩
    have hg : D.d x ∈ D.grade ((↑(i.val + 1) : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact D.d_grade _ _ hx
    have e : F.index n (i.val + 1) = F.index n i.val - 1 := by unfold index; omega
    change ‖F.read n (D.d x)‖ ≤ _
    rw [F.norm_read_grade n hg, F.norm_read_grade n hx, e]
    exact h x hx
  · refine ⟨0, le_rfl, fun x hx ↦ ?_⟩
    have ht := D.d_grade _ _ hx
    rw [F.outside _ (Or.inr (by omega)), Submodule.mem_bot] at ht
    change ‖F.read n (D.d x)‖ ≤ _
    rw [ht, map_zero, norm_zero, zero_mul]

include B in
/-- A product is bounded if both inputs project to the required output index. -/
theorem AlgebraBounds.piece_bound (n i j r s : ℕ)
    (available : i + j ≤ N → F.index n (i + j) ≤ r ∧ F.index n (i + j) ≤ s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, x ∈ D.grade i → y ∈ D.grade j →
      ‖F.read n (x * y)‖ ≤ M * F.p i r x * F.p j s y := by
  by_cases hij : i + j ≤ N
  · have pair := available hij
    obtain ⟨M, hM, h⟩ := B.product i j _ hij (F.base_le n (i + j))
    refine ⟨M, hM, fun x y hx hy ↦ ?_⟩
    have hg : x * y ∈ D.grade (↑(i + j) : ℤ) := by
      rw [Nat.cast_add]
      exact D.mul_grade hx hy
    rw [F.norm_read_grade n hg]
    exact (h x y hx hy).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (F.mono _ pair.1 x) hM) (F.mono _ pair.2 y)
      (apply_nonneg _ _) (mul_nonneg hM (apply_nonneg _ _)))
  · refine ⟨0, le_rfl, fun x y hx hy ↦ ?_⟩
    have hz := D.mul_grade hx hy
    rw [F.outside _ (Or.inr (by omega)), Submodule.mem_bot] at hz
    rw [hz, map_zero, norm_zero, zero_mul, zero_mul]

include B in
theorem AlgebraBounds.mul_bound (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, ‖F.read n (x * y)‖ ≤ M * ‖F.read n x‖ * ‖F.read n y‖ := by
  have e (i j : Fin (N + 1)) := B.piece_bound n i.val j.val
    (F.index n i.val) (F.index n j.val) (by unfold index; omega)
  let c := fun i j ↦ (e i j).choose
  refine ⟨∑ i, ∑ j, c i j, ?_, fun x y ↦ ?_⟩
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (e i j).choose_spec.1
  have decomp : F.read n (x * y) = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      F.read n (F.part i.val x * F.part j.val y) := by
    simp only [← map_sum, ← Finset.mul_sum, ← Finset.sum_mul, F.sum_parts]
  rw [decomp]
  simp only [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  obtain ⟨hc, h⟩ := (e i j).choose_spec
  have estimate := h _ _ (F.mem i.val x) (F.mem j.val y)
  rw [← F.norm_read_grade n (F.mem i.val x), ← F.norm_read_grade n (F.mem j.val y)] at estimate
  exact estimate.trans (mul_le_mul (mul_le_mul_of_nonneg_left (F.part_le n _ _) hc)
    (F.part_le n _ _) (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)))

end HomDescent.FormScale
