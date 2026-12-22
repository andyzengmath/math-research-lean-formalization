module

public import HomDescent.ShiftedAlgebra
public import HomDescent.ScaleCoordinates

/-!
# Regularization from the unshifted seminorm estimates

A degree minus one operator gains the index lost by its form shift. The
degree zero regularizing remainder instead gains a whole tower level.
The inverse of the smooth degree zero automorphism preserves the grading.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FormScale

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ} (F : FormScale D b N)

/-- The operators and estimates of Assumption 2.1(1), before completion. -/
structure Parametrix where
  S : A →ₗ[ℂ] A
  U : A ≃ₗ[ℂ] A
  K : A →ₗ[ℂ] A
  S_grade : ∀ i a, a ∈ D.grade i → S a ∈ D.grade (i + -1)
  U_grade : ∀ i a, a ∈ D.grade i → U a ∈ D.grade i
  K_grade : ∀ i a, a ∈ D.grade i → K a ∈ D.grade i
  identity : ∀ a, D.d (S a) + S (D.d a) = U a - K a
  lower : ∀ (q r : ℕ), q < N → b ≤ r → ∃ M : ℝ, 0 ≤ M ∧
    ∀ a, a ∈ D.grade (↑(q + 1) : ℤ) → F.p q (r + 1) (S a) ≤ M * F.p (q + 1) r a
  forward : ∀ (q r : ℕ), q ≤ N → b ≤ r → ∃ M : ℝ, 0 ≤ M ∧
    ∀ a, a ∈ D.grade q → F.p q r (U a) ≤ M * F.p q r a
  inverse : ∀ (q r : ℕ), q ≤ N → b ≤ r → ∃ M : ℝ, 0 ≤ M ∧
    ∀ a, a ∈ D.grade q → F.p q r (U.symm a) ≤ M * F.p q r a
  gain : ∀ (q r : ℕ), q ≤ N → b ≤ r → ∃ M : ℝ, 0 ≤ M ∧
    ∀ a, a ∈ D.grade q → F.p q (r + 1) (K a) ≤ M * F.p q r a

theorem part_commute (u : A →ₗ[ℂ] A) (hu : ∀ i a, a ∈ D.grade i → u a ∈ D.grade i)
    (q : ℕ) (a : A) : u (F.part q a) = F.part q (u a) := by
  have ha : a ∈ ⨆ i, D.grade i := by rw [D.spans]; exact Submodule.mem_top
  refine Submodule.iSup_induction D.grade
    (motive := fun x ↦ u (F.part q x) = F.part q (u x)) ha ?_ ?_ ?_
  · intro i x hx
    rw [F.pure q _ _ hx, F.pure q _ _ (hu i x hx)]
    split
    · rfl
    · exact map_zero u
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]

/-- Extending a form-preserving map with a specified gain of seminorm indices. -/
theorem fixed_bound (n k : ℕ) (f : A →ₗ[ℂ] A)
    (hf : ∀ i a, a ∈ D.grade i → f a ∈ D.grade i)
    (h : ∀ (q r : ℕ), q ≤ N → b ≤ r → ∃ M : ℝ, 0 ≤ M ∧
      ∀ a, a ∈ D.grade q → F.p q (r + k) (f a) ≤ M * F.p q r a) :
    ∃ M : ℝ, ∀ a, ‖F.read (n + k) (f a)‖ ≤ M * ‖F.read n a‖ := by
  refine F.linear_bound n (n + k) f fun i ↦ ?_
  obtain ⟨M, hM, hq⟩ := h i.val _ (Nat.le_of_lt_succ i.isLt) (F.base_le n i.val)
  refine ⟨M, hM, fun a ha ↦ ?_⟩
  have e : F.index (n + k) i.val = F.index n i.val + k := by unfold index; omega
  rw [F.norm_read_grade _ (hf _ _ ha), F.norm_read_grade n ha, e]
  exact hq a ha

namespace Parametrix

variable {F} (R : F.Parametrix)

theorem inverse_grade (i : ℤ) (a : A) (ha : a ∈ D.grade i) :
    R.U.symm a ∈ D.grade i := by
  by_cases hi : i < 0
  · rw [F.outside _ (Or.inl hi), Submodule.mem_bot] at ha
    rw [ha, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, i = (q : ℤ) := ⟨i.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have h : F.part q (R.U.symm a) = R.U.symm a := by
    apply R.U.injective
    have e := F.part_commute R.U.toLinearMap R.U_grade q (R.U.symm a)
    change R.U (F.part q (R.U.symm a)) = F.part q (R.U (R.U.symm a)) at e
    rw [e, R.U.apply_symm_apply, F.pure _ _ _ ha, ite_eq_left rfl]
  exact h ▸ F.mem q (R.U.symm a)

theorem S_bound (n : ℕ) :
    ∃ M : ℝ, ∀ a, ‖F.read n (R.S a)‖ ≤ M * ‖F.read n a‖ := by
  refine F.linear_bound n n R.S fun i ↦ ?_
  rcases i with ⟨_ | q, hi⟩
  · refine ⟨0, le_rfl, fun a ha ↦ ?_⟩
    have hz := R.S_grade _ a ha
    rw [F.outside _ (Or.inl (by simp)), Submodule.mem_bot] at hz
    rw [hz, map_zero, norm_zero, zero_mul]
  · have hq : q < N := by omega
    obtain ⟨M, hM, h⟩ := R.lower q _ hq (F.base_le n (q + 1))
    refine ⟨M, hM, fun a ha ↦ ?_⟩
    change a ∈ D.grade (↑(q + 1) : ℤ) at ha
    have hg := R.S_grade _ a ha
    rw [show (↑(q + 1) : ℤ) + -1 = (q : ℤ) by omega] at hg
    have e : F.index n q = F.index n (q + 1) + 1 := by unfold index; omega
    rw [F.norm_read_grade n hg, F.norm_read_grade n ha, e]
    exact h a ha

theorem U_bound (n : ℕ) :
    ∃ M : ℝ, ∀ a, ‖F.read n (R.U a)‖ ≤ M * ‖F.read n a‖ :=
  F.fixed_bound n 0 R.U.toLinearMap R.U_grade R.forward

theorem V_bound (n : ℕ) :
    ∃ M : ℝ, ∀ a, ‖F.read n (R.U.symm a)‖ ≤ M * ‖F.read n a‖ :=
  F.fixed_bound n 0 R.U.symm.toLinearMap R.inverse_grade R.inverse

theorem K_bound (n : ℕ) :
    ∃ M : ℝ, ∀ a, ‖F.read (n + 1) (R.K a)‖ ≤ M * ‖F.read n a‖ :=
  F.fixed_bound n 1 R.K R.K_grade R.gain

/-- Supply the regularizer used by the connection and comparison theorems.
All extensions and their compatibility come from the same smooth operators. -/
def onTower {T : Tower} {G : T.Coordinates} (H : F.Chart G) (B : F.AlgebraBounds) :
    G.Regularizer :=
  H.readings.regularizer R.S R.U.toLinearMap R.U.symm.toLinearMap R.K
    R.S_grade (fun i x h ↦ by rw [add_zero]; exact R.U_grade i x h)
    (fun i x h ↦ by rw [add_zero]; exact R.inverse_grade i x h)
    (fun i x h ↦ by rw [add_zero]; exact R.K_grade i x h)
    R.U.apply_symm_apply R.U.symm_apply_apply R.identity
    (fun n ↦ H.map (B.derivative n))
    (fun n ↦ H.map (F.lift n n R.S (R.S_bound n)))
    (fun n ↦ H.map (F.lift n n R.U.toLinearMap (R.U_bound n)))
    (fun n ↦ H.map (F.lift n n R.U.symm.toLinearMap (R.V_bound n)))
    (fun n ↦ H.map (F.lift n (n + 1) R.K (R.K_bound n)))
    (fun n a ↦ by rw [H.readings_read, H.map_apply, B.derivative_read, H.readings_read])
    (fun n a ↦ by rw [H.readings_read, H.map_apply, F.lift_read, H.readings_read])
    (fun n a ↦ by rw [H.readings_read, H.map_apply, F.lift_read, H.readings_read])
    (fun n a ↦ by rw [H.readings_read, H.map_apply, F.lift_read, H.readings_read])
    (fun n a ↦ by rw [H.readings_read, H.map_apply, F.lift_read, H.readings_read])

end Parametrix
end HomDescent.FormScale
