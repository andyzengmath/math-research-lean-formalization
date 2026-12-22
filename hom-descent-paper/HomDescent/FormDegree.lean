module

public import HomDescent.Normalize

/-!
# Form-degree decomposition on the Hom tower

Section 5.1 gives bounded operators on each level of the Hom tower. The
positive terms are indexed by `k : Fin N`, with gain `k + 1`. We project
them to a common gain of one before forming the parametrix of Section 5.2.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Tower

variable (T : Tower)

/-- The coefficient and connection operators on the blocks. The filtration
`F n q` cuts off form degrees at `< q`, independently of the cochain grading.
`dA` is the coefficient part of the differential and may have curvature. -/
structure FormDegree where
  N : ℕ
  dA : ∀ n, T.X n →L[ℂ] T.X n
  S : ∀ n, T.X n →L[ℂ] T.X n
  A : ∀ n, T.X n →L[ℂ] T.X n
  B : ∀ n, T.X n →L[ℂ] T.X n
  K : ∀ n, T.X n →L[ℂ] T.X (n + 1)
  E₀ : ∀ n, T.X n →L[ℂ] T.X n
  E : ∀ k : Fin N, ∀ n, T.X n →L[ℂ] T.X (n + 1 + k.val)
  S_degree : ∀ n, HasDegree (T.C n) (T.C n) (S n) (-1)
  A_degree : ∀ n, HasDegree (T.C n) (T.C n) (A n) 0
  B_degree : ∀ n, HasDegree (T.C n) (T.C n) (B n) 0
  K_degree : ∀ n, HasDegree (T.C n) (T.C (n + 1)) (K n) 0
  E₀_degree : ∀ n, HasDegree (T.C n) (T.C n) (E₀ n) 1
  E_degree : ∀ k : Fin N, ∀ n, HasDegree (T.C n) (T.C (n + 1 + k.val)) (E k n) 1
  S_compat : ∀ n x, T.ρ n (S (n + 1) x) = S n (T.ρ n x)
  A_compat : ∀ n x, T.ρ n (A (n + 1) x) = A n (T.ρ n x)
  K_compat : ∀ n x, T.ρ (n + 1) (K (n + 1) x) = K n (T.ρ n x)
  E₀_compat : ∀ n x, T.ρ n (E₀ (n + 1) x) = E₀ n (T.ρ n x)
  E_compat : ∀ (k : Fin N) n x,
    T.down (Nat.add_le_add_right (Nat.le_succ (n + 1)) k.val) (E k (n + 1) x) =
      E k n (T.ρ n x)
  AB : ∀ n, A n * B n = 1
  BA : ∀ n, B n * A n = 1
  coefficient : ∀ n x, dA n (S n x) + S n (dA n x) = A n x - T.ρ n (K n x)
  decomposition : ∀ n x, (T.C n).d x = dA n x + E₀ n x +
    ∑ k : Fin N, T.down ((Nat.le_succ n).trans (Nat.le_add_right (n + 1) k.val)) (E k n x)
  F : ∀ n, ℕ → Submodule ℂ (T.X n)
  F_mono : ∀ n, Monotone (F n)
  F_zero : ∀ n, F n 0 = ⊥
  F_full : ∀ n, F n (N + 1) = ⊤
  S_lowers : ∀ n q, q ≤ N → ∀ x, x ∈ F n (q + 1) → S n x ∈ F n q
  E₀_preserves : ∀ n q x, x ∈ F n q → E₀ n x ∈ F n q
  B_preserves : ∀ n q x, x ∈ F n q → B n x ∈ F n q

namespace FormDegree

variable {T : Tower} (P : T.FormDegree)

/-- The sum of the positive-form components at level `n + 1`. -/
def Epos (n : ℕ) : T.X n →L[ℂ] T.X (n + 1) :=
  ∑ k : Fin P.N, (T.down (Nat.le_add_right (n + 1) k.val)).comp (P.E k n)

theorem Epos_apply (n : ℕ) (x : T.X n) :
    P.Epos n x = ∑ k : Fin P.N, T.down (Nat.le_add_right (n + 1) k.val) (P.E k n x) := by
  simp only [Epos, sum_apply, ContinuousLinearMap.comp_apply]

theorem Epos_degree (n : ℕ) : HasDegree (T.C n) (T.C (n + 1)) (P.Epos n) 1 := by
  intro i x hx
  rw [Epos_apply]
  apply Submodule.sum_mem
  intro k _
  simpa only [add_zero] using
    T.down_degree (Nat.le_add_right (n + 1) k.val) _ _ (P.E_degree k n i x hx)

theorem Epos_compat (n : ℕ) (x : T.X (n + 1)) :
    T.ρ (n + 1) (P.Epos (n + 1) x) = P.Epos n (T.ρ n x) := by
  rw [Epos_apply, map_sum, Epos_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [← P.E_compat, T.down_comp, T.down_comp]

theorem differential (n : ℕ) (x : T.X n) :
    (T.C n).d x = P.dA n x + P.E₀ n x + T.ρ n (P.Epos n x) := by
  simp only [P.decomposition, Epos_apply, map_sum, T.down_comp]

def U (n : ℕ) : T.X n →L[ℂ] T.X n :=
  P.A n + (P.E₀ n).comp (P.S n) + (P.S n).comp (P.E₀ n)

def W (n : ℕ) : T.X n →L[ℂ] T.X (n + 1) :=
  P.K n - (P.Epos n).comp (P.S n) - (P.S (n + 1)).comp (P.Epos n)

theorem U_apply (n : ℕ) (x : T.X n) :
    P.U n x = P.A n x + P.E₀ n (P.S n x) + P.S n (P.E₀ n x) := rfl

theorem W_apply (n : ℕ) (x : T.X n) :
    P.W n x = P.K n x - P.Epos n (P.S n x) - P.S (n + 1) (P.Epos n x) := rfl

theorem S_down {m n : ℕ} (h : n ≤ m) (x : T.X m) :
    T.down h (P.S m x) = P.S n (T.down h x) := by
  induction h with
  | refl => rw [T.down_self, T.down_self]
  | @step m hm ih =>
    rw [← T.down_comp hm (Nat.le_succ m), ← T.down_comp hm (Nat.le_succ m),
      P.S_compat, ih]

/-- Expand the two terms of the gain-one correction at their original levels. -/
theorem W_sum (n : ℕ) (x : T.X n) :
    P.W n x = P.K n x - ∑ k : Fin P.N, T.down (Nat.le_add_right (n + 1) k.val)
      (P.E k n (P.S n x) + P.S (n + 1 + k.val) (P.E k n x)) := by
  simp only [W_apply, Epos_apply, map_sum, map_add, P.S_down, Finset.sum_add_distrib, sub_sub]

theorem U_degree (n : ℕ) : HasDegree (T.C n) (T.C n) (P.U n) 0 := by
  intro i x hx
  rw [U_apply]
  refine Submodule.add_mem _ (Submodule.add_mem _ (P.A_degree n i x hx) ?_) ?_
  · simpa only [add_assoc, neg_add_cancel, add_zero] using
      P.E₀_degree n _ _ (P.S_degree n i x hx)
  · simpa only [add_assoc, add_neg_cancel, add_zero] using
      P.S_degree n _ _ (P.E₀_degree n i x hx)

theorem W_degree (n : ℕ) : HasDegree (T.C n) (T.C (n + 1)) (P.W n) 0 := by
  intro i x hx
  rw [W_apply]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ (P.K_degree n i x hx) ?_) ?_
  · simpa only [add_assoc, neg_add_cancel, add_zero] using
      P.Epos_degree n _ _ (P.S_degree n i x hx)
  · simpa only [add_assoc, add_neg_cancel, add_zero] using
      P.S_degree (n + 1) _ _ (P.Epos_degree n i x hx)

theorem U_compat (n : ℕ) (x : T.X (n + 1)) :
    T.ρ n (P.U (n + 1) x) = P.U n (T.ρ n x) := by
  simp only [U_apply, map_add, P.A_compat, P.S_compat, P.E₀_compat]

theorem W_compat (n : ℕ) (x : T.X (n + 1)) :
    T.ρ (n + 1) (P.W (n + 1) x) = P.W n (T.ρ n x) := by
  simp only [W_apply, map_sub, P.K_compat, P.S_compat, P.Epos_compat]

theorem nilpotent (n : ℕ) : (P.B n * (P.U n - P.A n)) ^ (P.N + 1) = 0 := by
  apply nilpotent_of_lowering _ _ (P.F n) (P.F_zero n) (P.F_full n)
  intro q hq x hx
  rw [mul_apply_eq_comp, sub_apply, U_apply, add_assoc, add_sub_cancel_left]
  apply P.B_preserves
  apply Submodule.add_mem
  · exact P.E₀_preserves n q _ (P.S_lowers n q hq x hx)
  · exact P.S_lowers n q hq _ (P.E₀_preserves n (q + 1) x hx)

/-- Insert the coefficient identity into the full Hom differential. -/
theorem unnormalized (n : ℕ) (x : T.X n) :
    (T.C n).d (P.S n x) + P.S n ((T.C n).d x) = P.U n x - T.ρ n (P.W n x) := by
  simp only [P.differential, U_apply, W_apply, map_add, map_sub, P.S_compat]
  rw [← eq_sub_iff_add_eq.mp (P.coefficient n x)]
  abel

/-- The output of the form-degree calculation is the input to normalization. -/
def parametrix : T.Parametrix where
  N := P.N
  S := P.S
  U := P.U
  W := P.W
  A := P.A
  B := P.B
  S_degree := P.S_degree
  U_degree := P.U_degree
  W_degree := P.W_degree
  B_degree := P.B_degree
  S_compat := P.S_compat
  U_compat := P.U_compat
  W_compat := P.W_compat
  AB := P.AB
  BA := P.BA
  nilpotent := P.nilpotent
  identity := P.unnormalized

end FormDegree
end HomDescent.Tower
