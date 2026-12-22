module

public import HomDescent.Tower
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Abel

/-!
# Normalization and closed lifts

Section 5.2 supplies the unnormalized parametrix. A finite geometric sum
inverts its leading term. Lemma 4.1 then corrects the lift using the
homotopies on both levels, allowing transitions with kernels.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Tower

/-- `F q` consists of vectors of form degree strictly below `q`. -/
theorem nilpotent_of_lowering {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : E →L[ℂ] E) (N : ℕ) (F : ℕ → Submodule ℂ E)
    (bottom : F 0 = ⊥) (full : F (N + 1) = ⊤)
    (lower : ∀ q, q ≤ N → ∀ x, x ∈ F (q + 1) → R x ∈ F q) :
    R ^ (N + 1) = 0 := by
  have kills (q : ℕ) (hq : q ≤ N + 1) (x : E) (hx : x ∈ F q) : (R ^ q) x = 0 := by
    induction q generalizing x with
    | zero =>
      rw [pow_zero, one_apply_eq_self]
      simpa only [bottom, Submodule.mem_bot] using hx
    | succ q ih =>
      rw [pow_succ, mul_apply_eq_comp]
      exact ih (Nat.le_of_succ_le hq) _ (lower q (Nat.le_of_succ_le_succ hq) x hx)
  ext x
  exact kills _ le_rfl x (by rw [full]; exact Submodule.mem_top)

variable (T : Tower)

/-- The commutator ∂f of a gain-one operator of cochain degree zero. -/
def chainDefect (n : ℕ) (f : T.X n →L[ℂ] T.X (n + 1)) : T.X n →L[ℂ] T.X (n + 1) :=
  (T.C (n + 1)).d.comp f - f.comp (T.C n).d

theorem chainDefect_apply (n : ℕ) (f : T.X n →L[ℂ] T.X (n + 1)) (x : T.X n) :
    T.chainDefect n f x = (T.C (n + 1)).d (f x) - f ((T.C n).d x) := rfl

theorem chainDefect_degree (n : ℕ) {f : T.X n →L[ℂ] T.X (n + 1)}
    (hf : HasDegree (T.C n) (T.C (n + 1)) f 0) :
    HasDegree (T.C n) (T.C (n + 1)) (T.chainDefect n f) 1 := by
  intro i x hx
  rw [chainDefect_apply]
  apply Submodule.sub_mem
  · simpa only [add_zero] using (T.C (n + 1)).d_grade _ _ (hf i x hx)
  · simpa only [add_zero] using hf _ _ ((T.C n).d_grade i x hx)

theorem chainDefect_compat {f : ∀ n, T.X n →L[ℂ] T.X (n + 1)}
    (hf : ∀ n x, T.ρ (n + 1) (f (n + 1) x) = f n (T.ρ n x))
    (n : ℕ) (x : T.X (n + 1)) :
    T.ρ (n + 1) (T.chainDefect (n + 1) (f (n + 1)) x) =
      T.chainDefect n (f n) (T.ρ n x) := by
  rw [chainDefect_apply, map_sub, ← T.down_chain, hf, hf, chainDefect_apply, T.down_chain]

theorem chainDefect_closed (n : ℕ) (f : T.X n →L[ℂ] T.X (n + 1)) (x : T.X n) :
    (T.C (n + 1)).d (T.chainDefect n f x) = -T.chainDefect n f ((T.C n).d x) := by
  rw [chainDefect_apply, map_sub, Cochain.square, chainDefect_apply, Cochain.square,
    map_zero, sub_zero, zero_sub]

theorem chain_of_homotopy (n : ℕ) (s : T.X n →L[ℂ] T.X n) (f : T.X n → T.X n)
    (h : ∀ x, x - f x = (T.C n).d (s x) + s ((T.C n).d x)) (x : T.X n) :
    (T.C n).d (f x) = f ((T.C n).d x) := by
  have hf (y) : f y = y - ((T.C n).d (s y) + s ((T.C n).d y)) := by
    rw [← h, sub_sub_cancel]
  rw [hf, hf, map_sub, map_add, Cochain.square, Cochain.square, map_zero, zero_add, add_zero]

/-- Lemma 4.1. Compatibility supplies the second homotopy. It both kills the
defect on the right and contracts the defect in the target of the lift. -/
def Lifts.correct {T : Tower}
    (s : ∀ n, T.X n →L[ℂ] T.X n) (G : ∀ n, T.X n →L[ℂ] T.X (n + 1))
    (s_degree : ∀ n, HasDegree (T.C n) (T.C n) (s n) (-1))
    (G_degree : ∀ n, HasDegree (T.C n) (T.C (n + 1)) (G n) 0)
    (s_compat : ∀ n x, T.ρ n (s (n + 1) x) = s n (T.ρ n x))
    (G_compat : ∀ n x, T.ρ (n + 1) (G (n + 1) x) = G n (T.ρ n x))
    (first : ∀ n x, x - T.ρ n (G n x) = (T.C n).d (s n x) + s n ((T.C n).d x)) :
    T.Lifts := by
  have second (n : ℕ) (x : T.X (n + 1)) :
      x - G n (T.ρ n x) =
        (T.C (n + 1)).d (s (n + 1) x) + s (n + 1) ((T.C (n + 1)).d x) := by
    rw [← G_compat, first]
  have down_C (n : ℕ) (x : T.X n) : T.ρ n (T.chainDefect n (G n) x) = 0 := by
    rw [chainDefect_apply, map_sub, ← T.down_chain, sub_eq_zero]
    exact T.chain_of_homotopy n (s n) (fun y ↦ T.ρ n (G n y)) (first n) x
  have C_down (n : ℕ) (x : T.X (n + 1)) : T.chainDefect n (G n) (T.ρ n x) = 0 := by
    rw [chainDefect_apply, T.down_chain, sub_eq_zero]
    exact T.chain_of_homotopy (n + 1) (s (n + 1)) (fun y ↦ G n (T.ρ n y)) (second n) x
  let K (n : ℕ) := G n - (s (n + 1)).comp (T.chainDefect n (G n))
  have K_apply (n : ℕ) (x : T.X n) :
      K n x = G n x - s (n + 1) (T.chainDefect n (G n) x) := rfl
  have down_K (n : ℕ) (x : T.X n) : T.ρ n (K n x) = T.ρ n (G n x) := by
    rw [K_apply, map_sub, s_compat, down_C, map_zero, sub_zero]
  have K_down (n : ℕ) (x : T.X (n + 1)) : K n (T.ρ n x) = G n (T.ρ n x) := by
    rw [K_apply, C_down, map_zero, sub_zero]
  refine {
    s := s
    K := K
    s_degree := s_degree
    K_degree := ?_
    s_compat := s_compat
    K_compat := fun n x ↦ by rw [down_K, K_down, G_compat]
    K_chain := ?_
    homotopy := fun n x ↦ by rw [down_K, first] }
  · intro n i x hx
    rw [K_apply]
    apply Submodule.sub_mem _ (G_degree n i x hx)
    simpa only [add_assoc, add_neg_cancel, add_zero] using
      s_degree (n + 1) _ _ (T.chainDefect_degree n (G_degree n) i x hx)
  · intro n x
    rw [K_apply, K_apply, map_sub, sub_eq_sub_iff_sub_eq_sub]
    have h := second n (T.chainDefect n (G n) x)
    rw [down_C, map_zero, sub_zero, chainDefect_closed, map_neg, ← sub_eq_add_neg] at h
    exact h

/-- The unnormalized identity and its graded, compatible operators.
`A` and `B` denote the coefficient operators 𝒯 and 𝒯⁻¹. -/
structure Parametrix where
  N : ℕ
  S : ∀ n, T.X n →L[ℂ] T.X n
  U : ∀ n, T.X n →L[ℂ] T.X n
  W : ∀ n, T.X n →L[ℂ] T.X (n + 1)
  A : ∀ n, T.X n →L[ℂ] T.X n
  B : ∀ n, T.X n →L[ℂ] T.X n
  S_degree : ∀ n, HasDegree (T.C n) (T.C n) (S n) (-1)
  U_degree : ∀ n, HasDegree (T.C n) (T.C n) (U n) 0
  W_degree : ∀ n, HasDegree (T.C n) (T.C (n + 1)) (W n) 0
  B_degree : ∀ n, HasDegree (T.C n) (T.C n) (B n) 0
  S_compat : ∀ n x, T.ρ n (S (n + 1) x) = S n (T.ρ n x)
  U_compat : ∀ n x, T.ρ n (U (n + 1) x) = U n (T.ρ n x)
  W_compat : ∀ n x, T.ρ (n + 1) (W (n + 1) x) = W n (T.ρ n x)
  AB : ∀ n, A n * B n = 1
  BA : ∀ n, B n * A n = 1
  nilpotent : ∀ n, (B n * (U n - A n)) ^ (N + 1) = 0
  identity : ∀ n x, (T.C n).d (S n x) + S n ((T.C n).d x) = U n x - T.ρ n (W n x)

namespace Parametrix

variable {T : Tower} (P : T.Parametrix)

/-- The ratio in the geometric series is `-B(U - A)`. -/
def R (n : ℕ) : T.X n →L[ℂ] T.X n := 1 - P.B n * P.U n

theorem R_nilpotent (n : ℕ) : P.R n ^ (P.N + 1) = 0 := by
  have h : P.R n = -(P.B n * (P.U n - P.A n)) := by
    rw [mul_sub, P.BA, neg_sub]
    rfl
  rw [h, neg_pow, P.nilpotent, mul_zero]

/-- The polynomial inverse of `U` works for all coefficient sizes. -/
def V (n : ℕ) : T.X n →L[ℂ] T.X n :=
  (∑ i ∈ Finset.range (P.N + 1), P.R n ^ i) * P.B n

theorem V_U (n : ℕ) (x : T.X n) : P.V n (P.U n x) = x := by
  have h : P.B n * P.U n = 1 - P.R n := (sub_sub_cancel _ _).symm
  rw [← mul_apply_eq_comp, V, mul_assoc, h, geom_sum_mul_neg, P.R_nilpotent, sub_zero,
    one_apply_eq_self]

theorem U_V (n : ℕ) (x : T.X n) : P.U n (P.V n x) = x := by
  have h : P.U n = P.A n * (1 - P.R n) := by
    rw [R, sub_sub_cancel, ← mul_assoc, P.AB, one_mul]
  rw [← mul_apply_eq_comp, V, h, ← mul_assoc, mul_assoc (P.A n), mul_neg_geom_sum,
    P.R_nilpotent, sub_zero, mul_one, P.AB, one_apply_eq_self]

theorem V_degree (n : ℕ) : HasDegree (T.C n) (T.C n) (P.V n) 0 := by
  intro i x hx
  rw [add_zero, V, mul_apply_eq_comp, sum_apply]
  apply Submodule.sum_mem
  rintro k -
  induction k with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    simpa only [add_zero] using P.B_degree n i x hx
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, R, sub_apply, one_apply_eq_self, mul_apply_eq_comp]
    apply Submodule.sub_mem _ ih
    simpa only [R, add_zero] using P.B_degree n _ _ (P.U_degree n i _ ih)

theorem V_compat (n : ℕ) (x : T.X (n + 1)) :
    T.ρ n (P.V (n + 1) x) = P.V n (T.ρ n x) := by
  rw [← P.V_U n (T.ρ n (P.V (n + 1) x)), ← P.U_compat, P.U_V]

theorem V_down {m n : ℕ} (h : n ≤ m) (x : T.X m) :
    T.down h (P.V m x) = P.V n (T.down h x) := by
  induction h with
  | refl => rw [T.down_self, T.down_self]
  | @step m hm ih =>
    rw [← T.down_comp hm (Nat.le_succ m), ← T.down_comp hm (Nat.le_succ m),
      P.V_compat, ih]

/-- Differentiating the unnormalized identity gives ∂U = ρ∂W. -/
theorem U_defect (n : ℕ) (x : T.X n) :
    (T.C n).d (P.U n x) - P.U n ((T.C n).d x) =
      T.ρ n (T.chainDefect n (P.W n) x) := by
  have h : (T.C n).d (P.U n x - T.ρ n (P.W n x)) =
      P.U n ((T.C n).d x) - T.ρ n (P.W n ((T.C n).d x)) := by
    rw [← P.identity, ← P.identity, map_add, Cochain.square, Cochain.square, map_zero,
      zero_add, add_zero]
  rw [map_sub, T.down_chain] at h
  rw [chainDefect_apply, map_sub]
  exact sub_eq_sub_iff_sub_eq_sub.mp h

def s (n : ℕ) : T.X n →L[ℂ] T.X n := (P.V n).comp (P.S n)

def G (n : ℕ) : T.X n →L[ℂ] T.X (n + 1) :=
  (P.V (n + 1)).comp (P.W n + (T.chainDefect n (P.W n)).comp (P.s n))

theorem s_apply (n : ℕ) (x : T.X n) : P.s n x = P.V n (P.S n x) := rfl

theorem U_s (n : ℕ) (x : T.X n) : P.U n (P.s n x) = P.S n x := P.U_V n _

theorem G_apply (n : ℕ) (x : T.X n) :
    P.G n x = P.V (n + 1) (P.W n x + T.chainDefect n (P.W n) (P.s n x)) := rfl

theorem s_degree (n : ℕ) : HasDegree (T.C n) (T.C n) (P.s n) (-1) := by
  intro i x hx
  simpa only [s_apply, add_zero] using P.V_degree n _ _ (P.S_degree n i x hx)

theorem G_degree (n : ℕ) : HasDegree (T.C n) (T.C (n + 1)) (P.G n) 0 := by
  intro i x hx
  rw [G_apply]
  apply P.V_degree
  apply Submodule.add_mem
  · simpa only [add_zero] using P.W_degree n i x hx
  · simpa only [add_assoc, neg_add_cancel, add_zero] using
      T.chainDefect_degree n (P.W_degree n) _ _ (P.s_degree n i x hx)

theorem s_compat (n : ℕ) (x : T.X (n + 1)) :
    T.ρ n (P.s (n + 1) x) = P.s n (T.ρ n x) := by
  rw [s_apply, P.V_compat, P.S_compat, s_apply]

theorem G_compat (n : ℕ) (x : T.X (n + 1)) :
    T.ρ (n + 1) (P.G (n + 1) x) = P.G n (T.ρ n x) := by
  rw [G_apply, P.V_compat, map_add, P.W_compat, T.chainDefect_compat P.W_compat,
    P.s_compat, G_apply]

/-- Apply the invertible U to the homotopy equation and use ∂U = ρ∂W. -/
theorem G_homotopy (n : ℕ) (x : T.X n) :
    x - T.ρ n (P.G n x) = (T.C n).d (P.s n x) + P.s n ((T.C n).d x) := by
  apply Function.LeftInverse.injective (P.V_U n)
  rw [map_sub, G_apply, P.V_compat, P.U_V, map_add, map_add, ← P.U_defect,
    P.U_s, P.U_s, ← sub_sub, ← P.identity]
  abel

/-- The closed lifts and the two adjacent homotopies in Proposition 4.2. -/
def lifts : T.Lifts :=
  Lifts.correct P.s P.G P.s_degree P.G_degree P.s_compat P.G_compat P.G_homotopy

end Parametrix
end HomDescent.Tower
