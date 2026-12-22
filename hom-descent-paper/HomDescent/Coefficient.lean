module

public import HomDescent.TensorAction
public import HomDescent.Comparison

/-!
# The comparison from a coefficient parametrix and connection terms

The coefficient operators live on the shifted Banach algebra, before
tensoring and passage to operators. The connection terms specify the
block decomposition (5.2) with the gains of Section 5.1.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Tower.Coordinates

variable {T : Tower} (G : T.Coordinates)

/-- The shifted coefficient data, with `F n q` the cutoff at form degree `< q`. -/
structure Regularizer where
  N : ℕ
  d : ∀ n, G.A n →L[ℂ] G.A n
  S : ∀ n, G.A n →L[ℂ] G.A n
  U : ∀ n, G.A n →L[ℂ] G.A n
  V : ∀ n, G.A n →L[ℂ] G.A n
  K : ∀ n, G.A n →L[ℂ] G.A (n + 1)
  S_degree : ∀ n q a, a ∈ G.formDegree n q → S n a ∈ G.formDegree n (q + -1)
  U_degree : ∀ n q a, a ∈ G.formDegree n q → U n a ∈ G.formDegree n (q + 0)
  V_degree : ∀ n q a, a ∈ G.formDegree n q → V n a ∈ G.formDegree n (q + 0)
  K_degree : ∀ n q a, a ∈ G.formDegree n q → K n a ∈ G.formDegree (n + 1) (q + 0)
  S_compat : ∀ n, (G.p n).comp (S (n + 1)) = (S n).comp (G.p n)
  U_compat : ∀ n, (G.p n).comp (U (n + 1)) = (U n).comp (G.p n)
  K_compat : ∀ n, (G.p (n + 1)).comp (K (n + 1)) = (K n).comp (G.p n)
  UV : ∀ n, (U n).comp (V n) = ContinuousLinearMap.id ℂ _
  VU : ∀ n, (V n).comp (U n) = ContinuousLinearMap.id ℂ _
  identity : ∀ n, (d n).comp (S n) + (S n).comp (d n) = U n - (G.p n).comp (K n)
  F : ∀ n, ℕ → Submodule ℂ (G.A n)
  F_mono : ∀ n, Monotone (F n)
  F_zero : ∀ n, F n 0 = ⊥
  F_full : ∀ n, F n (N + 1) = ⊤
  S_lowers : ∀ n q, q ≤ N → ∀ x, x ∈ F n (q + 1) → S n x ∈ F n q
  V_preserves : ∀ n q x, x ∈ F n q → V n x ∈ F n q

variable {G} (R : G.Regularizer)

/-- The degree-zero-in-forms perturbation preserves the filtration.
The remaining connection insertions are bounded at their higher levels. -/
structure Insertions where
  E₀ : ∀ n, T.X n →L[ℂ] T.X n
  E : ∀ k : Fin R.N, ∀ n, T.X n →L[ℂ] T.X (n + 1 + k.val)
  E₀_degree : ∀ n, HasDegree (T.C n) (T.C n) (E₀ n) 1
  E_degree : ∀ k : Fin R.N, ∀ n, HasDegree (T.C n) (T.C (n + 1 + k.val)) (E k n) 1
  E₀_compat : ∀ n x, T.ρ n (E₀ (n + 1) x) = E₀ n (T.ρ n x)
  E_compat : ∀ (k : Fin R.N) n x,
    T.down (Nat.add_le_add_right (Nat.le_succ (n + 1)) k.val) (E k (n + 1) x) =
      E k n (T.ρ n x)
  E₀_preserves : ∀ n q x, x ∈ G.supported (R.F n q) → E₀ n x ∈ G.supported (R.F n q)
  decomposition : ∀ n x, (T.C n).d x = G.act (R.d n) x + E₀ n x +
    ∑ k : Fin R.N, T.down ((Nat.le_succ n).trans (Nat.le_add_right (n + 1) k.val)) (E k n x)

variable {R} (E : Insertions R)

/-- Transfer the inverse, the coefficient identity and the bounded form filtration.
This constructs the input to the geometric inverse, even at form bound zero. -/
def Insertions.formDegree : T.FormDegree where
  N := R.N
  dA n := G.act (R.d n)
  S n := G.act (R.S n)
  A n := G.act (R.U n)
  B n := G.act (R.V n)
  K n := G.act (R.K n)
  E₀ := E.E₀
  E := E.E
  S_degree n := G.act_degree _ _ (R.S_degree n)
  A_degree n := G.act_degree _ _ (R.U_degree n)
  B_degree n := G.act_degree _ _ (R.V_degree n)
  K_degree n := G.act_degree _ _ (R.K_degree n)
  E₀_degree := E.E₀_degree
  E_degree := E.E_degree
  S_compat n := G.act_compatible _ _ (R.S_compat n)
  A_compat n := G.act_compatible _ _ (R.U_compat n)
  K_compat n := G.act_compatible _ _ (R.K_compat n)
  E₀_compat := E.E₀_compat
  E_compat := E.E_compat
  AB n := by
    ext x
    rw [mul_apply_eq_comp, ← G.act_comp, R.UV, G.act_id, one_apply_eq_self]
  BA n := by
    ext x
    rw [mul_apply_eq_comp, ← G.act_comp, R.VU, G.act_id, one_apply_eq_self]
  coefficient n := G.act_parametrix _ _ _ _ (R.identity n)
  decomposition := E.decomposition
  F n q := G.supported (R.F n q)
  F_mono n _ _ h := G.supported_mono (R.F_mono n h)
  F_zero n := by rw [R.F_zero, G.supported_bot]
  F_full n := by rw [R.F_full, G.supported_top]
  S_lowers n q hq _ hx := G.act_supported _ (R.S_lowers n q hq) hx
  B_preserves n q _ hx := G.act_supported _ (R.V_preserves n q) hx
  E₀_preserves := E.E₀_preserves

/-- Comparison after inserting a connection, using the coefficient-level regularizer. -/
def Insertions.comparison (t : T.Smoothing) (j : ℕ) :
    Comparison T.limitC (T.C j) (T.eval j) :=
  E.formDegree.parametrix.lifts.comparison t j

end HomDescent.Tower.Coordinates
