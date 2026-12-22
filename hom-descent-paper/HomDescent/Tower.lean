module

public import HomDescent.Basic

/-!
# Banach towers

Index zero denotes the first admissible level. In the shifted application, index
`r` thus denotes level `b + N + r`. The transitions may have kernels and need
not have dense image.
-/

@[expose] public section

noncomputable section

namespace HomDescent

/-- A tower of Banach cochain spaces with contractive chain maps between levels. -/
structure Tower where
  X : ℕ → Type*
  [group : ∀ n, NormedAddCommGroup (X n)]
  [space : ∀ n, NormedSpace ℂ (X n)]
  [complete : ∀ n, CompleteSpace (X n)]
  C : ∀ n, Cochain (X n)
  down : ∀ {m n : ℕ}, n ≤ m → X m →L[ℂ] X n
  down_self : ∀ n x, down (le_refl n) x = x
  down_comp : ∀ {k m n} (h : n ≤ m) (h' : m ≤ k) x,
    down h (down h' x) = down (h.trans h') x
  contract : ∀ {m n} (h : n ≤ m) x, ‖down h x‖ ≤ ‖x‖
  down_chain : ∀ {m n} (h : n ≤ m) x, (C n).d (down h x) = down h ((C m).d x)
  down_degree : ∀ {m n} (h : n ≤ m), HasDegree (C m) (C n) (down h) 0

attribute [instance] Tower.group Tower.space Tower.complete

namespace Tower

variable (T : Tower)

/-- One step down the tower. -/
abbrev ρ (n : ℕ) := T.down (Nat.le_succ n)

/-- Bounded homotopies and closed lifts in Proposition 4.2. -/
structure Lifts where
  s : ∀ n, T.X n →L[ℂ] T.X n
  K : ∀ n, T.X n →L[ℂ] T.X (n + 1)
  s_degree : ∀ n, HasDegree (T.C n) (T.C n) (s n) (-1)
  K_degree : ∀ n, HasDegree (T.C n) (T.C (n + 1)) (K n) 0
  s_compat : ∀ n x, T.ρ n (s (n + 1) x) = s n (T.ρ n x)
  K_compat : ∀ n x, T.ρ (n + 1) (K (n + 1) x) = K n (T.ρ n x)
  K_chain : ∀ n x, (T.C (n + 1)).d (K n x) = K n ((T.C n).d x)
  homotopy : ∀ n x, x - T.ρ n (K n x) = (T.C n).d (s n x) + s n ((T.C n).d x)

/-- The second adjacent homotopy follows from the first by compatibility. -/
theorem Lifts.next_homotopy {T : Tower} (a : T.Lifts) (n : ℕ) (x : T.X (n + 1)) :
    x - a.K n (T.ρ n x) =
      (T.C (n + 1)).d (a.s (n + 1) x) + a.s (n + 1) ((T.C (n + 1)).d x) := by
  rw [← a.K_compat, a.homotopy]

end Tower
end HomDescent
