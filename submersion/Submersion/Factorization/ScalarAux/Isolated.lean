module

public import Submersion.Factorization.ScalarAux.Signs
public import Submersion.Factorization.Bony.Theorems

/-!
# Smooth factors at an isolated flat zero

One component of finite-order data suffices for smoothness of the
unsigned square root. For larger input widths the four-square theorem
already gives the claimed output dimension.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.ScalarAux

variable {n k : ℕ} {I : Set ℝ} {f : ℝ → ℝ}

theorem pad (op : IsOpen I) (h : SquaresOn I f n) (le : n ≤ k) : SquaresOn I f k := by
  induction k, le using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    obtain ⟨u, su, e, _⟩ := ih
    let w : Fin (k+1) → ℝ → ℝ := Fin.lastCases (fun _ ↦ 0) u
    apply squares_of_identity op w
    · intro i
      induction i using Fin.lastCases with
      | last => simpa [w] using (contDiffOn_const (s := I) (𝕜 := ℝ) (n := ∞) (c := (0:ℝ)))
      | cast i => simpa [w] using su i
    · intro x hx
      rw [Fin.sum_univ_castSucc]
      simpa [w] using e x hx

/-- The witnesses need only exist as separate germs for the different orders. -/
def FiniteGerms (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ v : Fin n → ℝ → ℝ, (∀ i, ContDiffAt ℝ m (v i) 0) ∧
    f =ᶠ[𝓝 0] fun t ↦ ∑ i, v i t ^ 2

theorem smooth_root (op : IsOpen I) (mem : 0 ∈ I) (s : ContDiffOn ℝ ∞ f I)
    (off : ∀ x ∈ I, x ≠ 0 → f x ≠ 0) (flat : FlatAt f 0) (h : FiniteGerms f 1) :
    ContDiffOn ℝ ∞ (fun t ↦ √(f t)) I := by
  apply contDiffOn_infty.mpr
  intro m
  obtain ⟨v, sv, eq⟩ := h (m+1+(m+1)) (by omega)
  have sq : f =ᶠ[𝓝 0] fun t ↦ (v 0 t)^2 := by simpa using eq
  have p : ContDiffOn ℝ ∞ (fun t ↦ √(f t)) (I \ {0}) :=
    (s.mono sdiff_subset).sqrt fun x hx ↦ off x hx.1 hx.2
  refine regular_of_signs (g := v 0) op p ?_ (by simp [show f 0 = 0 by simpa using flat 0])
    ((sv 0).of_le (by exact_mod_cast (by omega : m+1 ≤ m+1+(m+1))))
    (jets_of_sum_sq (m := m+1) sv eq flat 0)
  filter_upwards [sq.eventuallyEq_nhds, op.eventually_mem mem,
    (sv 0).eventually (by rw [← WithTop.coe_natCast]; exact
      WithTop.coe_injective.ne (ENat.natCast_ne_top _))] with x e hx dx ne
  have nz : v 0 x ≠ 0 := by
    intro a
    exact off _ hx ne (by rw [e.eq_of_nhds, a]; simp)
  rcases lt_or_gt_of_ne nz with neg | pos
  · right
    filter_upwards [e, dx.continuousAt.eventually (gt_mem_nhds neg)] with t et ht
    rw [et, Real.sqrt_sq_eq_abs, abs_of_neg ht, Pi.neg_apply]
  · left
    filter_upwards [e, dx.continuousAt.eventually (lt_mem_nhds pos)] with t et ht
    rw [et, Real.sqrt_sq ht.le]

theorem isolated_upgrade (op : IsOpen I) (conn : I.OrdConnected) (mem : 0 ∈ I)
    (s : ContDiffOn ℝ ∞ f I) (nn : ∀ x ∈ I, 0 ≤ f x)
    (off : ∀ x ∈ I, x ≠ 0 → f x ≠ 0) (flat : FlatAt f 0)
    (pos : 0 < n) (h : FiniteGerms f n) : SquaresOn I f (2*n) := by
  by_cases one : n = 1
  · subst n
    have r := smooth_root op mem s off flat h
    apply pad (n := 1) op _ (by decide)
    apply squares_of_identity op (fun _ t ↦ √(f t)) (fun _ ↦ r)
    exact fun x hx ↦ by simp [Real.sq_sqrt (nn x hx)]
  exact pad op (Bony.four_squares I ⟨0, mem⟩ op conn f s nn) (by omega)

end Submersion.Factorization.ScalarAux
