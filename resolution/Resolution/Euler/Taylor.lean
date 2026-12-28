module

public import Resolution.Analysis.Hadamard
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Module
public import Mathlib.Topology.Instances.Matrix

/-!
# Taylor quotients along a line

The successive quotients of the Taylor expansion of a smooth function at `t = 0` are smooth, are
determined by the function, and turn a singular equation `t ∂ₜ Γ = M Γ` into singular equations
`(t ∂ₜ + n) Γₙ = M Γₙ + ⋯` with a constant `n` as large as we like.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff Matrix

namespace Resolution

/-- `R` is a sequence of successive quotients in a Taylor expansion at zero:
`R j t = R j 0 + t R (j + 1) t`. -/
def IsTaylor {F : Type} [AddCommGroup F] [Module ℝ F] (R : ℕ → ℝ → F) : Prop :=
  ∀ j t, R j t = R j 0 + t • R (j + 1) t

variable {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {m : ℕ}

/-- A smooth function has smooth Taylor quotients along its last variable. -/
theorem exists_taylor_quotients [CompleteSpace F] {f : X × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    ∃ R : ℕ → X × ℝ → F, (∀ j, ContDiff ℝ ∞ (R j)) ∧ R 0 = f ∧
      ∀ x, IsTaylor fun j t ↦ R j (x, t) := by
  -- By Hadamard's lemma the difference `g (x, t) - g (x, 0)` is `t` times a smooth function.
  have step (g : {g : X × ℝ → F // ContDiff ℝ ∞ g}) : ∃ h : {h : X × ℝ → F // ContDiff ℝ ∞ h},
      ∀ x t, g.1 (x, t) = g.1 (x, 0) + t • h.1 (x, t) := by
    have smooth : ContDiff ℝ ∞ fun p : X × ℝ ↦ g.1 p - g.1 (p.1, 0) :=
      g.2.sub (g.2.comp (contDiff_fst.prodMk contDiff_const))
    obtain ⟨h, sh, eq⟩ := exists_smooth_div smooth fun x ↦ sub_self _
    exact ⟨⟨h, sh⟩, fun x t ↦ sub_eq_iff_eq_add'.mp (eq x t)⟩
  choose next spec using step
  refine ⟨fun j ↦ (next^[j] ⟨f, hf⟩).1, fun j ↦ (next^[j] ⟨f, hf⟩).2, rfl, fun x j t ↦ ?_⟩
  simp only [Function.iterate_succ_apply']
  exact spec _ x t

/-- Taylor's formula with the quotients. -/
theorem IsTaylor.eq_sum {R : ℕ → ℝ → F} (h : IsTaylor R) (n : ℕ) (t : ℝ) :
    R 0 t = ∑ j ∈ Finset.range n, t ^ j • R j 0 + t ^ n • R n t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, pow_succ, mul_smul, ← smul_add, ← h n t]
    exact ih

/-- Continuous Taylor quotients are determined by the function. -/
theorem IsTaylor.unique {R R' : ℕ → ℝ → F} (h : IsTaylor R) (h' : IsTaylor R')
    (cR : ∀ j, Continuous (R j)) (cR' : ∀ j, Continuous (R' j)) (zero : R 0 = R' 0) (j : ℕ) :
    R j = R' j := by
  induction j with
  | zero => exact zero
  | succ j ih =>
    refine (cR _).ext_on (dense_compl_singleton (0 : ℝ)) (cR' _) fun t ht ↦ ?_
    have eq : R j 0 + t • R (j + 1) t = R j 0 + t • R' (j + 1) t := by
      rw [← h j t, ih, ← h' j t]
    exact smul_right_injective F ht (add_left_cancel eq)

/-- If a function vanishes on the unit interval, then so do its continuous Taylor quotients. -/
private theorem IsTaylor.eq_zero {R : ℕ → ℝ → F} (h : IsTaylor R) (cR : ∀ j, Continuous (R j))
    (zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, R 0 t = 0) (n : ℕ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, R n t = 0 := by
  induction n with
  | zero => exact zero
  | succ n ih =>
    have pos : Set.Ioc (0 : ℝ) 1 ⊆ {t | R (n + 1) t = 0} := fun t ht ↦ by
      have eq := h n t
      rw [ih t (Set.Ioc_subset_Icc_self ht), ih 0 (by simp), zero_add] at eq
      exact (smul_eq_zero.mp eq.symm).resolve_left ht.1.ne'
    have all := closure_minimal pos (isClosed_eq (cR (n + 1)) continuous_const)
    rwa [closure_Ioc zero_ne_one] at all

/-- The Taylor quotients satisfy `Rⱼ' = Rⱼ₊₁ + t Rⱼ₊₁'`. -/
private theorem IsTaylor.deriv_eq {R : ℕ → ℝ → F} (h : IsTaylor R) {j : ℕ} {t : ℝ}
    (dR : DifferentiableAt ℝ (R (j + 1)) t) :
    deriv (R j) t = R (j + 1) t + t • deriv (R (j + 1)) t := by
  have line : HasDerivAt (R j) (t • deriv (R (j + 1)) t + (1 : ℝ) • R (j + 1) t) t :=
    (((hasDerivAt_id t).smul dR.hasDerivAt).const_add (R j 0)).congr_of_eventuallyEq
      (.of_forall (h j))
  rw [line.deriv, one_smul, add_comm]

/-- The defects of the singular equations for the Taylor quotients are the Taylor quotients of the
defect of the equation for the function itself. -/
private theorem IsTaylor.defect {R : ℕ → ℝ → Fin m → ℝ} {S : ℕ → ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hR : IsTaylor R) (hS : IsTaylor S) (dR : ∀ j, Differentiable ℝ (R j)) :
    IsTaylor fun n t ↦ t • deriv (R n) t + (n : ℝ) • R n t -
      (S 0 t *ᵥ R n t + ∑ j : Fin n, S (n - j) t *ᵥ R j 0) := by
  intro n t
  have first : S 0 t *ᵥ R n t =
      S 0 0 *ᵥ R n 0 + t • (S 1 t *ᵥ R n 0) + t • (S 0 t *ᵥ R (n + 1) t) := by
    rw [← Matrix.smul_mulVec, ← Matrix.add_mulVec, ← hS 0 t, ← Matrix.mulVec_smul,
      ← Matrix.mulVec_add, ← hR n t]
  have rest : ∑ j : Fin n, S (n - j) t *ᵥ R j 0 =
      ∑ j : Fin n, S (n - j) 0 *ᵥ R j 0 + t • ∑ j : Fin n, S (n + 1 - j) t *ᵥ R j 0 := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hS (n - j) t, Matrix.add_mulVec, Matrix.smul_mulVec, ← Nat.sub_add_comm j.2.le]
  simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel_left,
    Nat.cast_add_one]
  rw [first, rest, hR.deriv_eq (dR (n + 1) t), hR n t]
  module

/-- The Taylor quotients of a solution of `t ∂ₜ Γ = M Γ` solve singular equations with a large
constant. -/
theorem IsTaylor.remainder_equation {R : ℕ → ℝ → Fin m → ℝ}
    {S : ℕ → ℝ → Matrix (Fin m) (Fin m) ℝ} (hR : IsTaylor R) (hS : IsTaylor S)
    (sR : ∀ j, ContDiff ℝ 1 (R j)) (cS : ∀ j a b, Continuous fun t ↦ S j t a b)
    (eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • deriv (R 0) t = S 0 t *ᵥ R 0 t) (n : ℕ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, t • deriv (R n) t + (n : ℝ) • R n t =
      S 0 t *ᵥ R n t + ∑ j : Fin n, S (n - j) t *ᵥ R j 0 := by
  have cont (j : ℕ) : Continuous (S j) := continuous_matrix (cS j)
  have cD (n : ℕ) : Continuous fun t ↦ t • deriv (R n) t + (n : ℝ) • R n t -
      (S 0 t *ᵥ R n t + ∑ j : Fin n, S (n - j) t *ᵥ R j 0) := by
    have cR := (sR n).continuous
    have cR' := (sR n).continuous_deriv le_rfl
    fun_prop
  -- The defect of the first equation vanishes, hence so do its Taylor quotients.
  have zero := (hR.defect hS fun j ↦ (sR j).differentiable one_ne_zero).eq_zero cD
    (fun t ht ↦ by simp [eq t ht]) n
  exact fun t ht ↦ sub_eq_zero.mp (zero t ht)

end Resolution
