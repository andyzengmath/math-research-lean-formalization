module

public import Submersion.Factorization.Lift.Euclidean
public import Submersion.Factorization.Lift.Wronskian

/-!
# Frobenius estimates by contraction against fixed vectors

A scalar contraction commutes with every derivative and has norm at
most one for two test vectors in the closed unit balls.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compatibility

open Lift

variable {p q : ℕ} {x : ℝ} {F : Fin p → Fin q → ℝ → ℝ}
  {n : Fin p → ℝ → ℝ} {m : Fin q → ℝ → ℝ} {h : ℝ → ℝ}
  {a : Fin p → ℝ} {b : Fin q → ℝ}

def component (n : Fin p → ℝ → ℝ) (a : Fin p → ℝ) (t : ℝ) := ∑ i, a i * n i t

def test (F : Fin p → Fin q → ℝ → ℝ) (a : Fin p → ℝ) (b : Fin q → ℝ) (t : ℝ) :=
  ∑ i, ∑ j, (a i * b j) * F i j t

def cost (F : Fin p → Fin q → ℝ → ℝ) (k : ℕ) :=
  mag (fun i j ↦ iteratedDeriv k (F i j))

theorem cost_nonneg (F : Fin p → Fin q → ℝ → ℝ) (k : ℕ) (x : ℝ) :
    0 ≤ cost F k x := mag_nonneg _ _

theorem test_value (e : ∀ i j, F i j x = h x * n i x * m j x)
    (a : Fin p → ℝ) (b : Fin q → ℝ) :
    test F a b x = h x * component n a x * component m b x := by
  unfold test component
  rw [mul_assoc (h x), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [e]; ring

theorem test_norm (ua : ∑ i, a i ^ 2 ≤ 1) (ub : ∑ j, b j ^ 2 ≤ 1) :
    |test F a b x| ≤ mag F x := by
  have le := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun t : Fin p × Fin q ↦ a t.1 * b t.2) (fun t ↦ F t.1 t.2 x)
  simp only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul] at le
  have nn : 0 ≤ ∑ j, b j^2 := by positivity
  apply abs_le_of_sq_le_sq _ (mag_nonneg F x)
  rw [mag_sq]
  exact le.trans (mul_le_of_le_one_left (energy_nonneg F x)
    ((mul_le_of_le_one_left nn ua).trans ub))

theorem test_jet (k : ℕ) (s : ∀ i j, ContDiffAt ℝ k (F i j) x)
    (a : Fin p → ℝ) (b : Fin q → ℝ) :
    iteratedDeriv k (test F a b) x =
      test (fun i j ↦ iteratedDeriv k (F i j)) a b x := by
  have d (i j) : ContDiffAt ℝ k (fun y ↦ a i * b j * F i j y) x :=
    contDiffAt_const.mul (s i j)
  unfold test
  rw [iteratedDeriv_fun_sum (f := fun i y ↦ ∑ j, a i * b j * F i j y)
    (fun i _ ↦ ContDiffAt.sum fun j _ ↦ d i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_fun_sum (f := fun j y ↦ a i * b j * F i j y) (fun j _ ↦ d i j)]
  exact Finset.sum_congr rfl fun j _ ↦ iteratedDeriv_const_mul _ (s i j)

theorem test_bound (k : ℕ) (s : ∀ i j, ContDiffAt ℝ k (F i j) x)
    (ua : ∑ i, a i ^ 2 ≤ 1) (ub : ∑ j, b j ^ 2 ≤ 1) :
    |iteratedDeriv k (test F a b) x| ≤ cost F k x := by
  rw [test_jet k s]
  exact test_norm ua ub

end Submersion.Factorization.Compatibility
