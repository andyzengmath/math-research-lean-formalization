module

public import Submersion.Interval.Fractions.Locations
public import Submersion.Interval.Fractions.PolynomialJets

/-!
# Splitting a polynomial into nearby factors and a comparable part

The count is an upper bound. This permits dropping a far factor or a
degree-two factor in the same induction without changing the required
orders of differentiability.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Polynomial Local

variable {a B : ℝ} {f g : ℝ → ℝ} {D m : ℕ} {P : ℝ[X]}

inductive Chain (a : ℝ) : ℕ → (ℝ → ℝ) → Prop
  | one {n} : Chain a n (fun _ ↦ 1)
  | step {n f h} (hf : Near a f) (tail : Chain a n h) :
      Chain a (n+1) (fun t ↦ f t * h t)

theorem Chain.more (p : Chain a D f) : Chain a (D+1) f := by
  induction p with
  | one => exact .one
  | step h _ ih => exact .step h ih

theorem product_compare {x y u v C K : ℝ} (px : 0 ≤ x) (py : 0 ≤ y)
    (p : x ≤ C * u) (q : y ≤ K * v) : x*y ≤ C*K*(u*v) := by
  rw [mul_mul_mul_comm C K]
  exact mul_le_mul p q py (px.trans p)

def Comparable (a : ℝ) (D : ℕ) (P G : ℝ[X]) : Prop :=
  ∀ x ∈ window a, ∀ y ∈ window a,
    |P.eval x| ≤ room a ^ D * |G.eval y| ∧ |G.eval x| ≤ room a ^ D * |G.eval y|

theorem decompose (ha : 0 < a) (d : P.natDegree ≤ D) :
    ∃ (h : ℝ → ℝ) (G : ℝ[X]), Chain a D h ∧ G.natDegree ≤ P.natDegree ∧
      (∀ t, P.eval t = h t * G.eval t) ∧ Comparable a D P G := by
  induction D generalizing P with
  | zero =>
    refine ⟨_, P, .one, le_rfl, fun t ↦ (one_mul _).symm, ?_⟩
    intro x _ y _
    rw [eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0)]
    simp
  | succ D ih =>
    by_cases deg : 0 < P.natDegree
    · obtain ⟨F, hf, irr, Q, eq⟩ :=
        exists_monic_irreducible_factor P (not_isUnit_of_natDegree_pos _ deg)
      have qe : Q ≠ 0 := fun h ↦ by simp [eq, h] at deg
      have le := d
      rw [eq, natDegree_mul irr.ne_zero qe] at le
      have p := irr.natDegree_pos
      obtain ⟨g, G, chain, dg, fact, cmp⟩ := ih (P := Q) (by omega)
      rw [eq]
      rcases location ha hf irr with near | far
      · refine ⟨_, G, .step near chain, dg.trans ?_, ?_, ?_⟩
        · rw [natDegree_mul irr.ne_zero qe]
          omega
        · intro t
          rw [eval_mul, fact, mul_assoc]
        intro x hx y hy
        obtain ⟨c, b⟩ := cmp x hx y hy
        rw [eval_mul, abs_mul, pow_succ', mul_assoc]
        constructor
        · exact mul_le_mul (near.value ha hx) c (abs_nonneg _) (zero_le_one.trans (room_one ha))
        exact b.trans (le_mul_of_one_le_left ((abs_nonneg _).trans b) (room_one ha))
      refine ⟨g, F*G, chain.more, natDegree_mul_le.trans ?_, ?_, ?_⟩
      · rw [natDegree_mul irr.ne_zero qe]
        omega
      · intro t
        rw [eval_mul, eval_mul, fact, mul_left_comm]
      intro x hx y hy
      obtain ⟨c, b⟩ := cmp x hx y hy
      simp only [eval_mul, abs_mul, pow_succ']
      exact ⟨product_compare (abs_nonneg _) (abs_nonneg _) (far x hx y hy) c,
        product_compare (abs_nonneg _) (abs_nonneg _) (far x hx y hy) b⟩
    refine ⟨_, P, .one, le_rfl, fun _ ↦ (one_mul _).symm, ?_⟩
    intro x _ y _
    have le := one_le_pow₀ (n := D+1) (room_one ha)
    rw [eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0)]
    simp only [eval_C, and_self]
    exact le_mul_of_one_le_left (abs_nonneg _) le

end Submersion.Interval.Fractions
