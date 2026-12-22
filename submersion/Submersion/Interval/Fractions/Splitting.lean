module

public import Submersion.Interval.Fractions.Iteration

/-!
# The quantitative reduction to linear and quadratic removal

The input is regular on the whole closed interval. The constants and
orders in this reduction are independent of the zeros of the pivot
and of the coefficients in the rational matrix.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Polynomial Local

variable {a : ℝ} {b q r D m : ℕ}

theorem Removal.cases {P Q R : (ℝ → ℝ) → Prop}
    (hp : Removal a b q r P) (hq : Removal a b q r Q)
    (h : ∀ f, R f → P f ∨ Q f) : Removal a b q r R := by
  intro m
  obtain ⟨u, mu, p⟩ := hp m
  obtain ⟨v, _, q⟩ := hq m
  refine ⟨max u v, mu.trans (le_max_left _ _), ?_⟩
  intro D B pos
  obtain ⟨E, K, k, ep⟩ := p D B pos
  obtain ⟨F, J, _, eq⟩ := q D B pos
  refine ⟨max E F, max K J, k.trans (le_max_left _ _), ?_⟩
  intro f Z Y W hf z y bz by' bw e
  rcases h f hf with w | w
  · have le : u ≤ max u v := le_max_left _ _
    exact (ep f Z Y W w z y (bz.lower le) (by'.lower le) (bw.lower le) e).enlarge
      (le_max_left _ _) (le_max_left _ _)
  have le : v ≤ max u v := le_max_right _ _
  exact (eq f Z Y W w z y (bz.lower le) (by'.lower le) (bw.lower le) e).enlarge
    (le_max_right _ _) (le_max_right _ _)

def Lines (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ z : ℝ, |z| ≤ a+1 ∧ f = fun t ↦ t-z

def Pairs (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ z β : ℝ, |z| ≤ a+1 ∧ 0 < β ∧ β ≤ 1 ∧ f = quad z β

theorem block_of_near (ha : 0 < a) (step : Removal a b q r (Near a)) : Block a b q r D m := by
  obtain ⟨s, _, run⟩ := remove_chain ha step D m
  obtain ⟨K, _, inv⟩ := unit_jets ha D s
  obtain ⟨J, jp, poly⟩ := polynomial_jets ha s D zero_le_one
  have l : 1 ≤ max 1 (2^s * K * J) := le_max_left _ _
  obtain ⟨E, B, pb, solve⟩ := run (D+D) _ (zero_le_one.trans l)
  refine ⟨s, E, B, pb, ?_⟩
  intro P Y Z W small hit sy z bz bw eq
  obtain ⟨h, G, chain, d, fact, cmp⟩ := decompose ha small.1
  have deg := d.trans small.1
  obtain ⟨nz, bi⟩ := inv P G deg cmp hit
  have by' : Bound (window a) s (evaluation Y) J :=
    Bound.pi jp fun i ↦ Bound.pi jp fun j ↦ poly (Y i j) (sy i j).1 (sy i j).2
  have yr : Entries a (D+D) (fun t ↦ (G.eval t)⁻¹ • evaluation Y t) :=
    fun i j ↦ (regular_inverse deg nz).mul (Regular.poly (sy i j).1)
  refine solve h Z _ W chain (z.weaken (Nat.le_add_right _ _)) yr
    (bz.weaken l) ((bi.smul by').weaken (le_max_right _ _)) (bw.weaken l) ?_
  intro t ht
  rw [mix_smul, ← eq t ht, fact, mul_comm, mul_smul, inv_smul_smul₀ (nz t ht)]

theorem of_removal (ha : 0 < a) (lin : Removal a b q r (Lines a))
    (pair : Removal a b q r (Pairs a)) : RationalFactors a b q r D m := by
  apply reduction ha
  apply block_of_near ha
  refine lin.cases pair ?_
  intro f h
  cases h with
  | linear z hz => exact .inl ⟨z, hz, rfl⟩
  | quadratic z β hz p l => exact .inr ⟨z, β, hz, p, l, rfl⟩

end Submersion.Interval.Fractions
