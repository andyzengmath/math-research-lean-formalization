module

public import Submersion.Interval.Fractions.PairChoice
public import Submersion.Interval.Fractions.Thin

/-!
# Quadratic removal when the imaginary part dominates a fixed power of the radius

The order required in the product is fixed before the input. The
spectral construction produces two polynomial matrices of degree at most
two, and the quotient bounds absorb the remaining affine errors.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local Local.Rational Polynomial

variable {a z c β ρ K J : ℝ} {b q r m : ℕ}

def polynomialBlock (T : Triple r) (z β t : ℝ) := T.value β (t-z)

theorem polynomial_entries (T : Triple r) (z β : ℝ) :
    Entries a 2 (polynomialBlock T z β) := by
  intro i j
  let P : ℝ[X] := (X-C z)^2+C (β^2)
  let R := P * C (T.rest i j) + (C (T.base i j) + (X-C z) * C (T.slope i j))
  have d : R.natDegree ≤ 2 := by
    apply (natDegree_add_le ..).trans
    refine max_le ((natDegree_mul_C_le ..).trans ?_) ((natDegree_add_le ..).trans ?_)
    · unfold P
      rw [natDegree_add_C, natDegree_pow, natDegree_X_sub_C]
    exact max_le (by simp) ((natDegree_mul_C_le ..).trans (by simp))
  simpa [R, P, polynomialBlock, Triple.value] using Regular.poly (a := a) d

def tripleCost (a : ℝ) (m : ℕ) (J K : ℝ) := max K (2^m*J*K + affineCost a m K)

theorem expand_polynomial (ha : 0 < a) (h : Radius a z c β ρ)
    (bj : Bound (window a) m (quad z β) J) {T : Triple r} (bt : T.Bounded K) :
    PairExpansion a z β m (tripleCost a m J K) (polynomialBlock T z β) T.base T.slope := by
  have l : K ≤ tripleCost a m J K := le_max_left _ _
  have rest := constant_bound (I := window a) m bt.rest
  have low := affine_jets ha h.center.center m bt.base bt.slope
  exact ⟨((bj.smul rest).add low).weaken (le_max_right _ _), bt.base.trans l,
    bt.slope.trans l, _, rest.weaken l, fun _ _ ↦ rfl⟩

theorem thick_pair (ha : 0 < a) (m L : ℕ) :
    ∃ s, m ≤ s ∧ PairOrder a b q r m s (fun β ρ ↦ ρ^L ≤ β) := by
  let n := L*((m+3)*2) + m
  let s := (n+1)+(n+1+3)
  have le : L*((m+3)*2) ≤ n+1 := by unfold n; omega
  have mn : m ≤ n+1 := by unfold n; omega
  have ns : n+1 ≤ s := by unfold s; omega
  refine ⟨s, mn.trans ns, ?_⟩
  intro D B pb
  obtain ⟨A, pa, expand⟩ := pair_expansion ha (n+1) pb
  obtain ⟨K, pk, choose⟩ := choose_pair b q r (residue_nonneg ha n r pa pb)
  obtain ⟨J, _, bj⟩ := near_jets ha m
  let T := tripleCost a m J K
  let X := pairCost a m r A T + errorCost a m K
  let Y := pairCost a m r T A + errorCost a m K
  have x : 0 ≤ X := by
    have t : 0 ≤ T := pk.trans (le_max_left _ _)
    have rc := recip_nonneg m
    unfold X pairCost productCost errorCost affineCost stretch
    positivity
  refine ⟨degreeCost r D, max X Y, x.trans (le_max_left _ _), ?_⟩
  intro z c β ρ Z R W h thick regZ regR bz br bw eq
  obtain ⟨P, Q, e⟩ := expand z c β ρ h _ Z bz
  obtain ⟨U, V, f⟩ := expand z c β ρ h _ R br
  have small := product_residue ha h thick le e f (bw.lower ns) eq
  obtain ⟨D', E, d, t, de, left, right⟩ :=
    choose β h.pos (h.imag.trans h.high) (m+3) P Q U V small
  have bq := bj _ h.factor
  have l := pair_quotient ha h (e.lower mn) (expand_polynomial ha h bq d) pk left
  have u := pair_quotient ha h (expand_polynomial ha h bq t) (f.lower mn) pk right
  exact frame_off ha h.factor (fun y _ ↦ (quad_pos z h.pos y).ne') regZ regR bw
    (polynomial_entries D' z β) (polynomial_entries E z β)
    (fun y _ ↦ de (y-z)) eq (l.weaken (le_max_left _ _)) (u.weaken (le_max_right _ _))

end Submersion.Interval.Fractions
