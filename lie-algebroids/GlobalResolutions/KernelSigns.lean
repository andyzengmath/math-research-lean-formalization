module

public import GlobalResolutions.TimeShuffles
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Sigma.Lex

@[expose] public section

/-!
# Signs in the Chen kernel

Order the arguments first by factor and then by position in that factor.
The target order puts the time directions before the cube directions.
For an increasing assignment only arguments in distinct factors can cross.
-/

open scoped Classical

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle

variable {N d : ℕ} {r : Fin N → ℕ}

/-- Pairs of arguments from different factors whose assigned order is reversed. -/
def inversions (e : Assignment r d) : ℕ :=
  let X := Σ i, Fin (r i + 1)
  (Finset.univ.filter fun p : X × X =>
    p.1.1 < p.2.1 ∧ finSumFinEquiv (e p.2) < finSumFinEquiv (e p.1)).card

/-- For a shuffle this counts all inversions in the lexicographic order on arguments. -/
theorem inversions_eq_lex {e : Assignment r d} (he : Increasing e) :
    let X := Σ i, Fin (r i + 1)
    inversions e = (Finset.univ.filter fun p : X × X =>
      Sigma.Lex (· < ·) (fun _ => (· < ·)) p.1 p.2 ∧
        finSumFinEquiv (e p.2) < finSumFinEquiv (e p.1)).card := by
  dsimp only [inversions]
  apply congrArg Finset.card
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hxy, h⟩
    exact ⟨Sigma.Lex.left _ _ hxy, h⟩
  · rintro ⟨hxy, h⟩
    cases hxy with
    | left _ _ hxy => exact ⟨hxy, h⟩
    | right _ _ hxy => exact False.elim ((he _ hxy).not_gt h)

/-- A non-shuffle has weight zero. For a shuffle the Boolean records positive sign. -/
def weight (b : ℕ) (e : Assignment r d) : Option Bool :=
  if Increasing e then some (decide (Even (b + inversions e))) else none

def signMap (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] : Option Bool → A →L[ℝ] A
  | none => 0
  | some true => ContinuousLinearMap.id ℝ A
  | some false => -ContinuousLinearMap.id ℝ A

theorem signMap_weight {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (b : ℕ) (e : Assignment r d) (x : A) :
    signMap A (weight b e) x =
      if Increasing e then (-1 : ℝ) ^ (b + inversions e) • x else 0 := by
  by_cases h : Increasing e
  · by_cases h' : Even (b + inversions e) <;>
      simp [weight, signMap, h, neg_one_pow_eq_ite, h']
  · simp [weight, signMap, h]

/-- The degree of factor `i` is `r i + 1`. Its surplus occurs once for each later factor. -/
def chenExponent (r : Fin N → ℕ) : ℕ :=
  ∑ i, (r i + 1 + (N - (i.val + 1)) * r i)

/-- The exponent is the sum of degrees plus the surplus of each proper prefix. -/
theorem chenExponent_eq_sum_prefix (r : Fin N → ℕ) :
    chenExponent r = (∑ i, (r i + 1)) + ∑ i : Fin N, ∑ j ∈ Finset.Iio i, r j := by
  rw [chenExponent, Finset.sum_add_distrib]
  congr 1
  simp_rw [← Finset.filter_gt_eq_Iio, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi, Finset.sum_const, Fin.card_Ioi,
    smul_eq_mul, Nat.sub_sub, Nat.add_comm 1]

end GlobalResolutions.Kernel.TimeShuffle
