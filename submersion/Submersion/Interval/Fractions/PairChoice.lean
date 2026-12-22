module

public import Submersion.Interval.Fractions.PairProduct
public import Submersion.Interval.Rational.Separation

/-!
# The conjugate-root choice in column coordinates

Use the same spectral projection for every right column. Conversion to
Euclidean coordinates only costs the dimension of the displayed matrix.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local Local.Rational

variable {b q r n : ℕ} {β B : ℝ} {A C : Mat b q}

theorem evaluated_product (β : ℝ) (P Q : Mat b r) (U V : Mat r q) (j : Fin q) :
    evalColumn β (realPart β P Q U V) (imagPart P Q U V) j =
      atImag β P Q (evalColumn β U V j) := by
  rw [evalColumn, evalColumn, atImag_apply]
  have l : col (realPart β P Q U V) j = realPart β P Q (col U j) (col V j) := by
    rw [Rational.realPart, Rational.realPart, ← column_mul, ← column_mul]
    rfl
  have m : col (imagPart P Q U V) j = imagPart P Q (col U j) (col V j) := by
    rw [imagPart, imagPart, ← column_mul, ← column_mul]
    rfl
  rw [l, m]

theorem evaluated_bound (p : 0 < β) (s : Rational.Small β n B A C) (j : Fin q) :
    ‖evalColumn β A C j‖ ≤ 2 * √(b:ℝ) * B * β^n := by
  have k := Real.sqrt_nonneg (b:ℝ)
  have l := (up_norm _).trans (mul_le_mul_of_nonneg_left ((norm_column A j).trans s.re) k)
  have c : ‖β • C‖ ≤ B * β^n := by rw [norm_smul, Real.norm_of_nonneg p.le]; exact s.im
  have m := (up_norm _).trans (mul_le_mul_of_nonneg_left
    ((norm_column (β • C) j).trans c) k)
  unfold evalColumn liftPair
  rw [← map_smul]
  exact (pair_le _ _).trans ((add_le_add l m).trans_eq (by ring))

theorem right_choice (p : 0 < β) (le : β ≤ 1) (k : 0 ≤ B)
    (P Q : Mat b r) (U V : Mat r q)
    (s : Rational.Small β (n*2) B (realPart β P Q U V) (imagPart P Q U V))
    (h : Invariant (Separate.proj (atImag β P Q) (β^n))) :
    let E := (Factors.right h β).triple
    Rational.Small β n (4*dim r * totalDim r * (2*√(b:ℝ)*B))
      (realPart β E.base E.slope U V) (imagPart E.base E.slope U V) := by
  let X := atImag β P Q
  let L := Separate.proj X (β^n)
  let T := (Factors.right h β).atRoot β
  have size := dim_nonneg r
  have t := total_nonneg r
  have bound := (Factors.bounds h p le).2.root size p le
  apply small_columns p (by positivity)
  intro j
  rw [evaluated_product, atImag_matrix]
  let y := evalColumn β U V j
  have e : ‖X y‖ ≤ 2*√(b:ℝ)*B*β^(n*2) := by
    have a := evaluated_bound p s j
    rw [evaluated_product] at a
    exact a
  have c : β^n * ‖y - L y‖ ≤ totalDim r * (2*√(b:ℝ)*B*β^(n*2)) :=
    (Separate.large X (pow_pos p n) y).trans (mul_le_mul_of_nonneg_left e t)
  have z : T (L y) = 0 := Factors.kill h p le y
  have est : ‖T y‖ ≤ 4*dim r * ‖y - L y‖ := by
    have eq : T y = T (y - L y) := by rw [map_sub, z, sub_zero]
    rw [eq]
    exact bound _
  apply est.trans
  apply (mul_le_mul_iff_of_pos_left (pow_pos p n)).mp
  rw [mul_left_comm (β^n)]
  refine (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 4*dim r)).trans_eq ?_
  rw [pow_mul]
  ring

theorem choose_pair (b q r : ℕ) (k : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : ℝ, 0 < β → β ≤ 1 →
      ∀ (n : ℕ) (P Q : Mat b r) (U V : Mat r q),
      Rational.Small β (n*2) B (realPart β P Q U V) (imagPart P Q U V) →
      ∃ D E : Triple r, D.Bounded K ∧ E.Bounded K ∧
        (∀ x, mix (D.value β x) (E.value β x) = (x^2+β^2) • eye r) ∧
        Rational.Small β n K (realPart β P Q D.base D.slope) (imagPart P Q D.base D.slope) ∧
        Rational.Small β n K (realPart β E.base E.slope U V) (imagPart E.base E.slope U V) := by
  let F := max (dim r) (max (totalDim r * (4*dim r))
    (4*dim r * totalDim r * (2*√(b:ℝ)*B)))
  have l : dim r ≤ F := le_max_left _ _
  have d := dim_nonneg r
  refine ⟨F, d.trans l, ?_⟩
  intro β p le n P Q U V s
  have h := cut_invariant β P Q n
  obtain ⟨left, right⟩ := Factors.bounds h p le
  have weak {T : Triple r} (e : T.Bounded (dim r)) : T.Bounded F :=
    ⟨e.base.trans l, e.slope.trans l, e.rest.trans l⟩
  exact ⟨_, _, weak (left.matrix_bound d), weak (right.matrix_bound d),
    real_product (Factors.product h p le),
    (selected_left p le P Q h).weaken p.le ((le_max_left _ _).trans (le_max_right _ _)),
    (right_choice p le k P Q U V s h).weaken p.le
      ((le_max_right _ _).trans (le_max_right _ _))⟩

end Submersion.Interval.Fractions
