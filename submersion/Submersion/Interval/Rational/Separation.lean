module

public import Submersion.Interval.Rational.Comparison

/-!
# A uniform choice of the two quadratic factors

The projection is chosen from the left residue alone. Small singular
values control its image, and the small product controls the component
of the right residue on the complementary subspace.
-/

@[expose] public section

noncomputable section

namespace Submersion.Interval.Local.Rational

open Module

variable {p d n : ℕ} {b B : ℝ}
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

def dim (p : ℕ) : ℝ := finrank ℝ (Euclid p)
def totalDim (p : ℕ) : ℝ := finrank ℝ (Twin (Euclid p))

theorem dim_nonneg (p) : 0 ≤ dim p := Nat.cast_nonneg _
theorem total_nonneg (p) : 0 ≤ totalDim p := Nat.cast_nonneg _

theorem cut_invariant (b : ℝ) (P Q : Mat d p) (n : ℕ) :
    Invariant (Separate.proj (atImag b P Q) (b^n)) := spectral_invariant _ _ _

theorem selected_left (pb : 0 < b) (le : b ≤ 1) (P Q : Mat d p)
    (h : Invariant (Separate.proj (atImag b P Q) (b^n))) :
    let D := (Factors.left h b).triple
    Small b n (totalDim p * (4*dim p)) (realPart b P Q D.base D.slope)
      (imagPart P Q D.base D.slope) := by
  have size := dim_nonneg p
  have t := total_nonneg p
  have bound := (Factors.bounds h pb le).1.root size pb le
  apply small_columns pb (by positivity)
  intro j
  rw [evaluated_column]
  let v := axis (Euclid p) (EuclideanSpace.basisFun (Fin p) ℝ j)
  have c : ‖v‖ = 1 := (axis_norm _).trans
    ((EuclideanSpace.basisFun (Fin p) ℝ).orthonormal.norm_eq_one j)
  have u := bound v
  rw [c, mul_one] at u
  have e := Separate.small (atImag b P Q) (pow_pos pb n) ((Factors.left h b).atRoot b v)
  rw [Factors.image h pb le] at e
  exact e.trans ((mul_le_mul_of_nonneg_left u (by positivity)).trans_eq
    (by unfold totalDim dim; ring))

theorem selected_right (pb : 0 < b) (le : b ≤ 1) (k : 0 ≤ B)
    (P Q : Mat d p) (u v : Rows H p)
    (s : Small b (n*2) B (realPart b P Q u v) (imagPart P Q u v))
    (h : Invariant (Separate.proj (atImag b P Q) (b^n))) :
    let E := (Factors.right h b).triple
    Small b n (4*dim p * totalDim p * (2*√(d:ℝ)*B)) (realPart b E.base E.slope u v)
      (imagPart E.base E.slope u v) := by
  let X := atImag b P Q
  let L := Separate.proj X (b^n)
  let T := (Factors.right h b).atRoot b
  have size := dim_nonneg p
  have t := total_nonneg p
  have bound := (Factors.bounds h pb le).2.root size pb le
  apply small_rows pb (by positivity)
  intro w
  rw [evaluated_rows, atImag_matrix]
  let y := evalRows b u v w
  have e : ‖X y‖ ≤ 2*√(d:ℝ)*B*b^(n*2)*‖w‖ := by
    have a := s.rows pb w
    rw [evaluated_rows] at a
    exact a
  have c : b^n * ‖y - L y‖ ≤ totalDim p * (2*√(d:ℝ)*B*b^(n*2)*‖w‖) :=
    (Separate.large X (pow_pos pb n) y).trans (mul_le_mul_of_nonneg_left e t)
  have z : T (L y) = 0 := Factors.kill h pb le y
  have est : ‖T y‖ ≤ 4*dim p * ‖y - L y‖ := by
    have eq : T y = T (y - L y) := by rw [map_sub, z, sub_zero]
    rw [eq]
    exact bound _
  apply est.trans
  apply (mul_le_mul_iff_of_pos_left (pow_pos pb n)).mp
  rw [mul_left_comm (b^n)]
  refine (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 4*dim p)).trans_eq ?_
  rw [pow_mul]
  ring

/-- Uniform conditional-error splitting in all finite sizes. -/
theorem matrix_choice (d p : ℕ) : MatrixChoice d p := by
  intro B k
  let K := totalDim p * (4*dim p)
  let M := 4*dim p * totalDim p * (2*√(d:ℝ)*B)
  let F := max (dim p) (max K M)
  have small : dim p ≤ F := le_max_left _ _
  have nonneg := dim_nonneg p
  refine ⟨F, nonneg.trans small, ?_⟩
  intro H _ _ _ b pb le n P Q u v _ _ _ _ s
  have h := cut_invariant b P Q n
  obtain ⟨l, r⟩ := Factors.bounds h pb le
  have weak {T : Triple p} (e : T.Bounded (dim p)) : T.Bounded F :=
    ⟨e.base.trans small, e.slope.trans small, e.rest.trans small⟩
  exact ⟨_, _, weak (l.matrix_bound nonneg), weak (r.matrix_bound nonneg),
    real_product (Factors.product h pb le),
    (selected_left pb le P Q h).weaken pb.le ((le_max_left _ _).trans (le_max_right _ _)),
    (selected_right pb le k P Q u v s h).weaken pb.le
      ((le_max_right _ _).trans (le_max_right _ _))⟩

end Submersion.Interval.Local.Rational
