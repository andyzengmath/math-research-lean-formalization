module

public import Submersion.Interval.Rational.Identities
public import Submersion.Interval.Rational.Induction

/-!
# Real matrices, columns and rows at the conjugate point

The same evaluation identity handles a column of the left product and
a value of a row of the right product.
-/

@[expose] public section

noncomputable section

namespace Submersion.Interval.Local.Rational

variable {p d : ℕ}

def up (p : ℕ) : (Fin p → ℝ) →ₗ[ℝ] Euclid p := (coord p).symm.toLinearMap

theorem up_inj (p : ℕ) : Function.Injective (up p) := (coord p).symm.injective

def realize (A : Mat d p) : Euclid p →ₗ[ℝ] Euclid d where
  toFun x := up d (mix A x.ofLp)
  map_add' x y := by rw [WithLp.ofLp_add, mix_add, map_add]
  map_smul' r x := by rw [WithLp.ofLp_smul, mix_smul, map_smul]; rfl

theorem realize_up (A : Mat d p) (u : Fin p → ℝ) :
    realize A (up p u) = up d (mix A u) := rfl

def matrix (T : Euclid p →ₗ[ℝ] Euclid p) := entries T.toContinuousLinearMap

theorem up_matrix (T : Euclid p →ₗ[ℝ] Euclid p) (x : Fin p → ℝ) :
    up p (mix (matrix T) x) = T (up p x) := by
  rw [matrix, entries_apply]
  rfl

theorem realize_matrix (T : Euclid p →ₗ[ℝ] Euclid p) : realize (matrix T) = T := by
  apply LinearMap.ext
  intro x
  exact up_matrix T x.ofLp

def Coeff.triple (T : Coeff (Euclid p)) : Triple p :=
  ⟨matrix T.base, matrix T.slope, matrix T.rest⟩

theorem matrix_value (T : Coeff (Euclid p)) (b t : ℝ) :
    T.triple.value b t = matrix (T.atReal b t) := by
  funext i j
  rfl

theorem real_product {D E : Coeff (Euclid p)} {b : ℝ}
    (h : ∀ t x, D.atReal b t (E.atReal b t x) = (t^2+b^2) • x) (t : ℝ) :
    mix (D.triple.value b t) (E.triple.value b t) = (t^2+b^2) • eye p := by
  apply matrix_ext
  intro v
  apply up_inj
  rw [mix_assoc, matrix_value, matrix_value, up_matrix, up_matrix, h, smul_mix, eye_mix,
    map_smul]

def liftPair (b : ℝ) (u v : Fin p → ℝ) : Twin (Euclid p) :=
  pair (up p u) (b • up p v)

def atImag (b : ℝ) (P Q : Mat d p) :=
  coupled (realize P) (b • realize Q)

theorem atImag_apply (b : ℝ) (P Q : Mat d p) (x y : Fin p → ℝ) :
    atImag b P Q (liftPair b x y) =
      liftPair b (realPart b P Q x y) (imagPart P Q x y) := by
  simp only [atImag, liftPair, realPart, imagPart, coupled_apply, LinearMap.smul_apply,
    map_smul, realize_up, map_sub, map_add]
  congr 1 <;> module

theorem atImag_matrix (T : Coeff (Euclid p)) (b : ℝ) :
    atImag b T.triple.base T.triple.slope = T.atRoot b := by
  simp only [atImag, Coeff.triple, realize_matrix, Coeff.atRoot]

def evalColumn (b : ℝ) (A C : Mat d p) (j : Fin p) :=
  liftPair b (col A j) (col C j)

theorem evaluated_column (b : ℝ) (P Q : Mat d p) (D : Coeff (Euclid p)) (j : Fin p) :
    evalColumn b (realPart b P Q D.triple.base D.triple.slope)
      (imagPart P Q D.triple.base D.triple.slope) j =
    atImag b P Q (D.atRoot b (axis _ (EuclideanSpace.basisFun (Fin p) ℝ j))) := by
  have e : D.atRoot b (axis _ (EuclideanSpace.basisFun (Fin p) ℝ j)) =
      liftPair b (col D.triple.base j) (col D.triple.slope j) := by
    rw [Coeff.axis_root]
    rfl
  rw [e, atImag_apply]
  have c (A C : Mat p p) :
      col (realPart b P Q A C) j = realPart b P Q (col A j) (col C j) := by
    rw [realPart, realPart, ← col_mix P, ← col_mix Q]
    rfl
  have l (A C : Mat p p) :
      col (imagPart P Q A C) j = imagPart P Q (col A j) (col C j) := by
    rw [imagPart, imagPart, ← col_mix P, ← col_mix Q]
    rfl
  rw [evalColumn, c, l]

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

def evalRows (b : ℝ) (u v : Rows H p) (w : H) :=
  liftPair b (atVector u w) (atVector v w)

theorem evaluated_rows (b : ℝ) (P Q : Mat d p) (u v : Rows H p) (w : H) :
    evalRows b (realPart b P Q u v) (imagPart P Q u v) w =
      atImag b P Q (evalRows b u v w) := by
  simp only [evalRows, atImag_apply, realPart, imagPart, at_sub, at_add, at_mix, at_smul]

end Submersion.Interval.Local.Rational
