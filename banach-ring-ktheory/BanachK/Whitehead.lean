module

public import BanachK.KZero

/-!
# Conjugating idempotents by block unipotent matrices

For rectangular matrices `u` and `v` over a ring, `whitehead u v` is a product of three block
unipotent matrices, so it is invertible for all `u` and `v`. When `p = v * u` and `q = u * v` are
idempotents, it conjugates `p ⊕ 0` to `0 ⊕ q` (`whitehead_conj`).

This turns an equivalence of idempotents into a conjugation by a matrix whose entries, and those of
its inverse, are polynomials in the entries of `u` and `v`. The matrix is therefore compatible with
ring homomorphisms (`mapUnit_whitehead`), and it depends continuously on `u` and `v` over a
topological ring.
-/

@[expose] public section

namespace BanachK

open Matrix

variable {R S : Type*} [Ring R] [Ring S]
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The block unipotent matrix with `u` below the diagonal. -/
def lowerUnipotent (u : Matrix n m R) : Matrix (m ⊕ n) (m ⊕ n) R := fromBlocks 1 0 u 1

/-- The block unipotent matrix with `v` above the diagonal. -/
def upperUnipotent (v : Matrix m n R) : Matrix (m ⊕ n) (m ⊕ n) R := fromBlocks 1 v 0 1

theorem lowerUnipotent_mul (u u' : Matrix n m R) :
    lowerUnipotent u * lowerUnipotent u' = lowerUnipotent (u + u') := by
  simp [lowerUnipotent, fromBlocks_multiply]

theorem upperUnipotent_mul (v v' : Matrix m n R) :
    upperUnipotent v * upperUnipotent v' = upperUnipotent (v + v') := by
  simp [upperUnipotent, fromBlocks_multiply, add_comm]

omit [Fintype m] [Fintype n] in
@[simp]
theorem lowerUnipotent_zero : lowerUnipotent (0 : Matrix n m R) = 1 := fromBlocks_one

omit [Fintype m] [Fintype n] in
@[simp]
theorem upperUnipotent_zero : upperUnipotent (0 : Matrix m n R) = 1 := fromBlocks_one

/-- The product of three block unipotents which conjugates `v * u ⊕ 0` to `0 ⊕ u * v` when these
are idempotents. It is invertible for all `u` and `v`. -/
def whitehead (u : Matrix n m R) (v : Matrix m n R) : (Matrix (m ⊕ n) (m ⊕ n) R)ˣ where
  val := lowerUnipotent u * upperUnipotent (-v) * lowerUnipotent u
  inv := lowerUnipotent (-u) * upperUnipotent v * lowerUnipotent (-u)
  val_inv := by
    calc lowerUnipotent u * upperUnipotent (-v) * lowerUnipotent u *
          (lowerUnipotent (-u) * upperUnipotent v * lowerUnipotent (-u))
        = lowerUnipotent u * (upperUnipotent (-v) * (lowerUnipotent u * lowerUnipotent (-u)) *
          upperUnipotent v) * lowerUnipotent (-u) := by simp only [Matrix.mul_assoc]
      _ = 1 := by simp [lowerUnipotent_mul, upperUnipotent_mul]
  inv_val := by
    calc lowerUnipotent (-u) * upperUnipotent v * lowerUnipotent (-u) *
          (lowerUnipotent u * upperUnipotent (-v) * lowerUnipotent u)
        = lowerUnipotent (-u) * (upperUnipotent v * (lowerUnipotent (-u) * lowerUnipotent u) *
          upperUnipotent (-v)) * lowerUnipotent u := by simp only [Matrix.mul_assoc]
      _ = 1 := by simp [lowerUnipotent_mul, upperUnipotent_mul]

theorem whitehead_val (u : Matrix n m R) (v : Matrix m n R) :
    (whitehead u v).val =
      fromBlocks (1 - v * u) (-v) (u + u * (1 - v * u)) (1 - u * v) := by
  change lowerUnipotent u * upperUnipotent (-v) * lowerUnipotent u = _
  simp only [lowerUnipotent, upperUnipotent, fromBlocks_multiply]
  congr 1
  · simp [sub_eq_add_neg]
  · simp
  · simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.mul_neg,
      Matrix.mul_sub, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  · simp [sub_eq_add_neg, add_comm]

theorem whitehead_inv_val (u : Matrix n m R) (v : Matrix m n R) :
    (whitehead u v)⁻¹.val = (whitehead (-u) (-v)).val := by
  change lowerUnipotent (-u) * upperUnipotent v * lowerUnipotent (-u) =
    lowerUnipotent (-u) * upperUnipotent (- -v) * lowerUnipotent (-u)
  rw [neg_neg]

theorem whitehead_conj {p : Matrix m m R} {q : Matrix n n R} {u : Matrix n m R} {v : Matrix m n R}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hvu : v * u = p) (huv : u * v = q) :
    (whitehead u v).val * fromBlocks p 0 0 0 = fromBlocks 0 0 0 q * (whitehead u v).val := by
  have hqu : q * u = u * p := by rw [← hvu, ← huv, Matrix.mul_assoc]
  have hqup : q * (u * p) = u * p := by rw [← Matrix.mul_assoc, hqu, Matrix.mul_assoc, hp.eq]
  rw [whitehead_val, hvu, huv]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_assoc, hp.eq, hq.eq, hqu, hqup, sub_self]

/-- The homomorphism between groups of invertible matrices which applies a ring homomorphism to the
entries. -/
def mapUnit (f : R →+* S) : (Matrix m m R)ˣ →* (Matrix m m S)ˣ :=
  Units.map (f.mapMatrix : Matrix m m R →+* Matrix m m S)

theorem val_mapUnit (f : R →+* S) (g : (Matrix m m R)ˣ) : (mapUnit f g).val = g.val.map f := rfl

theorem mapUnit_whitehead (f : R →+* S) (u : Matrix n m R) (v : Matrix m n R) :
    mapUnit f (whitehead u v) = whitehead (u.map f) (v.map f) := by
  refine Units.ext ?_
  rw [val_mapUnit, whitehead_val, whitehead_val, fromBlocks_map]
  congr 1 <;> ext i j <;> simp [Matrix.mul_apply, Matrix.one_apply, apply_ite f]

end BanachK
