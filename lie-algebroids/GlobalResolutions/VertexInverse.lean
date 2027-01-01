module

public import GlobalResolutions.Normalized

@[expose] public section

/-!
# Inverses of total cochains of degree zero

Let `R` be a graded ring of coefficients whose degrees are bounded below. A total cochain of degree
zero on a simplicial set is invertible if its values at the vertices have inverses of internal
degree zero. After multiplication with these inverses it differs from the unit by a cochain of
positive simplicial degree. Such a cochain lowers the internal degree, hence it is nilpotent, and
the geometric series is finite.

* `Raw.vertexCochain` is the cochain with given values at the vertices.
* `Raw.vertexInverse` is the inverse given by the finite geometric series, and
  `Raw.vertexInverse_inverse` proves that it is a two-sided inverse of degree zero.
* `Raw.vertexInverse_normalized` says that the inverse of a normalized cochain is normalized.
-/

open CategoryTheory
open scoped Simplicial

universe u

noncomputable section

namespace GlobalResolutions.Raw

variable {S : SSet.{u}} {R : Type*} [Ring R]

/-- The cochain with the given values at the vertices, which is zero on all simplices of positive
dimension. -/
def vertexCochain (t : S _⦋0⦌ → R) : Cochain S R :=
  ⟨fun n => match n with
    | 0 => t
    | _ + 1 => 0⟩

@[simp] theorem vertexCochain_val_zero (t : S _⦋0⦌ → R) (a : S _⦋0⦌) :
    (vertexCochain t).val 0 a = t a := rfl

theorem vertexCochain_normalized (t : S _⦋0⦌ → R) : (vertexCochain t).Normalized :=
  fun _ _ _ => rfl

variable [Coeff R]

theorem vertexCochain_mem {t : S _⦋0⦌ → R} (ht : ∀ a, t a ∈ Coeff.grade 0) :
    vertexCochain t ∈ grade S R 0 := by
  intro p a
  cases p with
  | zero => simpa using ht a
  | succ p => exact (Coeff.grade _).zero_mem

/-- At a vertex the Alexander–Whitney product is the product of the values. -/
theorem mul_val_vertex (x y : Cochain S R) (a : S _⦋0⦌) :
    (x * y).val 0 a = x.val 0 a * y.val 0 a := by
  simp only [Cochain.mul_val, splits_zero_degree, twist_zero, slice_full]

/-- The inverse of a cochain `u` of total degree zero, where the function `t` gives the inverses of
the values of `u` at the vertices. The cochain `t * u` is the unit in simplicial degree zero, and
its inverse is a finite geometric series. -/
def vertexInverse (u : Cochain S R) (t : S _⦋0⦌ → R) : Cochain S R :=
  (filtration S R).geometricInverse (vertexCochain t * u) * vertexCochain t

private theorem sub_one_mem {u : Cochain S R} (hu : u ∈ grade S R 0) (h : ∀ a, u.val 0 a = 1) :
    u - 1 ∈ (filtration S R).level 1 := by
  refine ⟨(grade S R 0).sub_mem hu one_mem, fun n hn a => ?_⟩
  obtain rfl : n = 0 := by omega
  rw [Cochain.sub_val, h a, Cochain.one_val_zero, sub_self]

/-- A cochain of total degree zero whose values at the vertices are invertible in internal degree
zero has a two-sided inverse of degree zero. -/
theorem vertexInverse_inverse {u : Cochain S R} (hu : u ∈ grade S R 0) {t : S _⦋0⦌ → R}
    (ht : ∀ a, t a ∈ Coeff.grade 0) (left : ∀ a, t a * u.val 0 a = 1)
    (right : ∀ a, u.val 0 a * t a = 1) :
    TwistedPrism.Inverse (algebra S R) u (vertexInverse u t) := by
  have ht₀ := vertexCochain_mem ht
  have hl : vertexCochain t * u ∈ grade S R 0 := by simpa using mul_mem ht₀ hu
  have hr : u * vertexCochain t ∈ grade S R 0 := by simpa using mul_mem hu ht₀
  have il := (filtration S R).inverse (C := algebra S R) hl
    (sub_one_mem hl fun a => (mul_val_vertex _ _ a).trans (left a))
  have ir := (filtration S R).inverse (C := algebra S R) hr
    (sub_one_mem hr fun a => (mul_val_vertex _ _ a).trans (right a))
  have hv : vertexInverse u t * u = 1 := by rw [vertexInverse, mul_assoc, il.left]
  have e : vertexInverse u t =
      vertexCochain t * (filtration S R).geometricInverse (u * vertexCochain t) := by
    rw [← mul_one (vertexInverse u t), ← ir.right, mul_assoc u, ← mul_assoc _ u, hv, one_mul]
  refine ⟨?_, hv, by rw [e, ← mul_assoc, ir.right]⟩
  change _ * _ ∈ grade S R 0
  simpa using mul_mem il.degree ht₀

/-- The inverse of a normalized cochain is normalized. -/
theorem vertexInverse_normalized {u : Cochain S R} (hu : u ∈ normalized S R) (t : S _⦋0⦌ → R) :
    vertexInverse u t ∈ normalized S R := by
  have ht : vertexCochain t ∈ normalized S R := vertexCochain_normalized t
  refine (normalized S R).mul_mem ((normalized S R).sum_mem fun i _ => ?_) ht
  exact (normalized S R).pow_mem ((normalized S R).sub_mem (normalized S R).one_mem
    ((normalized S R).mul_mem ht hu)) i

end GlobalResolutions.Raw
