module

public import Submersion.PowerIdeal.Graded.Polynomial

/-!
# Exact homogeneous expansions and multiplication by the linear form

A homogeneous polynomial is represented as a smooth function equal to
the finite sum of its degree-d Taylor monomials. This records actual
polynomial identities before mapping to the ring of germs.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.PowerIdeal.Graded

variable {N d : ℕ} {p : Space} {f g : Ring}

/-- The box below d+1 contains every monomial of degree d. -/
def Homogeneous (p : Space) (d : ℕ) (f : Ring) : Prop :=
  polynomial p (readPiece (d+1) d (taylor p f)) = f

theorem monomial_zero (p : Space) (t : Exponent) : monomial p t 0 = 0 := by
  have z : scalar 0 = 0 := rfl
  simp [monomial, z]

theorem homogeneous_zero (p : Space) (d : ℕ) : Homogeneous p d 0 := by
  simp [Homogeneous, taylor_zero, polynomial, readPiece, monomial_zero]

theorem homogeneous_monomial (p : Space) (t : Exponent) (deg : t.degree = d) (r : ℝ) :
    Homogeneous p d (monomial p t r) := by
  have mem : Inside (d+1) t := by
    unfold Inside
    unfold Exponent.degree at deg
    omega
  let m : Mono (d+1) d := ⟨t,mem,deg⟩
  unfold Homogeneous polynomial
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
  · simp [readPiece, monomial_coeff, m]
  · intro l _ ne
    have diff : l.t ≠ t := fun e ↦ ne (mono_ext e)
    rw [readPiece, monomial_coeff, ite_eq_right diff, monomial_zero]

theorem Homogeneous.add (u : Homogeneous p d f) (v : Homogeneous p d g) :
    Homogeneous p d (f+g) := by
  have e (r s : ℝ) : scalar (r+s) = scalar r + scalar s := rfl
  unfold Homogeneous polynomial at *
  simp only [readPiece, taylor_add, Pi.add_apply, monomial, e, mul_add,
    Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) u v

theorem homogeneous_sum {ι : Type} (s : Finset ι) (v : ι → Ring)
    (h : ∀ i, Homogeneous p d (v i)) : Homogeneous p d (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using homogeneous_zero p d
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem homogeneous_polynomial (p : Space) (v : Piece N d) :
    Homogeneous p d (polynomial p v) :=
  homogeneous_sum Finset.univ _ fun m ↦ homogeneous_monomial p m.t m.deg (v m)

theorem next_monomial (p : Space) (t : Exponent) (deg : t.degree = d) (r : ℝ) :
    Homogeneous p (d+1) (total p * monomial p t r) := by
  obtain ⟨a,b,c⟩ := t
  change a+b+c = d at deg
  have eq : total p * monomial p ⟨a,b,c⟩ r =
      monomial p ⟨a+1,b,c⟩ r + monomial p ⟨a,b+1,c⟩ r +
        monomial p ⟨a,b,c+1⟩ r := by
    simp only [total, monomial, pow_succ]
    ring
  rw [eq]
  apply Homogeneous.add
  · apply Homogeneous.add <;> apply homogeneous_monomial <;> simp only [Exponent.degree] <;> omega
  · exact homogeneous_monomial _ _ (by simp only [Exponent.degree]; omega) _

theorem Homogeneous.total_mul (u : Homogeneous p d f) :
    Homogeneous p (d+1) (total p * f) := by
  have e : f = polynomial p (readPiece (d+1) d (taylor p f)) := Eq.symm u
  rw [e, polynomial, Finset.mul_sum]
  exact homogeneous_sum _ _ fun m ↦ next_monomial p m.t m.deg _

theorem Homogeneous.power_mul (u : Homogeneous p d f) (k : ℕ) :
    Homogeneous p (d+k) (total p ^ k * f) := by
  induction k with
  | zero => simpa using u
  | succ k ih => rw [pow_succ', mul_assoc]; exact ih.total_mul

end Submersion.PowerIdeal.Graded
