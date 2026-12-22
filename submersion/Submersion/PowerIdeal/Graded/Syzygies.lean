module

public import Submersion.PowerIdeal.Graded.Homogeneous
public import Submersion.PowerIdeal.Graded.Lefschetz

/-!
# Lifting kernel vectors to homogeneous polynomial syzygies

Every surviving term outside the truncated cube contains one of the
three pure powers. Removing that power leaves a homogeneous coefficient
of the same degree as the original kernel vector.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.PowerIdeal.Graded

variable {N d : ℕ} {p : Space} {t : Exponent} {r : ℝ}

private theorem assign (i : Fin 3) (s : Exponent) (degree : s.degree = d)
    (eq : monomial p t r = displacement p i ^ N * monomial p s r) :
    ∃ u : Fin 3 → Ring, (∀ j, Homogeneous p d (u j)) ∧
      monomial p t r = ∑ j, displacement p j ^ N * u j := by
  refine ⟨fun j ↦ if j = i then monomial p s r else 0, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · simpa [h] using homogeneous_monomial p s degree r
    · simpa [h] using homogeneous_zero p d
  · simpa using eq

theorem divide_monomial (p : Space) (t : Exponent) (degree : t.degree = d+N) (r : ℝ)
    (kill : Inside N t → r = 0) :
    ∃ u : Fin 3 → Ring, (∀ j, Homogeneous p d (u j)) ∧
      monomial p t r = ∑ j, displacement p j ^ N * u j := by
  obtain ⟨a,b,c⟩ := t
  change a+b+c = d+N at degree
  by_cases x : N ≤ a
  · apply assign 0 ⟨a-N,b,c⟩ (by change a-N+b+c = d; omega)
    simp only [monomial]
    rw [← mul_assoc (displacement p 0 ^ N), ← pow_add, Nat.add_sub_of_le x]
  by_cases y : N ≤ b
  · apply assign 1 ⟨a,b-N,c⟩ (by change a+(b-N)+c = d; omega)
    simp only [monomial]
    rw [mul_left_comm (displacement p 1 ^ N), ← mul_assoc (displacement p 1 ^ N),
      ← pow_add, Nat.add_sub_of_le y]
  by_cases z : N ≤ c
  · apply assign 2 ⟨a,b,c-N⟩ (by change a+b+(c-N) = d; omega)
    simp only [monomial]
    rw [mul_left_comm (displacement p 2 ^ N), mul_left_comm (displacement p 2 ^ N),
      ← mul_assoc (displacement p 2 ^ N), ← pow_add, Nat.add_sub_of_le z]
  have zero := kill ⟨lt_of_not_ge x, lt_of_not_ge y, lt_of_not_ge z⟩
  exact ⟨fun _ ↦ 0, fun _ ↦ homogeneous_zero p d, by simp [zero, monomial_zero]⟩

theorem homogeneous_division {f : Ring} (h : Homogeneous p (d+N) f)
    (kill : Zero N (d+N) (taylor p f)) :
    ∃ u : Fin 3 → Ring, (∀ j, Homogeneous p d (u j)) ∧
      f = ∑ j, displacement p j ^ N * u j := by
  choose q b eq using fun m : Mono (d+N+1) (d+N) ↦
    divide_monomial p m.t m.deg (taylor p f m.t) (fun hm ↦ kill _ hm m.deg)
  refine ⟨fun j ↦ ∑ m, q m j, fun j ↦ homogeneous_sum _ _ (fun m ↦ b m j), ?_⟩
  have e : f = polynomial p (readPiece (d+N+1) (d+N) (taylor p f)) := Eq.symm h
  rw [e, polynomial]
  simp_rw [readPiece, eq, Finset.mul_sum]
  exact Finset.sum_comm

theorem kernel_lift (p : Space) (v : Piece N d) (h : lefschetz N d N v = 0) :
    ∃ u : Fin 3 → Ring, (∀ j, Homogeneous p d (u j)) ∧
      total p ^ N * polynomial p v = ∑ j, displacement p j ^ N * u j := by
  apply homogeneous_division ((homogeneous_polynomial p v).power_mul N)
  rw [total_times, polynomial_coeff]
  exact fun t ht e ↦ congrFun h ⟨t,ht,e⟩

theorem model_coord (n : ℕ) (i : Fin 3) :
    model n i.castSucc = displacement (center n) i ^ order n := by
  apply Subtype.ext
  funext x
  change form n x i.castSucc ^ order n = coord (center n) i x ^ order n
  rw [form_coord]

theorem model_last (n : ℕ) :
    model n (Fin.last 3) = total (center n) ^ order n := by
  apply Subtype.ext
  funext x
  change form n x 3 ^ order n = _
  rw [form_last, Fin.sum_univ_three]
  rfl

theorem syzygy (n : ℕ) (v : Piece (order n) d) (h : lefschetz (order n) d (order n) v = 0) :
    ∃ b : Fin 4 → Ring, (∑ i, model n i * b i = 0) ∧
      b (Fin.last 3) = polynomial (center n) v := by
  obtain ⟨u, _, eq⟩ := kernel_lift (center n) v h
  refine ⟨Fin.snoc (fun i ↦ -u i) (polynomial (center n) v), ?_, Fin.snoc_last ..⟩
  rw [Fin.sum_univ_castSucc]
  simp only [model_last, model_coord, Fin.snoc_last, Fin.snoc_castSucc, mul_neg,
    Finset.sum_neg_distrib, eq, neg_add_cancel]

end Submersion.PowerIdeal.Graded
