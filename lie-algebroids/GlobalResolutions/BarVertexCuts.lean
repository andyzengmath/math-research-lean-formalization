module

public import GlobalResolutions.BarCutGroup
public import GlobalResolutions.BarVertex

@[expose] public section

/-!
# The cut identity on vertices

Each factor of a nonzero cut is the value of a single zero-form.
The two factors can contain at most two morphisms in all. The order
of the matrix factors and the cut signs agree with the binary input
operation in each surviving arity.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {k : ℕ}
    (m : Fin k → ℤ) (f : Input k → Forms E A 0) (x : E)

private theorem allCuts_at_zero : allCuts m f x = cuts 0 0 m f x := by
  rw [allCuts, Fin.sum_univ_one]
  rfl

private theorem pull_at_zero (e : Face 0 0) (g : Forms E A 0) :
    e.pull g 0 (x, 0) ![] = g 0 (x, 0) ![] := by
  rw [e.pull_zero, Subsingleton.elim (e.map 0) 0]

private theorem cut_zero_of_higher (a : Fin (k + 1)) (h : 2 ≤ k - a.val ∨ 2 ≤ a.val) :
    (-1 : ℝ) ^ cutSign m a 0 0 •
      (series (frontDegrees m a) (cutFront 0 0 f a) x *
        series (backDegrees m a) (cutBack 0 0 f a) x) = 0 := by
  rcases h with h | h
  · rw [series_vertex_higher _ _ _ h, zero_mul, smul_zero]
  · rw [series_vertex_higher _ _ _ h, mul_zero, smul_zero]

theorem allCuts_vertex_object (m : Fin 0 → ℤ) (f : Input 0 → Forms E A 0) (x : E) :
    allCuts m f x = -(f (.inl 0) 0 (x, 0) ![] * f (.inl 0) 0 (x, 0) ![]) := by
  rw [allCuts_at_zero, cuts, Fin.sum_univ_one]
  have h : cutSign m 0 0 0 = 1 := by simp [cutSign, bare, outputDegree]
  rw [h, zpow_one, neg_smul, one_smul]
  erw [series_vertex_object]
  simp only [cutFront, pull_at_zero]
  rfl

theorem allCuts_vertex_unary (m : Fin 1 → ℤ) (f : Input 1 → Forms E A 0) (x : E) :
    allCuts m f x =
      -(f (.inl 1) 0 (x, 0) ![] * f (.inr 0) 0 (x, 0) ![]) +
        (-1 : ℝ) ^ m 0 • (f (.inr 0) 0 (x, 0) ![] * f (.inl 0) 0 (x, 0) ![]) := by
  rw [allCuts_at_zero, cuts, Fin.sum_univ_two]
  have h₀ : cutSign m 0 0 0 = m 0 := by simp [cutSign, bare, outputDegree, frontDegrees]
  have h₁ : cutSign m 1 0 0 = 1 := by simp [cutSign, bare, outputDegree, frontDegrees]
  rw [h₀, h₁, zpow_one, neg_smul, one_smul, add_comm]
  erw [series_vertex_object, series_vertex_unary, series_vertex_object]
  simp only [cutFront, cutBack, pull_at_zero]
  rfl

theorem allCuts_vertex_binary (m : Fin 2 → ℤ) (f : Input 2 → Forms E A 0) (x : E) :
    allCuts m f x = -(f (.inr 1) 0 (x, 0) ![] * f (.inr 0) 0 (x, 0) ![]) := by
  rw [allCuts_at_zero, cuts, Fintype.sum_eq_single 1]
  · have h : Odd (cutSign m 1 0 0) := by
      refine ⟨m 1 - 1, ?_⟩
      simp [cutSign, bare, outputDegree, frontDegrees, Fin.sum_univ_two]
      omega
    rw [h.neg_one_zpow, neg_smul, one_smul]
    erw [series_vertex_unary, series_vertex_unary]
    simp only [cutFront, cutBack, pull_at_zero]
    rfl
  · intro a ha
    apply cut_zero_of_higher
    have h : a.val ≠ 1 := fun h => ha (Fin.ext h)
    omega

theorem allCuts_vertex_higher (hk : 2 < k) : allCuts m f x = 0 := by
  rw [allCuts_at_zero, cuts]
  exact Finset.sum_eq_zero fun a _ => cut_zero_of_higher m f x a (by omega)

/-- At a vertex the signed cut products equal the signed merger sum
for every arity and every choice of total degrees. -/
theorem allCuts_vertex_eq_binary_total :
    allCuts m f x = Operation.binary.total m f x := by
  rcases k with _ | _ | _ | k
  · rw [allCuts_vertex_object, Operation.binary_total_vertex_object]
  · rw [allCuts_vertex_unary, Operation.binary_total_vertex_unary]
  · rw [allCuts_vertex_binary, Operation.binary_total_vertex_binary]
  · rw [allCuts_vertex_higher m f x (by omega),
      Operation.binary_total_vertex_higher m f x (by omega)]

end GlobalResolutions.Kernel.Bar
