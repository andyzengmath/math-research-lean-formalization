module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Hilbert–Schmidt operators in orthonormal coordinates

A Hilbert–Schmidt operator is specified by the square-summable family
of its columns in a Hilbert basis of the source. The index type can be
uncountable. Evaluation is bilinear and bounded with constant one.
-/

@[expose] public section

noncomputable section

namespace Submersion.Factorization.Positive

open scoped ENNReal

abbrev HS (ι H : Type) [NormedAddCommGroup H] := lp (fun _ : ι ↦ H) 2

namespace HS

variable {ι E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem holder (b : HilbertBasis ι ℝ E) (A : HS ι H) (x : E) :
    (Summable fun i ↦ ‖b.repr x i • A i‖) ∧
      ∑' i, ‖b.repr x i • A i‖ ≤ ‖A‖ * ‖x‖ := by
  have p : Real.HolderConjugate (2 : ℝ≥0∞).toReal (2 : ℝ≥0∞).toReal := by
    norm_num
    exact Real.HolderConjugate.two_two
  simpa only [norm_smul, b.repr.norm_map, mul_comm ‖x‖, lp.norm_toNorm,
    lp.coe_toNorm, norm_norm] using lp.tsum_mul_le_mul_norm p (b.repr x) A.toNorm

theorem converges (b : HilbertBasis ι ℝ E) (A : HS ι H) (x : E) :
    Summable fun i ↦ b.repr x i • A i := (holder b A x).1.of_norm

def evaluate (b : HilbertBasis ι ℝ E) (A : HS ι H) (x : E) :=
  ∑' i, b.repr x i • A i

omit [CompleteSpace H] in
theorem estimate (b : HilbertBasis ι ℝ E) (A : HS ι H) (x : E) :
    ‖evaluate b A x‖ ≤ ‖A‖ * ‖x‖ :=
  (norm_tsum_le_tsum_norm (holder b A x).1).trans (holder b A x).2

def action (b : HilbertBasis ι ℝ E) : HS ι H →ₗ[ℝ] E →ₗ[ℝ] H := by
  apply LinearMap.mk₂ ℝ (evaluate b)
  · intro A B x
    simp only [evaluate, FunLike.coe_add, Pi.add_apply, smul_add]
    exact (converges b A x).tsum_add (converges b B x)
  · intro r A x
    simp only [evaluate, FunLike.coe_smul, Pi.smul_apply, smul_comm _ r]
    exact (converges b A x).tsum_const_smul r
  · intro A x y
    simp only [evaluate, map_add, FunLike.coe_add, Pi.add_apply, add_smul]
    exact (converges b A x).tsum_add (converges b A y)
  · intro r A x
    simp only [evaluate, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_assoc]
    exact (converges b A x).tsum_const_smul r

/-- Inclusion into bounded operators. -/
def operator (b : HilbertBasis ι ℝ E) : HS ι H →L[ℝ] (E →L[ℝ] H) :=
  (action b).mkContinuous₂ 1 fun A x ↦ by rw [one_mul]; exact estimate b A x

theorem operator_basis (b : HilbertBasis ι ℝ E) (A : HS ι H) (i : ι) :
    operator b A (b i) = A i := by
  classical
  change ∑' j, b.repr (b i) j • A j = A i
  rw [b.repr_self, tsum_eq_single i, lp.single_apply_self, one_smul]
  intro j h
  simp only [lp.single_apply, Pi.single_eq_of_ne h, zero_smul]

theorem injective (b : HilbertBasis ι ℝ E) :
    Function.Injective (operator b : HS ι H →L[ℝ] (E →L[ℝ] H)) := by
  intro A B e
  apply lp.ext
  funext i
  exact (operator_basis b A i).symm.trans (by rw [e, operator_basis])

theorem norm_sq (b : HilbertBasis ι ℝ E) (A : HS ι H) :
    ‖A‖^2 = ∑' i, ‖operator b A (b i)‖^2 := by
  simp only [operator_basis]
  have eq := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) A
  norm_num at eq
  exact eq

end HS

end Submersion.Factorization.Positive
