module

public import GlobalResolutions.CEWeights
public import GlobalResolutions.CEHomogeneous

@[expose] public section

/-!
# Internal grading of the split CE algebra

Scaling a letter of degree d by 2^d respects the signed relations.
The resulting endomorphism separates the submodules of homogeneous
expressions, giving a genuine direct sum in every degree.
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] [Algebra ℝ A] (E : ℕ → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

def scaled (i : ℕ) : E i →ₗ[A] Split A E :=
  (2 : ℝ) ^ degree i • symbol A E i

theorem scaled_signed : Signed A E (scaled A E) := by
  intro i j x y
  simp only [scaled, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm]
  rw [symbol_mul, smul_comm (koszul _), smul_comm (koszul _),
    smul_comm ((2 : ℝ) ^ degree j)]

def dilation : Split A E →ₐ[ℝ] Split A E :=
  (lift A E (scaled A E) (scaled_signed A E)).restrictScalars ℝ

theorem dilation_apply {d : ℤ} {x : Split A E} (h : Homogeneous A E d x) :
    dilation A E x = (2 : ℝ) ^ d • x := by
  change lift A E (scaled A E) (scaled_signed A E) x = _
  induction h with
  | zero => rw [map_zero, smul_zero]
  | coeff a => rw [AlgHom.commutes, zpow_zero, one_smul]
  | gen i x =>
    rw [lift_symbol]
    rfl
  | add _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | mul _ _ hx hy =>
    rw [map_mul, hx, hy, smul_mul_assoc, mul_smul_comm, ← mul_smul,
      zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]

theorem internal : DirectSum.IsInternal (part A E) :=
  weights_internal (part A E) (dilation A E).toLinearMap
    (fun _ _ h => dilation_apply A E ((mem_part A E).mp h)) (cover A E)

def grading : RingGrade (Split A E) where
  grade := ⟨part A E, (internal A E).chooseDecomposition⟩
  one_mem := by
    have h := Homogeneous.coeff (E := E) (1 : A)
    rw [map_one] at h
    exact h
  mul_mem hx hy := Homogeneous.mul hx hy

theorem mem_grading {d : ℤ} {x : Split A E} :
    x ∈ (grading A E).grade.part d ↔ Homogeneous A E d x := Iff.rfl

theorem symbol_mem (i) (x : E i) :
    symbol A E i x ∈ (grading A E).grade.part (degree i) :=
  (mem_grading A E).mpr (.gen i x)

theorem coeff_mem (a : A) :
    algebraMap A (Split A E) a ∈ (grading A E).grade.part 0 :=
  (mem_grading A E).mpr (.coeff a)

end GlobalResolutions.Kernel.CE
