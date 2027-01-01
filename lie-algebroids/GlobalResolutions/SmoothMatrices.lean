module

public import GlobalResolutions.Plots
public import GlobalResolutions.MatrixCoeff
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# The test of smoothness in local frames

The regularity condition on each matrix entry is ordinary smoothness
on an open subset of a finite-dimensional real vector space. Only
the values on the chart belong to the data of a coefficient function.
-/

open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Raw

/-- An open subset `domain` of `ℝ^dim`. Such sets are the domains of the parameters of smooth
families. The dimension can be zero, and the set can be empty. -/
structure OpenChart where
  /-- The dimension of the space of parameters. -/
  dim : ℕ
  /-- The set of parameters. -/
  domain : Set (Fin dim → ℝ)
  /-- The set of parameters is open. -/
  isOpen : IsOpen domain

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An extension off the domain may take arbitrary values outside it. -/
def smoothMatrices (I : Type*) [Fintype I] [DecidableEq I] (U : OpenChart) :
    Subring (U.domain → Matrix I I ℝ) where
  carrier := {a | ∃ b : (Fin U.dim → ℝ) → Matrix I I ℝ,
    (∀ t : U.domain, b t = a t) ∧
    ∀ i j, ContDiffOn ℝ ∞ (fun t => b t i j) U.domain}
  zero_mem' := ⟨fun _ => 0, fun _ => rfl, fun _ _ => contDiffOn_const⟩
  one_mem' := ⟨fun _ => 1, fun _ => rfl, fun _ _ => contDiffOn_const⟩
  add_mem' := by
    rintro a b ⟨A, ha, hA⟩ ⟨B, hb, hB⟩
    refine ⟨A + B, fun t => ?_, fun i j => (hA i j).add (hB i j)⟩
    simp only [Pi.add_apply, ha, hb]
  neg_mem' := by
    rintro a ⟨A, ha, hA⟩
    refine ⟨-A, fun t => ?_, fun i j => (hA i j).neg⟩
    simp only [Pi.neg_apply, ha]
  mul_mem' := by
    rintro a b ⟨A, ha, hA⟩ ⟨B, hb, hB⟩
    refine ⟨A * B, fun t => ?_, fun i j => ?_⟩
    · simp only [Pi.mul_apply, ha, hb]
    · simp only [Pi.mul_apply, Matrix.mul_apply]
      exact ContDiffOn.sum fun k _ => (hA i k).mul (hB k j)

/-- Entrywise parity is multiplication by constant signs on the chart. -/
def matrixTests (weight : I → ℤ) :
    letI := matrixCoeff ℝ weight
    Tests (Matrix I I ℝ) :=
  letI := matrixCoeff ℝ weight
  { Index := OpenChart
    points := fun U => U.domain
    regular := smoothMatrices I
    parity := by
      rintro U a ⟨A, ha, hA⟩
      refine ⟨fun t => matrixSign ℝ weight (A t), fun t => ?_, fun i j => ?_⟩
      · exact congrArg (matrixSign ℝ weight) (ha t)
      · simp only [matrixSign_apply]
        unfold koszul
        split
        · simpa only [one_smul] using hA i j
        · simpa only [neg_smul, one_smul] using (hA i j).neg }

end GlobalResolutions.Raw
