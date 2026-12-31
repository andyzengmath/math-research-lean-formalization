module

public import GlobalResolutions.CEAnchorCriterion
public import GlobalResolutions.CERealPairing

@[expose] public section

/-!
# The function test on the normalized split algebra
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

variable {G} in
theorem CochainDegree.eq_function {f : Split ℝ G →ₗ[ℝ] V} (hf : CochainDegree G 0 f) :
    f = functionCochain G (f 1) := by
  apply LinearMap.ext
  intro z
  induction z using (grading ℝ G).grade.induction with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | hom d x hx =>
    have h := (mem_grading ℝ G).mp hx
    by_cases hd : 0 = d
    · rw [functionCochain_apply, ← map_smul, Algebra.smul_def, mul_one, h.constant hd.symm]
    · rw [hf h hd, functionCochain_degree G _ h hd]

variable (A : Type*) [CommRing A] [Algebra ℝ A]
    [∀ i, Module A (G i)] [∀ i, IsScalarTower ℝ A (G i)]

/-- In degree zero the normalized pairing is the counit multiplied by
the given function, with no finiteness condition on the slots. -/
theorem realPairing_coeff (a : A) :
    realPairing A G (algebraMap A (Split A (duals A G)) a) = functionCochain G a := by
  have hf : CochainDegree G 0 (realPairing A G (algebraMap A (Split A (duals A G)) a)) := by
    intro d z hz hd
    exact pairing_orthogonal A G (.coeff a) (inputMap_homogeneous A G hz) hd
  rw [hf.eq_function, realPairing_one, AlgHom.commutes]
  rfl

variable {G A} {l : List (⨁ i, G i) → ⨁ i, G i}

/-- Test the square on the images of the actual coefficients in the split algebra. -/
theorem BracketLaw.anchor_coeff_iff (h : BracketLaw G l)
    (ρ : G 0 →ₗ[ℝ] Derivation ℝ A A)
    (d : Module.End ℝ (⨁ i, G i)) (hu : ∀ x, l [x] = -d x) :
    let Q := ceOperator G h.coderivation (anchorCochain G ρ)
    (∀ a : A, Q (Q (realPairing A G (algebraMap A (Split A (duals A G)) a))) = 0) ↔
      AnchorIdentities G ρ d l := by
  dsimp only
  simp only [realPairing_coeff]
  exact h.anchor_functions_iff ρ d hu

end GlobalResolutions.Kernel.CE
