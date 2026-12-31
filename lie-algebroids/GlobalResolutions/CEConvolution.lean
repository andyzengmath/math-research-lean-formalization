module

public import GlobalResolutions.CEPerfectPairing
public import GlobalResolutions.CEPairingUnshuffle
public import Mathlib.Algebra.Algebra.Equiv

@[expose] public section

/-!
# Convolution on the finite dual

Transport multiplication and the unit through the weightwise perfect
pairing. The finite dual retains its submodule addition and scalar action.
Evaluation on words determines the resulting product uniquely.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] [Algebra ℝ A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ i, Module.Finite A (G i)] [∀ i, Module.Projective A (G i)]

/-- Bilinear multiplication of finite functionals in the coordinates of the pairing. -/
def convolutionMul : finiteDual A G →ₗ[A] finiteDual A G →ₗ[A] finiteDual A G :=
  let e := normalizedDual A G
  ((LinearMap.mul A (Split A (duals A G))).compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂
    e.toLinearMap

/-- Ring structure for the normalized pairing, with the additive group of the submodule. -/
abbrev convolutionRing : Ring (finiteDual A G) := by
  let e := normalizedDual A G
  let m := convolutionMul A G
  have hm (L K : finiteDual A G) : m L K = e (e.symm L * e.symm K) := rfl
  exact
    { (inferInstance : AddCommGroup (finiteDual A G)) with
      one := e 1
      mul := fun L K => m L K
      mul_assoc := fun L K M => by
        change m (m L K) M = m L (m K M)
        simp only [hm, e.symm_apply_apply, mul_assoc]
      one_mul := fun L => by
        change m (e 1) L = L
        rw [hm, e.symm_apply_apply, one_mul, e.apply_symm_apply]
      mul_one := fun L => by
        change m L (e 1) = L
        rw [hm, e.symm_apply_apply, mul_one, e.apply_symm_apply]
      zero_mul := m.map_zero₂
      mul_zero := fun L => map_zero (m L)
      left_distrib := fun L => map_add (m L)
      right_distrib := m.map_add₂ }

/-- The scalar action is the existing action on the dual submodule. -/
abbrev convolutionAlgebra :
    letI := convolutionRing A G
    Algebra A (finiteDual A G) := by
  letI := convolutionRing A G
  let m := convolutionMul A G
  exact Algebra.ofModule m.map_smul₂ (fun a L K => map_smul (m L) a K)

/-- The pairing as an isomorphism of algebras. -/
def convolutionEquiv :
    letI := convolutionRing A G
    letI := convolutionAlgebra A G
    Split A (duals A G) ≃ₐ[A] finiteDual A G := by
  letI := convolutionRing A G
  letI := convolutionAlgebra A G
  let e := normalizedDual A G
  refine AlgEquiv.ofLinearEquiv e ?_
  intro f g
  change e (f * g) = e (e.symm (e f) * e.symm (e g))
  rw [e.symm_apply_apply, e.symm_apply_apply]

theorem convolutionEquiv_toLinearEquiv :
    letI := convolutionRing A G
    letI := convolutionAlgebra A G
    (convolutionEquiv A G).toLinearEquiv = normalizedDual A G := rfl

theorem convolutionEquiv_apply (f : Split A (duals A G)) (c : Split A G) :
    (convolutionEquiv A G f).val c = pairing A G f c := rfl

theorem convolution_one_apply (c : Split A G) :
    letI := convolutionRing A G
    (1 : finiteDual A G).val c = constantTerm A G c :=
  pairing_unit A G c

theorem convolution_mul_word (L K : finiteDual A G) {n : ℕ} (w : Fin n → Σ i, G i) :
    letI := convolutionRing A G
    (L * K).val (word A w) = shuffleValue L.val K.val w := by
  let e := normalizedDual A G
  change pairing A G (e.symm L * e.symm K) (word A w) = _
  rw [pairing_mul]
  change shuffleValue (e (e.symm L)).val (e (e.symm K)).val w = _
  rw [e.apply_symm_apply, e.apply_symm_apply]

/-- Among all linear functionals the word formula singles out the finite product. -/
theorem existsUnique_convolution (L K : finiteDual A G) :
    ∃! M : Split A G →ₗ[A] A, ∀ {n : ℕ} (w : Fin n → Σ i, G i),
      M (word A w) = shuffleValue L.val K.val w := by
  let _ := convolutionRing A G
  have h {n : ℕ} (w : Fin n → Σ i, G i) := convolution_mul_word A G L K w
  exact ⟨(L * K).val, h, fun M hM => indexed_word_ext fun w => (hM w).trans (h w).symm⟩

end GlobalResolutions.Kernel.CE
