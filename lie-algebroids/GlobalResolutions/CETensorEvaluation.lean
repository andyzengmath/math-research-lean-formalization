module

public import GlobalResolutions.CEGradedDual
public import GlobalResolutions.CETensorMap

@[expose] public section

/-!
# Evaluation on the restricted dual by the existing CE tensor map
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

open TensorProduct
open GlobalResolutions.Kernel.Balanced

variable {A : Type*} [CommRing A] [Algebra ℝ A]
    (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ i, Module.Finite A (G i)] [∀ i, Module.Projective A (G i)]
    {T : Type*} [Ring T] [Algebra ℝ T] {β : RingGrade T}
    (f : ScalarMap (RingGrade.base A) β) (hc : β.GradedComm) (t : Tensors G f hc)

/-- Evaluate the finite convolution algebra with the coefficient action given by f. -/
def tensorEvaluation :
    letI := f.algebra (RingGrade.base_zero A) hc
    letI := convolutionRing A G
    letI := convolutionAlgebra A G
    finiteDual A G →ₐ[A] T := by
  letI := f.algebra (RingGrade.base_zero A) hc
  letI := convolutionRing A G
  letI := convolutionAlgebra A G
  let v := tensorValues G f hc t
  exact (lift A (duals A G) (v.linear hc) (v.signed hc)).comp
    (convolutionEquiv A G).symm.toAlgHom

theorem tensorEvaluation_apply (z : Split A (duals A G)) :
    tensorEvaluation G f hc t (convolutionEquiv A G z) = (tensorMap G f hc t).hom z := by
  let _ := f.algebra (RingGrade.base_zero A) hc
  let _ := convolutionRing A G
  let _ := convolutionAlgebra A G
  change (tensorMap G f hc t).hom
    ((convolutionEquiv A G).symm (convolutionEquiv A G z)) = _
  rw [AlgEquiv.symm_apply_apply]

theorem tensorEvaluation_weight {d : ℤ} {L : finiteDual A G} (h : InWeight A G d L) :
    tensorEvaluation G f hc t L ∈ β.grade.part d := by
  let _ := convolutionRing A G
  let _ := convolutionAlgebra A G
  obtain ⟨z, rfl⟩ := (convolutionEquiv A G).surjective L
  rw [tensorEvaluation_apply]
  exact (tensorMap G f hc t).preserves ((convolutionEquiv_weight A G).mp h)

/-- A pure input tensor evaluates a normalized symbol with its pairing value. -/
theorem tensorEvaluation_tmul (i) (l : duals A G i) (x : G i) :
    let _ := f.algebra (RingGrade.base_zero A) hc
    ∀ ω : component f hc (degree i), t i = x ⊗ₜ[A] ω →
      let L := convolutionEquiv A G (symbol A (duals A G) i l)
      tensorEvaluation G f hc t L = f.hom (L.val (symbol A G i x)) * ω.val := by
  intro alg ω h
  dsimp only
  rw [tensorEvaluation_apply, convolutionEquiv_apply, pairing_symbol]
  exact tensorMap_tmul G f hc t i l x ω h

end GlobalResolutions.Kernel.CE
