module

public import GlobalResolutions.CETensorPair
public import GlobalResolutions.CEConvention
public import GlobalResolutions.CEComponents

@[expose] public section

/-!
# Finite projective tensor data and normalized evaluations

A tensor in slot i has a factor from G i and a factor of degree i + 1
in the target. No uniform bound on the ranks or the slots is required.
The formula for a normalized symbol includes the sign of Section 2.
-/

open TensorProduct
open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A] [Algebra ℝ A]
    (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    {T : Type*} [Ring T] [Algebra ℝ T] {β : RingGrade T}
    (f : ScalarMap (RingGrade.base A) β) (hc : β.GradedComm)

/-- The tensor convention pairs unsigned duals by ordinary contraction. -/
abbrev Tensors :=
  let _ := f.algebra (RingGrade.base_zero A) hc
  ∀ i, G i ⊗[A] ↥(component f hc (degree i))

variable [∀ i, Module.Finite A (G i)] [∀ i, Module.Projective A (G i)]

def normalizedPair (i : ℕ) (M : Type*) [AddCommGroup M] [Module A M] :
    G i ⊗[A] M ≃ₗ[A] (duals A G i →ₗ[A] M) :=
  let e : duals A G i ≃ₗ[A] duals A G i :=
    LinearEquiv.ofInvolutive (xi i) (xi_involutive i)
  (tensorPair A (G i) M).trans (e.arrowCongr (LinearEquiv.refl A M))

omit [Algebra ℝ A] in
theorem normalizedPair_apply (i : ℕ) {M : Type*} [AddCommGroup M] [Module A M]
    (t : G i ⊗[A] M) (l : duals A G i) :
    normalizedPair G i M t l = tensorPair A (G i) M t (xi i l) := rfl

def tensorValues : Tensors G f hc ≃ Values (duals A G) f := by
  let _ := f.algebra (RingGrade.base_zero A) hc
  exact (Equiv.piCongrRight fun i => (normalizedPair G i
    (component f hc (degree i))).toEquiv).trans (componentEquiv f hc (duals A G)).symm

theorem tensorValues_apply (t : Tensors G f hc) (i) (l : duals A G i) :
    let _ := f.algebra (RingGrade.base_zero A) hc
    (tensorValues G f hc t).value i l =
      (tensorPair A (G i) (component f hc (degree i)) (t i) (xi i l)).val := rfl

end GlobalResolutions.Kernel.CE
