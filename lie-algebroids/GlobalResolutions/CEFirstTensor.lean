module

public import GlobalResolutions.CESample
public import GlobalResolutions.CETensorMap

@[expose] public section

/-!
# The first tensor determines a fiber-valued one-form at each point

Use evaluation of sections and evaluation of scalar one-forms at the
same point. Their compatibility on the coefficient ring gives an
intrinsic value on a balanced tensor.
-/

open TensorProduct
open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A] [Algebra ℝ A]
    (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    {T : Type*} [Ring T] [Algebra ℝ T] {β : RingGrade T}
    (f : ScalarMap (RingGrade.base A) β) (hc : β.GradedComm)
    {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (φ : A → ℝ) (e : G 0 →+ V) (w : T →+ (U →ₗ[ℝ] ℝ))
    (he : ∀ (a : A) x, e (a • x) = φ a • e x)
    (hw : ∀ (a : A) y u, w (f.hom a * y) u = φ a * w y u)

def firstTensor (t : Tensors G f hc) : U →ₗ[ℝ] V := by
  let _ := f.algebra (RingGrade.base_zero A) hc
  let w' := w.comp (component f hc (degree 0)).subtype.toAddMonoidHom
  exact sample φ e w' he (fun a y u => hw a y.val u) (t 0)

variable [∀ i, Module.Finite A (G i)] [∀ i, Module.Projective A (G i)]

theorem firstTensor_pair (t : Tensors G f hc) (l : duals A G 0) (L : V →ₗ[ℝ] ℝ)
    (hl : ∀ x, φ (l x) = L (e x)) (u : U) :
    w ((tensorValues G f hc t).value 0 l) u = L (firstTensor G f hc φ e w he hw t u) := by
  let _ := f.algebra (RingGrade.base_zero A) hc
  let w' := w.comp (component f hc (degree 0)).subtype.toAddMonoidHom
  rw [tensorValues_apply, xi_zero]
  exact sample_pair φ e w' he (fun a y v => hw a y.val v) (t 0) l L hl u

end GlobalResolutions.Kernel.CE
