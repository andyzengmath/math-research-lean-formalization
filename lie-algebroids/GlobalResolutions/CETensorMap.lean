module

public import GlobalResolutions.CETensorValues

@[expose] public section

/-!
# The tensor description of maps with a fixed coefficient homomorphism
-/

open TensorProduct
open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A] [Algebra ℝ A]
    (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    {T : Type*} [Ring T] [Algebra ℝ T] {β : RingGrade T}
    (f : ScalarMap (RingGrade.base A) β) (hc : β.GradedComm)

variable [∀ i, Module.Finite A (G i)] [∀ i, Module.Projective A (G i)]

def tensorMap (t : Tensors G f hc) : ScalarMap (grading A (duals A G)) β :=
  (tensorValues G f hc t).extend hc

theorem tensorMap_coeff (t : Tensors G f hc) (a : A) :
    (tensorMap G f hc t).hom (algebraMap A (Split A (duals A G)) a) = f.hom a :=
  (tensorValues G f hc t).extend_coeff hc a

theorem tensorMap_symbol (t : Tensors G f hc) (i) (l : duals A G i) :
    let _ := f.algebra (RingGrade.base_zero A) hc
    (tensorMap G f hc t).hom (symbol A (duals A G) i l) =
      (tensorPair A (G i) (component f hc (degree i)) (t i) (xi i l)).val :=
  (tensorValues G f hc t).extend_symbol hc i l

theorem tensorMap_unsigned (t : Tensors G f hc) (i) (l : duals A G i) :
    let _ := f.algebra (RingGrade.base_zero A) hc
    (tensorMap G f hc t).hom (unsigned A G i l) =
      (tensorPair A (G i) (component f hc (degree i)) (t i) l).val := by
  let _ := f.algebra (RingGrade.base_zero A) hc
  rw [unsigned, LinearMap.comp_apply, tensorMap_symbol, xi_involutive]

theorem tensorMap_tmul (t : Tensors G f hc) (i) (l : duals A G i) (x : G i) :
    let _ := f.algebra (RingGrade.base_zero A) hc
    ∀ ω : component f hc (degree i), t i = x ⊗ₜ[A] ω →
      (tensorMap G f hc t).hom (symbol A (duals A G) i l) =
        f.hom (normSign i • l x) * ω.val := by
  intro alg ω h
  rw [tensorMap_symbol, h, tensorPair_tmul, component_smul, xi_apply]

theorem tensorMap_injective : Function.Injective (tensorMap G f hc) := by
  intro t u h
  apply (tensorValues G f hc).injective
  have hv := data_ext (tensorValues G f hc t) (tensorValues G f hc u) rfl (fun i x => by
    rw [← Values.extend_symbol _ hc, ← Values.extend_symbol (tensorValues G f hc u) hc]
    exact congrArg (fun F => F.hom (symbol A (duals A G) i x)) h)
  exact eq_of_heq (Sigma.mk.inj hv).2

theorem unique_tensor (F : ScalarMap (grading A (duals A G)) β)
    (hf : F.comp (inclusion A (duals A G)) = f) :
    ∃! t, tensorMap G f hc t = F := by
  subst f
  obtain ⟨t, ht⟩ := (tensorValues G _ hc).surjective (restrict F)
  have h : tensorMap G _ hc t = F := by
    exact (congrArg (fun v => v.extend hc) ht).trans (extend_restrict F hc)
  exact ⟨t, h, fun _ hu => tensorMap_injective G _ hc (hu.trans h.symm)⟩

end GlobalResolutions.Kernel.CE
