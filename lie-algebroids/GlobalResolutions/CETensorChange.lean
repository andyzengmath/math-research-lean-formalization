module

public import GlobalResolutions.CETensorMap
public import GlobalResolutions.CEComponentMap

@[expose] public section

/-!
# Scalar change on tensor data

Pushing forward a tensor acts only on its form factor. Its evaluation
on normalized symbols is the pushforward of the original evaluation.
-/

open TensorProduct
open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A] [Algebra ℝ A]
    (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    {T : Type*} [Ring T] [Algebra ℝ T] {β : RingGrade T}
    {U : Type*} [Ring U] [Algebra ℝ U] {γ : RingGrade U}
    {f : ScalarMap (RingGrade.base A) β} {f' : ScalarMap (RingGrade.base A) γ}

variable (g : ScalarMap β γ) (hg : f' = g.comp f) (hb : β.GradedComm) (hc : γ.GradedComm)

def changeTensor (t : Tensors G f hb) : Tensors G f' hc :=
  let _ := f.algebra (RingGrade.base_zero A) hb
  let _ := f'.algebra (RingGrade.base_zero A) hc
  fun i => TensorProduct.map LinearMap.id (componentMap g hg hb hc (degree i)) (t i)

variable [∀ i, Module.Finite A (G i)] [∀ i, Module.Projective A (G i)]

theorem tensorMap_change (t : Tensors G f hb) :
    tensorMap G f' hc (changeTensor G g hg hb hc t) = g.comp (tensorMap G f hb t) := by
  let _ := f.algebra (RingGrade.base_zero A) hb
  let _ := f'.algebra (RingGrade.base_zero A) hc
  apply ext
  · intro a
    rw [tensorMap_coeff]
    have ha : f'.hom a = g.hom (f.hom a) := congrArg (fun u => u.hom a) hg
    exact ha.trans (congrArg g.hom (tensorMap_coeff G f hb t a)).symm
  · intro i l
    rw [tensorMap_symbol]
    refine Eq.trans ?_ (congrArg g.hom (tensorMap_symbol G f hb t i l)).symm
    exact congrArg Subtype.val
      (tensorPair_map (componentMap g hg hb hc (degree i)) (t i) (xi i l))

end GlobalResolutions.Kernel.CE
