module

public import GlobalResolutions.CEComponents
public import GlobalResolutions.CEPostcomposition

@[expose] public section

/-!
# Maps on homogeneous pieces for a change of target
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A] [Algebra ℝ A] {E : ℕ → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]
variable {T : Type*} [Ring T] [Algebra ℝ T] {β : RingGrade T}
    {f : ScalarMap (RingGrade.base A) β}
    {U : Type*} [Ring U] [Algebra ℝ U] {γ : RingGrade U}
    {f' : ScalarMap (RingGrade.base A) γ}

variable (g : ScalarMap β γ) (hg : f' = g.comp f) (hb : β.GradedComm) (hc : γ.GradedComm)

def componentMap (d : ℤ) :
    let _ := f.algebra (RingGrade.base_zero A) hb
    let _ := f'.algebra (RingGrade.base_zero A) hc
    component f hb d →ₗ[A] component f' hc d := by
  let _ := f.algebra (RingGrade.base_zero A) hb
  let _ := f'.algebra (RingGrade.base_zero A) hc
  refine ⟨⟨fun x => ⟨g.hom x.val, g.preserves (show x.val ∈ β.grade.part d from x.property)⟩,
    fun x y => Subtype.ext (map_add g.hom x.val y.val)⟩, ?_⟩
  intro a x
  apply Subtype.ext
  change g.hom (f.hom a * x.val) = f'.hom a * g.hom x.val
  rw [map_mul, hg]
  rfl

theorem componentMap_apply (d : ℤ) :
    let _ := f.algebra (RingGrade.base_zero A) hb
    let _ := f'.algebra (RingGrade.base_zero A) hc
    ∀ x, (componentMap g hg hb hc d x).val = g.hom x.val :=
  fun _ => rfl

theorem componentEquiv_along (v : Values E f) (i : ℕ) :
    let _ := f.algebra (RingGrade.base_zero A) hb
    let _ := f'.algebra (RingGrade.base_zero A) hc
    componentEquiv f' hc E (v.along g hg) i =
      (componentMap g hg hb hc (degree i)).comp (componentEquiv f hb E v i) := by
  let _ := f.algebra (RingGrade.base_zero A) hb
  let _ := f'.algebra (RingGrade.base_zero A) hc
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact v.along_value g hg i x

end GlobalResolutions.Kernel.CE
