module

public import GlobalResolutions.CEUniversalGraded

@[expose] public section

/-!
# Evaluation into a homogeneous piece

The coefficient homomorphism gives every homogeneous part of the target
an A-module structure. Encoding evaluations as linear maps into these
parts makes the tensor description independent of an ambient choice
of scalars.
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A] [Algebra ℝ A]
variable {T : Type*} [Ring T] [Algebra ℝ T] {β : RingGrade T}

variable (f : ScalarMap (RingGrade.base A) β) (hc : β.GradedComm)

def component (d : ℤ) :
    let _ := f.algebra (RingGrade.base_zero A) hc
    Submodule A T := by
  let _ := f.algebra (RingGrade.base_zero A) hc
  refine ⟨(β.grade.part d).toAddSubmonoid, ?_⟩
  intro a x hx
  change f.hom a * x ∈ β.grade.part d
  have h := β.mul_mem (f.preserves (RingGrade.base_zero A a))
    (show x ∈ β.grade.part d from hx)
  rw [zero_add] at h
  exact h

def componentEquiv (E : ℕ → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)] :
    let _ := f.algebra (RingGrade.base_zero A) hc
    Values E f ≃ (∀ i, E i →ₗ[A] component f hc (degree i)) := by
  let _ := f.algebra (RingGrade.base_zero A) hc
  refine ⟨fun v i => (v.linear hc i).codRestrict (component f hc (degree i)) (v.degree_mem i),
    fun w => ?_, ?_, ?_⟩
  · refine ⟨fun i => ((component f hc (degree i)).subtype.comp (w i)).toAddMonoidHom,
      ?_, fun i x => (w i x).property⟩
    intro i a x
    exact map_smul ((component f hc (degree i)).subtype.comp (w i)) a x
  · intro v
    rfl
  · intro w
    funext i
    exact LinearMap.ext fun x => rfl

theorem component_smul (d : ℤ) (a : A) :
    let _ := f.algebra (RingGrade.base_zero A) hc
    ∀ x : component f hc d, (a • x).val = f.hom a * x.val :=
  fun _ => rfl

theorem componentEquiv_apply (E : ℕ → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]
    (v : Values E f) (i) (x : E i) :
    let _ := f.algebra (RingGrade.base_zero A) hc
    (componentEquiv f hc E v i x).val = v.value i x := rfl

end GlobalResolutions.Kernel.CE
