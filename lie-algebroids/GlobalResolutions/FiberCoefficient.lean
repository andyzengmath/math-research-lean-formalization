module

public import GlobalResolutions.FamilyFiber
public import GlobalResolutions.GlobalFiber

@[expose] public section

/-!
# Multiplication of relative fiber forms by functions

The central action of the base ring makes multiplication by a relative
function linear over that ring. At a parameter and a simplex point the
resulting tensor evaluates to the original form scaled by the function value.
-/

open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

section Components

variable {A T : Type*} [CommRing A] [Algebra ℝ A] [Ring T] [Algebra ℝ T]
    {β : RingGrade T} (f : ScalarMap (RingGrade.base A) β) (hc : β.GradedComm)
    (d : ℤ) {a : T} (ha : a ∈ β.grade.part 0)

/-- Left multiplication by a degree-zero element preserves each component. -/
def componentMul :
    let _ := f.algebra (RingGrade.base_zero A) hc
    component f hc d →ₗ[A] component f hc d := by
  let _ := f.algebra (RingGrade.base_zero A) hc
  refine (LinearMap.mulLeft A a).restrict ?_
  intro m hm
  have h := β.mul_mem ha (show m ∈ β.grade.part d from hm)
  rw [zero_add] at h
  exact h

theorem componentMul_apply :
    let _ := f.algebra (RingGrade.base_zero A) hc
    ∀ m : component f hc d, (componentMul f hc d ha m).val = a * m.val :=
  fun _ => rfl

end Components

section Evaluation

variable {A G M U : Type*} [CommRing A] [AddCommGroup G] [Module A G]
    [AddCommGroup M] [Module A M] [NormedAddCommGroup U] [NormedSpace ℝ U] {k : ℕ}

theorem Fiber.sample_smul (χ : A →+* ℝ) (w : M →+ (U [⋀^Fin k]→L[ℝ] ℝ))
    (hw : ∀ (a : A) m v, w (a • m) v = χ a * w m v) (a : A) (z : G ⊗[A] M) :
    Fiber.sample χ w hw (a • z) = χ a • Fiber.sample χ w hw z := by
  induction z using TensorProduct.inductionOn with
  | tmul g m =>
    rw [TensorProduct.smul_tmul']
    apply AlternatingMap.ext
    intro v
    change w m v • Fiber.sectionValue χ (a • g) = χ a • (w m v • Fiber.sectionValue χ g)
    rw [Fiber.sectionValue_smul, smul_comm]
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

theorem Fiber.sample_mul (χ : A →+* ℝ) (w : M →+ (U [⋀^Fin k]→L[ℝ] ℝ))
    (hw : ∀ (a : A) m v, w (a • m) v = χ a * w m v)
    (f : M →ₗ[A] M) (c : ℝ) (hf : ∀ m v, w (f m) v = c * w m v) (z : G ⊗[A] M) :
    Fiber.sample χ w hw (TensorProduct.map LinearMap.id f z) = c • Fiber.sample χ w hw z := by
  induction z using TensorProduct.inductionOn with
  | tmul g m =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    apply AlternatingMap.ext
    intro v
    change w (f m) v • Fiber.sectionValue χ g = c • (w m v • Fiber.sectionValue χ g)
    rw [hf, smul_smul]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

end Evaluation

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {p : ℕ}
    {G : Type*} [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G]

section Parameters

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Set X} {σ : P → ↥(ordered p) → N} (h : Joint I σ) (k : ℕ)
    {a : ScalarFamily.Space P p} (ha : a ∈ ScalarFamily.part P p 0)

def familyMul : familyPart h k →ₗ[C^∞⟮I, N; ℝ⟯] familyPart h k :=
  componentMul (functions h) (ScalarFamily.gradedComm P p) k ha

theorem familyMul_apply (m : familyPart h k) : (familyMul h k ha m).val = a * m.val :=
  componentMul_apply (functions h) (ScalarFamily.gradedComm P p) k ha m

theorem familyForm_mul (z : G ⊗[C^∞⟮I, N; ℝ⟯] familyPart h k) (x : P) (t : ordered p) :
    familyForm h k (TensorProduct.map LinearMap.id (familyMul h k ha) z) x t =
      (ScalarFamily.point x t).hom a • familyForm h k z x t :=
  Fiber.sample_mul _ _ (familyRead_smul h k x t) (familyMul h k ha) _
    (fun m v => ScalarFamily.value_mul ha m.val x k t v) z

end Parameters

variable {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    {J : ModelWithCorners ℝ D K} {σ : M → ↥(ordered p) → N} (h : ChartJoint J I σ) (k : ℕ)
    {a : ManifoldScalar.Space J M p} (ha : a ∈ ManifoldScalar.part J M p 0)

def globalMul : globalPart h k →ₗ[C^∞⟮I, N; ℝ⟯] globalPart h k :=
  componentMul (globalFunctions h) (ManifoldScalar.gradedComm J M p) k ha

theorem globalMul_apply (m : globalPart h k) : (globalMul h k ha m).val = a * m.val :=
  componentMul_apply (globalFunctions h) (ManifoldScalar.gradedComm J M p) k ha m

theorem globalForm_mul (z : G ⊗[C^∞⟮I, N; ℝ⟯] globalPart h k) (x : M) (t : ordered p) :
    globalForm h k (TensorProduct.map LinearMap.id (globalMul h k ha) z) x t =
      (ManifoldScalar.point J x t).hom a • globalForm h k z x t :=
  Fiber.sample_mul _ _ (globalRead_smul h k x t) (globalMul h k ha) _
    (fun m v => ManifoldScalar.value_mul ha m.val x k t v) z

end GlobalResolutions.Kernel.CE
