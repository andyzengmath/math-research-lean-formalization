module

public import GlobalResolutions.SmoothPoint
public import GlobalResolutions.CEGlobal
public import GlobalResolutions.CEComponents

@[expose] public section

/-!
# Directional values of scalar components in parameter charts

The homogeneous component carries the action of smooth base functions
through the pullback along the given family.
-/

open Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M] {J : ModelWithCorners ℝ D K}
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {p : ℕ} {σ : M → ↥(ordered p) → N}
    (h : ChartJoint J I σ)

abbrev globalPart (k : ℕ) :=
  let _ := (globalFunctions h).algebra (RingGrade.base_zero _) (ManifoldScalar.gradedComm J M p)
  ↥(component (globalFunctions h) (ManifoldScalar.gradedComm J M p) (k : ℤ))

def globalRead (k : ℕ) (x : M) (t : ordered p) :
    globalPart h k →+ (Times p [⋀^Fin k]→L[ℝ] ℝ) :=
  let _ := (globalFunctions h).algebra (RingGrade.base_zero _) (ManifoldScalar.gradedComm J M p)
  (ManifoldScalar.alternating J x k t).toAddMonoidHom.comp
    (component (globalFunctions h) (ManifoldScalar.gradedComm J M p) (k : ℤ)).subtype.toAddMonoidHom

theorem globalRead_apply (k : ℕ) (x : M) (t : ordered p)
    (m : globalPart h k) (v : Fin k → Times p) :
    globalRead h k x t m v = ManifoldScalar.value J x k t v m.val := rfl

theorem globalRead_smul (k : ℕ) (x : M) (t : ordered p) (a : C^∞⟮I, N; ℝ⟯)
    (m : globalPart h k) (v : Fin k → Times p) :
    globalRead h k x t (a • m) v = fiberPoint I (σ x t) a * globalRead h k x t m v := by
  have ha : (globalFunctions h).hom a ∈ ManifoldScalar.part J M p 0 :=
    ManifoldScalar.function_mem (h.function a)
  change ManifoldScalar.value J x k t v ((globalFunctions h).hom a * m.val) =
    a (σ x t) * ManifoldScalar.value J x k t v m.val
  rw [ManifoldScalar.value_mul ha, point_globalFunctions]

theorem globalRead_ext (k : ℕ) (m n : globalPart h k)
    (he : ∀ x t v, globalRead h k x t m v = globalRead h k x t n v) : m = n :=
  Subtype.ext (ManifoldScalar.ext_value (k := k) m.property n.property he)

theorem globalRead_iff (k : ℕ) (b : M → ↥(ordered p) → (Fin k → Times p) → ℝ) :
    (∃ m, ∀ x t v, globalRead h k x t m v = b x t v) ↔
      ∃ F : M → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] ℝ,
        ChartJoint J 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] ℝ) F ∧ ∀ x t v, F x t v = b x t v := by
  rw [← ManifoldScalar.exists_value_iff J b]
  constructor
  · rintro ⟨m, he⟩
    exact ⟨m.val, m.property, he⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨⟨a, ha⟩, he⟩

end GlobalResolutions.Kernel.CE
