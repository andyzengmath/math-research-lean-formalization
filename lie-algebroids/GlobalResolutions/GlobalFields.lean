module

public import GlobalResolutions.GlobalFiber
public import GlobalResolutions.FiberNormalization
public import GlobalResolutions.CETensorMap

@[expose] public section

/-!
# Positive generator data in parameter charts

The degreewise equivalence identifies all smooth positive fields with
the split CE maps over a fixed base pullback.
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

abbrev GlobalFields (J : ModelWithCorners ℝ D K) (I : ModelWithCorners ℝ F H)
    (σ : M → ↥(ordered p) → N)
    (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)] :=
  ∀ i, { b : Along I σ (G i) (i + 1) // FiberForm.SmoothIn J b }

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]

def globalFieldsEquiv :
    Tensors G (globalFunctions h) (ManifoldScalar.gradedComm J M p) ≃ GlobalFields J I σ G :=
  Equiv.piCongrRight fun i => globalFormEquiv h (G i) (i + 1)

theorem globalFieldsEquiv_apply
    (s : Tensors G (globalFunctions h) (ManifoldScalar.gradedComm J M p)) (i : ℕ) :
    (globalFieldsEquiv h G s i).val = globalForm h (i + 1) (s i) := rfl

variable (b : GlobalFields J I σ G)

theorem globalFieldsEquiv_symm (i : ℕ) :
    globalForm h (i + 1) ((globalFieldsEquiv h G).symm b i) = (b i).val :=
  globalFormEquiv_symm h (i + 1) (b i).val (b i).property

def globalFormMap :
    ScalarMap (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)) (ManifoldScalar.ringGrade J M p) :=
  tensorMap G (globalFunctions h) (ManifoldScalar.gradedComm J M p) ((globalFieldsEquiv h G).symm b)

theorem globalFormMap_coeff (a : C^∞⟮I, N; ℝ⟯) :
    (globalFormMap h G b).hom
      (algebraMap C^∞⟮I, N; ℝ⟯ (Split C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)) a) =
        (globalFunctions h).hom a :=
  tensorMap_coeff _ _ _ _ _

theorem globalFormMap_unsigned (i : ℕ) (l : duals C^∞⟮I, N; ℝ⟯ G i)
    (x : M) (t : ordered p) (v : Fin (i + 1) → Times p) :
    ManifoldScalar.value J x (i + 1) t v
        ((globalFormMap h G b).hom (unsigned C^∞⟮I, N; ℝ⟯ G i l)) =
      FiberForm.contract (b i).val l x t v := by
  rw [globalFormMap, tensorMap_unsigned, ← globalFieldsEquiv_symm h G b i]
  exact (globalForm_contract h (i + 1) _ l x t v).symm

theorem globalFormMap_symbol (i : ℕ) (l : duals C^∞⟮I, N; ℝ⟯ G i)
    (x : M) (t : ordered p) (v : Fin (i + 1) → Times p) :
    ManifoldScalar.value J x (i + 1) t v
        ((globalFormMap h G b).hom (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) =
      normSign i • FiberForm.contract (b i).val l x t v := by
  rw [← unsigned_xi, globalFormMap_unsigned, FiberForm.contract_xi]

theorem unique_globalFormMap
    (Φ : ScalarMap (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)) (ManifoldScalar.ringGrade J M p))
    (hf : Φ.comp (inclusion C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)) = globalFunctions h) :
    ∃! b, globalFormMap h G b = Φ := by
  obtain ⟨s, hs, hu⟩ := unique_tensor G _ (ManifoldScalar.gradedComm J M p) Φ hf
  refine ⟨globalFieldsEquiv h G s, ?_, fun c hc => ?_⟩
  · change globalFormMap h G _ = Φ
    rw [globalFormMap, Equiv.symm_apply_apply]
    exact hs
  · exact (globalFieldsEquiv h G).symm_apply_eq.mp (hu _ hc)

end GlobalResolutions.Kernel.CE
