module

public import GlobalResolutions.FamilyFiber
public import GlobalResolutions.FiberNormalization
public import GlobalResolutions.CETensorMap

@[expose] public section

/-!
# Positive generator data on parameter sets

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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {P : Set X} {p : ℕ} {σ : P → ↥(ordered p) → N}
    (h : Joint I σ)

abbrev FamilyFields (I : ModelWithCorners ℝ F H) (σ : P → ↥(ordered p) → N)
    (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)] :=
  ∀ i, { b : Along I σ (G i) (i + 1) // FiberForm.SmoothOn b }

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]

def familyFieldsEquiv :
    Tensors G (functions h) (ScalarFamily.gradedComm P p) ≃ FamilyFields I σ G :=
  Equiv.piCongrRight fun i => familyFormEquiv h (G i) (i + 1)

theorem familyFieldsEquiv_apply
    (s : Tensors G (functions h) (ScalarFamily.gradedComm P p)) (i : ℕ) :
    (familyFieldsEquiv h G s i).val = familyForm h (i + 1) (s i) := rfl

variable (b : FamilyFields I σ G)

theorem familyFieldsEquiv_symm (i : ℕ) :
    familyForm h (i + 1) ((familyFieldsEquiv h G).symm b i) = (b i).val :=
  familyFormEquiv_symm h (i + 1) (b i).val (b i).property

def familyFormMap :
    ScalarMap (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)) (ScalarFamily.ringGrade P p) :=
  tensorMap G (functions h) (ScalarFamily.gradedComm P p) ((familyFieldsEquiv h G).symm b)

theorem familyFormMap_coeff (a : C^∞⟮I, N; ℝ⟯) :
    (familyFormMap h G b).hom
      (algebraMap C^∞⟮I, N; ℝ⟯ (Split C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)) a) =
        (functions h).hom a :=
  tensorMap_coeff _ _ _ _ _

theorem familyFormMap_unsigned (i : ℕ) (l : duals C^∞⟮I, N; ℝ⟯ G i)
    (x : P) (t : ordered p) (v : Fin (i + 1) → Times p) :
    ScalarFamily.value x (i + 1) t v
        ((familyFormMap h G b).hom (unsigned C^∞⟮I, N; ℝ⟯ G i l)) =
      FiberForm.contract (b i).val l x t v := by
  rw [familyFormMap, tensorMap_unsigned, ← familyFieldsEquiv_symm h G b i]
  exact (familyForm_contract h (i + 1) _ l x t v).symm

theorem familyFormMap_symbol (i : ℕ) (l : duals C^∞⟮I, N; ℝ⟯ G i)
    (x : P) (t : ordered p) (v : Fin (i + 1) → Times p) :
    ScalarFamily.value x (i + 1) t v
        ((familyFormMap h G b).hom (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) =
      normSign i • FiberForm.contract (b i).val l x t v := by
  rw [← unsigned_xi, familyFormMap_unsigned, FiberForm.contract_xi]

theorem unique_familyFormMap
    (Φ : ScalarMap (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)) (ScalarFamily.ringGrade P p))
    (hf : Φ.comp (inclusion C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)) = functions h) :
    ∃! b, familyFormMap h G b = Φ := by
  obtain ⟨s, hs, hu⟩ := unique_tensor G _ (ScalarFamily.gradedComm P p) Φ hf
  refine ⟨familyFieldsEquiv h G s, ?_, fun c hc => ?_⟩
  · change familyFormMap h G _ = Φ
    rw [familyFormMap, Equiv.symm_apply_apply]
    exact hs
  · exact (familyFieldsEquiv h G).symm_apply_eq.mp (hu _ hc)

end GlobalResolutions.Kernel.CE
