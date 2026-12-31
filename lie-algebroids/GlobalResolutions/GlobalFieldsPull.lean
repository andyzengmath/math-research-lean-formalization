module

public import GlobalResolutions.GlobalFields
public import GlobalResolutions.GlobalFiberPull
public import GlobalResolutions.FiberPullSmooth
public import GlobalResolutions.CETensorChange

@[expose] public section

/-!
# Substitution on positive fields in parameter charts

The pullback of the fields on each tuple of directions realizes
postcomposition on the entire split CE algebra.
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
    (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
    (b : GlobalFields J I σ G)

def globalFieldsPullback {q : ℕ} (τ : SimplexMap p q) :
    GlobalFields J I (fun x (s : ordered q) => σ x ⟨τ.map s, τ.mapsTo_ordered s.property⟩) G :=
  fun i => ⟨FiberForm.pull id
    (fun s : ordered q => (⟨τ.map s, τ.mapsTo_ordered s.property⟩ : ordered p))
    τ.linear.toLinearMap (b i).val, (b i).property.simplex τ⟩

variable {Y L R : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace L] [TopologicalSpace R] [ChartedSpace L R]
    {J' : ModelWithCorners ℝ Y L} {g : R → M} (hg : ManifoldParameter J' J g)

def globalFieldsChange : GlobalFields J' I (σ ∘ g) G :=
  fun i => ⟨FiberForm.pull g id LinearMap.id
    (b i).val, (b i).property.change hg⟩

variable [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]

theorem globalFieldsEquiv_pullback {q : ℕ} (τ : SimplexMap p q) :
    changeTensor G (ManifoldScalar.pullback τ J M) (globalFunctions_pullback h τ)
        (ManifoldScalar.gradedComm J M p) (ManifoldScalar.gradedComm J M q)
        ((globalFieldsEquiv h G).symm b) =
      (globalFieldsEquiv (h.simplex τ) G).symm (globalFieldsPullback G b τ) := by
  funext i
  exact (globalFormEquiv_symm_pullback_iff h (i + 1) τ (b i)
    (globalFieldsPullback G b τ i)).mpr rfl

theorem globalFormMap_pullback {q : ℕ} (τ : SimplexMap p q) :
    globalFormMap (h.simplex τ) G (globalFieldsPullback G b τ) =
      (ManifoldScalar.pullback τ J M).comp (globalFormMap h G b) := by
  rw [globalFormMap, ← globalFieldsEquiv_pullback, tensorMap_change]
  rfl

theorem globalFieldsEquiv_change :
    changeTensor G (ManifoldScalar.change hg p) (globalFunctions_change h hg)
        (ManifoldScalar.gradedComm J M p) (ManifoldScalar.gradedComm J' R p)
        ((globalFieldsEquiv h G).symm b) =
      (globalFieldsEquiv (h.change hg) G).symm (globalFieldsChange G b hg) := by
  funext i
  exact (globalFormEquiv_symm_change_iff h (i + 1) hg (b i)
    (globalFieldsChange G b hg i)).mpr rfl

theorem globalFormMap_change :
    globalFormMap (h.change hg) G (globalFieldsChange G b hg) =
      (ManifoldScalar.change hg p).comp (globalFormMap h G b) := by
  rw [globalFormMap, ← globalFieldsEquiv_change, tensorMap_change]
  rfl

end GlobalResolutions.Kernel.CE
