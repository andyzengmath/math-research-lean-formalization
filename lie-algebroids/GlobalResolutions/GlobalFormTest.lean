module

public import GlobalResolutions.CEFormTest
public import GlobalResolutions.GlobalFieldsPull
public import GlobalResolutions.GlobalFormAnchor

@[expose] public section

/-!
# Differential compatibility of smooth fields in parameter charts

The relative differential acts slice by slice. The anchor and the
positive tests below the top degree detect compatibility, which
persists under simplex and parameter changes.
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
    [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]
    (b : GlobalFields J I σ G)
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)))

private theorem global_top (d : ℤ) (hd : (p : ℤ) < d) :
    ∀ z ∈ (ManifoldScalar.ringGrade J M p).grade.part d, z = 0 := by
  intro z hz
  apply ManifoldScalar.ext
  intro x
  have h := hz x
  rw [map_zero]
  rwa [ScalarSlice.part_outside _ p (Or.inr hd), Submodule.mem_bot] at h

theorem globalFormMap_commutes_below [FiniteDimensional ℝ F] [T2Space N] [IsManifold I ∞ N]
    (ρ : ∀ y, Fiber (fiberPoint I y) (G 0) →ₗ[ℝ] TangentSpace I y)
    (hQ : ∀ a g y, functionPart Q a g y =
      anchorFunction ρ a y (Fiber.sectionValue (fiberPoint I y) g)) :
    (globalFormMap h G b).Commutes Q (ManifoldScalar.dg J M p) ↔
      (∀ x t u, velocity I (σ x) t u = ρ (σ x t) ((b 0).val x t (fun _ => u))) ∧
      ∀ i, i + 1 < p → ∀ l, (globalFormMap h G b).hom
        (Q.toLinearMap (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) =
        ManifoldScalar.d J M p ((globalFormMap h G b).hom
          (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) :=
  (globalFormMap_commutes_iff h G b ρ Q hQ).trans
    (and_congr Iff.rfl (symbol_tests_iff_below _ Q (ManifoldScalar.dg J M p) global_top))

theorem globalFormMap_commutes_zero (hp : p = 0) :
    (globalFormMap h G b).Commutes Q (ManifoldScalar.dg J M p) := by
  rw [commutes_iff_below _ _ _ global_top]
  exact ⟨fun h => by omega, fun _ h => by omega⟩

theorem globalFormMap_commutes_iff_slice :
    (globalFormMap h G b).Commutes Q (ManifoldScalar.dg J M p) ↔
      ∀ x : M, ((ManifoldScalar.slice J x p).comp (globalFormMap h G b)).Commutes Q
        (ScalarSlice.dg x p) := by
  constructor
  · intro hc x z
    exact congrArg (ManifoldScalar.slice J x p).hom (hc z)
  · intro hc z
    exact ManifoldScalar.ext fun x => hc x z

variable {Q}

theorem globalFormMap_commutes_pullback {q : ℕ} (τ : SimplexMap p q)
    (hc : (globalFormMap h G b).Commutes Q (ManifoldScalar.dg J M p)) :
    (globalFormMap (h.simplex τ) G (globalFieldsPullback G b τ)).Commutes Q
      (ManifoldScalar.dg J M q) := by
  rw [globalFormMap_pullback]
  intro z
  exact (congrArg (ManifoldScalar.pullback τ J M).hom (hc z)).trans
    (ManifoldScalar.pullback_commutes τ J M _)

variable {Y L R : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace L] [TopologicalSpace R] [ChartedSpace L R]
    {J' : ModelWithCorners ℝ Y L} {g : R → M} (hg : ManifoldParameter J' J g)

theorem globalFormMap_commutes_change
    (hc : (globalFormMap h G b).Commutes Q (ManifoldScalar.dg J M p)) :
    (globalFormMap (h.change hg) G (globalFieldsChange G b hg)).Commutes Q
      (ManifoldScalar.dg J' R p) := by
  rw [globalFormMap_change]
  intro z
  exact (congrArg (ManifoldScalar.change hg p).hom (hc z)).trans
    (ManifoldScalar.change_commutes hg p _)

end GlobalResolutions.Kernel.CE
