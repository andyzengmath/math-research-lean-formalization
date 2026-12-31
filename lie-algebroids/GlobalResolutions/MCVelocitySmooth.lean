module

public import GlobalResolutions.MCJointOne
public import GlobalResolutions.MCGlobalCovectors
public import GlobalResolutions.MCTangentEvaluation

@[expose] public section

/-!
# Joint smoothness of the relative velocity

For each fixed simplex direction, apply the tangent map of a local extension
to the constant product vector field with zero parameter component.
The chain rule at fixed parameter identifies this smooth lift with the
velocity within the closed simplex.
-/

open Bundle Set
open scoped ContDiff Manifold Topology

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} [IsManifold I 1 N] {p : ℕ}

/-- The derivative in the simplex variables is a jointly smooth tangent-valued one-form. -/
theorem Joint.smooth_velocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {σ : P → ↥(ordered p) → N} (hσ : Joint I σ) :
    JointOne (A := TangentSpace I) I F σ (fun x t => (velocity I (σ x) t).toLinearMap) := by
  intro v x t
  obtain ⟨W, g, ho, hm, hg, he⟩ := hσ x t
  let V : E × Times p → TangentBundle 𝓘(ℝ, E × Times p) (E × Times p) :=
    fun z => ⟨z, ((0 : E), v)⟩
  have hV : ContMDiff 𝓘(ℝ, E × Times p) 𝓘(ℝ, E × Times p).tangent ∞ V :=
    (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := E × Times p)
      (V := fun _ => ((0 : E), v))).mpr contDiff_const
  refine ⟨W, tangentMap 𝓘(ℝ, E × Times p) I g ∘ V, ho, hm, ?_, ?_⟩
  · intro z hz
    have h := (hg.contMDiffAt (ho.mem_nhds hz)).contMDiffAt_tangentMap
      (X := V z) (m := ∞) (by simp)
    exact (h.comp z (hV z)).contMDiffWithinAt
  · intro y s hs
    let i : Times p → E × Times p := fun u => (y.val, u)
    have hi := hasFDerivAt_prodMk_right (𝕜 := ℝ) y.val s.val
    have hw : i ⁻¹' W ∈ 𝓝 s.val :=
      hi.continuousAt.preimage_mem_nhds (ho.mem_nhds hs)
    have hg' : MDifferentiableAt 𝓘(ℝ, E × Times p) I g (i s.val) :=
      (hg.contMDiffAt (ho.mem_nhds hs)).mdifferentiableAt (by simp)
    have hc := hg'.hasMFDerivAt.comp s.val hi.hasMFDerivAt
    have hv := velocity_eq_mfderiv (γ := σ y) (t := s) (g := g ∘ i) hw
      (fun u hu => (he y u hu).symm) hc.mdifferentiableAt v
    rw [hc.mfderiv] at hv
    exact TotalSpace.ext (he y s hs) (heq_of_eq hv)

/-- The same chart neighborhoods work for the velocity at every fixed direction. -/
theorem ChartJoint.smooth_velocity {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    {J : ModelWithCorners ℝ D K} {σ : M → ↥(ordered p) → N} (hσ : ChartJoint J I σ) :
    ChartJointOne (A := TangentSpace I) J I F σ
      (fun x t => (velocity I (σ x) t).toLinearMap) := by
  intro v x
  obtain ⟨V, ho, hx, hs⟩ := hσ x
  exact ⟨V, ho, hx, hs.smooth_velocity v⟩

end GlobalResolutions.Kernel.Bar.MCFunctions
