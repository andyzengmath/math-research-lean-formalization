module

public import GlobalResolutions.SmoothFormCoordinates
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Smoothness tested on fixed directions

A scalar alternating form on simplex directions is determined by its
values on tuples of distinct coordinate vectors. A fixed continuous
linear map recovers it from this finite array in every degree.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {p k : ℕ}

/-- Expand the algebraic alternating map as a finite sum of coordinate monomials. -/
private theorem continuous_alternating (f : Times p [⋀^Fin k]→ₗ[ℝ] ℝ) : Continuous f := by
  let e := Pi.basisFun ℝ (Fin p)
  have expand (v : Fin k → Times p) :
      f v = ∑ a : Fin k → Fin p, (∏ i, v i (a i)) • f (fun i => e (a i)) := by
    have hv : (fun i => ∑ j, v i j • e j) = v := by
      funext i
      simpa only [e, Pi.basisFun_repr] using (Pi.basisFun ℝ (Fin p)).sum_repr (v i)
    have h := f.toMultilinearMap.map_sum (α := fun _ => Fin p) (fun i j => v i j • e j)
    rw [hv] at h
    refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
    exact f.toMultilinearMap.map_smul_univ (fun i => v i (a i)) (fun i => e (a i))
  rw [funext expand]
  refine continuous_finsetSum _ fun a _ => Continuous.fun_smul ?_ continuous_const
  exact continuous_finsetProd _ fun i _ => (continuous_apply (a i)).comp (continuous_apply i)

private def basisTuple (a : Fin k ↪ Fin p) : Fin k → Times p :=
  fun i => Pi.basisFun ℝ (Fin p) (a i)

private theorem recover_alternating (p k : ℕ) :
    ∃ L : ((Fin k ↪ Fin p) → ℝ) →L[ℝ] (Times p [⋀^Fin k]→L[ℝ] ℝ),
      ∀ (f : Times p [⋀^Fin k]→ₗ[ℝ] ℝ) v, L (fun a => f (basisTuple a)) v = f v := by
  let e : (Times p [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] (Fin k ↪ Fin p) → ℝ :=
    LinearMap.pi fun a => (ContinuousAlternatingMap.apply ℝ (Times p) ℝ (basisTuple a)).toLinearMap
  have hinj : Function.Injective e := by
    intro f g h
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply (Pi.basisFun ℝ (Fin p)).ext_alternating
    intro a ha
    exact congrFun h ⟨a, ha⟩
  obtain ⟨L, hL⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨L.toContinuousLinearMap, fun f v => ?_⟩
  let F : Times p [⋀^Fin k]→L[ℝ] ℝ := { f with cont := continuous_alternating f }
  exact DFunLike.congr_fun (LinearMap.congr_fun hL F) v

theorem joint_alternating_iff_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (f : P → ↥(ordered p) → Times p [⋀^Fin k]→ₗ[ℝ] ℝ) :
    (∃ F : P → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] ℝ,
      Joint 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] ℝ) F ∧ ∀ x t v, F x t v = f x t v) ↔
      ∀ v, Joint 𝓘(ℝ, ℝ) (fun x t => f x t v) := by
  constructor
  · rintro ⟨F, hF, he⟩ v
    have hv : (fun x t => f x t v) = (fun x t => F x t v) :=
      funext fun x => funext fun t => (he x t v).symm
    rw [hv]
    exact hF.comp (ContinuousAlternatingMap.apply ℝ (Times p) ℝ v).contDiff.contMDiff
  · intro h
    obtain ⟨L, hL⟩ := recover_alternating p k
    let a : P → ↥(ordered p) → (Fin k ↪ Fin p) → ℝ := fun x t i => f x t (basisTuple i)
    have ha := (joint_pi_iff a).mpr (fun i => h (basisTuple i))
    exact ⟨_, ha.comp L.contDiff.contMDiff, fun x t v => hL (f x t) v⟩

theorem chartJoint_alternating_iff_apply {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M] (J : ModelWithCorners ℝ D K)
    (f : M → ↥(ordered p) → Times p [⋀^Fin k]→ₗ[ℝ] ℝ) :
    (∃ F : M → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] ℝ,
      ChartJoint J 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] ℝ) F ∧ ∀ x t v, F x t v = f x t v) ↔
      ∀ v, ChartJoint J 𝓘(ℝ, ℝ) (fun x t => f x t v) := by
  constructor
  · rintro ⟨F, hF, he⟩ v
    have hv : (fun x t => f x t v) = (fun x t => F x t v) :=
      funext fun x => funext fun t => (he x t v).symm
    rw [hv]
    exact hF.comp (ContinuousAlternatingMap.apply ℝ (Times p) ℝ v).contDiff.contMDiff
  · intro h
    obtain ⟨L, hL⟩ := recover_alternating p k
    let a : M → ↥(ordered p) → (Fin k ↪ Fin p) → ℝ := fun x t i => f x t (basisTuple i)
    have ha := (chartJoint_pi_iff J a).mpr (fun i => h (basisTuple i))
    exact ⟨_, ha.comp L.contDiff.contMDiff, fun x t v => hL (f x t) v⟩

end GlobalResolutions.Kernel.Bar.MCFunctions
