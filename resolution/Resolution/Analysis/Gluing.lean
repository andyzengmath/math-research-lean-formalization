module

public import Resolution.Perfection.Basic
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing smooth solutions of linear systems

The smooth functions on an open set are the smooth functions on this set as a manifold, so there are
smooth partitions of unity on it. They show that a linear system whose coefficients are smooth
functions on an open set has a smooth solution on the whole set if it has smooth solutions near
every point.
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff Manifold Matrix

namespace Resolution

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Opens X}

/-- The smooth functions on an open set are the smooth functions on this set as a manifold. -/
theorem mem_smoothOn_iff_contMDiff {f : U → ℝ} :
    f ∈ smoothOn U ↔ ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, ℝ) ∞ f := by
  refine ⟨fun hf x ↦ ?_, fun hf ↦ ⟨extend f, fun x hx ↦ ?_, extend_coe f⟩⟩
  · rw [← funext (extend_coe f)]
    exact contMDiffAt_subtype_iff.mpr
      (contMDiffAt_iff_contDiffAt.mpr (smoothNear_extend ⟨f, hf⟩ x).contDiffAt)
  · have smooth := hf ⟨x, hx⟩
    rw [← funext (extend_coe f)] at smooth
    exact (contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp smooth)).contDiffWithinAt

/-- The values of a matrix of smooth functions applied to a vector of smooth functions. -/
theorem mulVec_val {ι κ : Type} [Fintype κ] (A : Matrix ι κ (smoothOn U)) (v : κ → smoothOn U)
    (i : ι) (x : U) : ((A *ᵥ v) i).1 x = ∑ k, (A i k).1 x * (v k).1 x :=
  RingHom.map_mulVec (evalAt x : smoothOn U →+* ℝ) A v i

/-- A linear system whose coefficients are smooth functions on an open set has a smooth solution on
this set if it has smooth solutions near every point. -/
theorem mem_range_of_local [FiniteDimensional ℝ X] {ι κ : Type} [Fintype κ]
    {A : Matrix ι κ (smoothOn U)} {u : ι → smoothOn U}
    (loc : ∀ x : U, ∃ w : X → κ → ℝ, SmoothNear w (x : X) ∧
      ∀ᶠ z : U in 𝓝 x, ∀ i, ∑ j, (A i j).1 z * w z j = (u i).1 z) :
    u ∈ LinearMap.range A.mulVecLin := by
  have : ProperSpace X := FiniteDimensional.proper_real X
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let S (x : U) : Set (κ → ℝ) := {v | ∀ i, ∑ j, (A i j).1 x * v j = (u i).1 x}
  have convex (x : U) : Convex ℝ (S x) := by
    intro v hv v' hv' α β _ _ sum i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      mul_left_comm _ α, mul_left_comm _ β, ← Finset.mul_sum]
    rw [hv i, hv' i, ← add_mul, sum, one_mul]
  -- a partition of unity on the manifold `U` glues the local solutions
  obtain ⟨w, hw⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) 𝓘(ℝ, X) convex
    fun x ↦ by
      obtain ⟨w, smooth, eq⟩ := loc x
      refine ⟨_, (continuous_subtypeVal.continuousAt.eventually smooth).and eq,
        fun z ↦ w z, fun z hz ↦ ?_, fun z hz ↦ hz.2⟩
      exact (contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr hz.1)).contMDiffWithinAt
  exact ⟨fun j ↦ ⟨fun x ↦ w x j, mem_smoothOn_iff_contMDiff.mpr fun x ↦
      contMDiffAt_pi_module_iff.mp (w.contMDiff x) j⟩,
    funext fun i ↦ Subtype.ext <| funext fun x ↦ (mulVec_val A _ i x).trans (hw x i)⟩

end Resolution
