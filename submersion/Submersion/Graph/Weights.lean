module

public import Submersion.Graph.Charts
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A linear extension off the closed graph

Use one smooth partition for every input function. Its pointwise
support is finite. Only chart sections valid at the current point
participate in the weighted sum.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Graph

open scoped Manifold

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : E → F}

def graph (p : E → F) : Set (F × E) := {z | p z.2 = z.1}

abbrev Weights (p : E → F) := SmoothPartitionOfUnity E 𝓘(ℝ, F × E) (F × E) (graph p)

variable (hp : Manifold.IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)

def cover (x : E) := region (hp.isSubmersionAt x)

theorem weights [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    ∃ ρ : Weights p, ρ.IsSubordinate (cover hp) := by
  have closed : IsClosed (graph p) :=
    isClosed_eq (hp.contMDiff.continuous.comp continuous_snd) continuous_fst
  apply SmoothPartitionOfUnity.exists_isSubordinate _ closed _ (fun _ ↦ isOpen_interior)
  intro z hz
  apply mem_iUnion.mpr
  exact ⟨z.2, by
    have e : (p z.2,z.2) = z := Prod.ext hz rfl
    exact e ▸ mem_region (hp.isSubmersionAt z.2)⟩

variable {hp} {ρ : Weights p} (h : ρ.IsSubordinate (cover hp))

theorem active {z : F × E} {i : E} (hi : i ∈ ρ.finsupport z)
    (h : ρ.IsSubordinate (cover hp)) : z ∈ region (hp.isSubmersionAt i) :=
  h i (subset_tsupport (ρ i) ((ρ.mem_finsupport z).mp hi))

def blend (hp : Manifold.IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p) (ρ : Weights p)
    (b : Smooth E) (z : F × E) : ℝ :=
  ∑ i ∈ ρ.finsupport z, ρ i z • b.val (lift (hp.isSubmersionAt i) z)

include h

theorem smooth_blend (b : Smooth E) : ContDiff ℝ ∞ (blend hp ρ b) := by
  let g (i : E) (z : F × E) := b.val (lift (hp.isSubmersionAt i) z)
  have eq : blend hp ρ b = fun z ↦ ∑ᶠ i, ρ i z • g i z :=
    funext fun z ↦ ρ.sum_finsupport_smul_eq_finsum z g
  rw [eq]
  apply contDiff_iff_contDiffAt.mpr
  intro z
  apply ρ.contDiffAt_finsum
  intro i hi
  exact (show ContDiff ℝ ∞ b.val from b.2).contDiffAt.comp z
    (smooth_lift (hp.isSubmersionAt i) (h i hi))

theorem blend_graph (b : Smooth E) (x : E) : blend hp ρ b (p x,x) = b.val x := by
  calc
    _ = ∑ i ∈ ρ.finsupport (p x,x), ρ i (p x,x) • b.val x := by
      refine Finset.sum_congr rfl (fun i hi ↦ ?_)
      rw [lift_graph _ (active hi h)]
    _ = b.val x := by rw [← Finset.sum_smul, ρ.sum_finsupport _ (show (p x,x) ∈ graph p from rfl),
      one_smul]

theorem blend_smul (a : Smooth F) (b : Smooth E) (z : F × E) :
    blend hp ρ (pull p hp.contMDiff.contDiff a * b) z = a.val z.1 * blend hp ρ b z := by
  rw [blend, blend, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  let v := lift (hp.isSubmersionAt i) z
  change ρ i z * (a.val (p v) * b.val v) = a.val z.1 * (ρ i z * b.val v)
  rw [show p v = z.1 from over_point _ (active hi h), mul_left_comm]

end Submersion.Graph
