module

public import Submersion.Graph.Weights
public import Submersion.Graph.Summand

/-!
# The smooth-function module of a submersion as a direct summand

Restriction is ordinary evaluation at (p x,x). The extension
is linear over the target smooth-function ring, with its two
actions given by projection and by the original submersion.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Graph

open scoped Manifold

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : E → F}
  (hp : Manifold.IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)

abbrev scalar := pull p hp.contMDiff.contDiff

def restrict :
    letI := (scalar hp).toAlgebra
    letI := (projection F E).toAlgebra
    Smooth (F × E) →ₗ[Smooth F] Smooth E := by
  letI := (scalar hp).toAlgebra
  letI := (projection F E).toAlgebra
  exact
    { toFun := pull (fun x ↦ (p x,x)) (hp.contMDiff.contDiff.prodMk contDiff_id)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

variable {hp} {ρ : Weights p} (h : ρ.IsSubordinate (cover hp))

def extend :
    letI := (scalar hp).toAlgebra
    letI := (projection F E).toAlgebra
    Smooth E →ₗ[Smooth F] Smooth (F × E) := by
  letI := (scalar hp).toAlgebra
  letI := (projection F E).toAlgebra
  refine
    { toFun := fun b ↦ ⟨blend hp ρ b, smooth_blend h b⟩
      map_add' := ?_
      map_smul' := ?_ }
  · intro b c
    apply Subtype.ext
    funext z
    change blend hp ρ (b+c) z = blend hp ρ b z + blend hp ρ c z
    have val (x) : (b+c).val x = b.val x + c.val x := rfl
    simp only [blend, val, smul_add, Finset.sum_add_distrib]
  · intro a b
    exact Subtype.ext (funext (blend_smul h a b))

include h in
theorem restrict_extend :
    letI := (scalar hp).toAlgebra
    letI := (projection F E).toAlgebra
    (restrict hp).comp (extend h) = LinearMap.id := by
  let _ := (scalar hp).toAlgebra
  let _ := (projection F E).toAlgebra
  exact LinearMap.ext fun b ↦ Subtype.ext (funext (blend_graph h b))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The graph retraction proposition, including submersions with discrete fibers. -/
theorem graph_retract (hp : Manifold.IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p) :
    Summand (scalar hp) (projection F E) := by
  obtain ⟨ρ,h⟩ := weights hp
  exact ⟨extend h, restrict hp, restrict_extend h⟩

end Submersion.Graph
