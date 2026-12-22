module

public import Submersion.Graph.Retraction
public import Submersion.Compression.Comparison

-- The proof of projection_submersion unfolds the global submersion predicate.
import all Mathlib.Geometry.Manifold.Submersion

/-!
# Flatness of Euclidean submersions from one fiber coordinate

Transfer a fixed-width frame through the graph section. In the
converse direction take a projection after a linear identification
of the coordinate space of dimension m+1 with the product.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Graph

open Module Compression
open scoped Manifold

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem projection_submersion (e : E ≃L[ℝ] (F × ℝ)) :
    Manifold.IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun x ↦ (e x).1) := by
  refine ⟨ℝ, inferInstance, inferInstance, ?_⟩
  intro x
  apply Manifold.IsSubmersionAtOfComplement.mk_of_charts e
    (chartAt E x) (chartAt F (e x).1) (mem_chart_source E x) (mem_chart_source F _)
    (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas _)
  · exact fun _ _ ↦ mem_univ _
  · exact fun _ _ ↦ rfl

theorem projection_flat (e : E ≃L[ℝ] (F × ℝ))
    (h : (scalar (projection_submersion e)).Flat) : (projection F ℝ).Flat := by
  by_contra bad
  obtain ⟨q,obs⟩ := (not_flat_iff _).mp bad
  refine Obstruction.not_flat (q := q) ?_ h
  apply obs.retract (RingHom.id _) (pull e e.contDiff)
    (RingHom.id _) (pull e.symm e.symm.contDiff)
  · exact fun _ ↦ rfl
  · intro a
    apply Subtype.ext
    funext z
    change a.val (e (e.symm z)).1 = a.val z.1
    rw [e.apply_symm_apply]
  · exact fun _ ↦ rfl
  exact fun b ↦ Subtype.ext (funext fun z ↦ congrArg b.val (e.apply_symm_apply z))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {p : E → F}

theorem submersion_width (hp : Manifold.IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (h : (projection F ℝ).Flat) {q : ℕ} (a : Fin q → Smooth F) (b : Fin q → Smooth E)
    (rel : ∑ i, scalar hp (a i) * b i = 0) :
    Through (scalar hp) a b (Interval.width q) :=
  (graph_retract hp).width ((global_germ F).2.2 h q E) a b rel

theorem of_line (hp : Manifold.IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (h : (projection F ℝ).Flat) : (scalar hp).Flat :=
  (flat_iff_factors _).mpr fun a b rel ↦ ⟨_, submersion_width hp h a b rel⟩

/-- The one-fiber reduction for each target dimension, including dimension zero. -/
theorem one_fiber (m : ℕ) :
    (projection (Coord m) ℝ).Flat ↔
      ∀ n : ℕ, m ≤ n → ∀ (p : Coord n → Coord m)
        (hp : Manifold.IsSubmersion 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord m) ∞ p), (scalar hp).Flat := by
  refine ⟨fun h _ _ _ hp ↦ of_line hp h, ?_⟩
  intro h
  let e : Coord (m+1) ≃L[ℝ] (Coord m × ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod, Coord])
  exact projection_flat e (h (m+1) (Nat.le_succ m) _ (projection_submersion e))

end Submersion.Graph
