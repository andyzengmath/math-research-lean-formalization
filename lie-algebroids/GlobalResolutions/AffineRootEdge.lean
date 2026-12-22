module

public import GlobalResolutions.AffinePrimitive
public import GlobalResolutions.BarFaces

@[expose] public section

/-!
# Restricting the primitive to an incident face

A one-face of the ordered simplex is an affine segment. The chosen root
may be either the first or the last vertex of that face.
-/

open Set
open scoped ContDiff Manifold
open GlobalResolutions.Kernel GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Affine

variable {n : ℕ}

theorem edge_linear (e : Face n 1) (h : Times 1) :
    e.linear h = h 0 • (vertex (e.vertices 1) - vertex (e.vertices 0)) := by
  have d := e.map_eq_linear_add (vertex 1)
  rw [e.map_vertex] at d
  have h₁ : h 0 • vertex (1 : Fin 2) = h := by
    funext i
    fin_cases i
    simp [vertex]
  rw [show vertex (e.vertices 1) - vertex (e.vertices 0) = e.linear (vertex 1) from
    sub_eq_iff_eq_add.mpr d, ← map_smul, h₁]

theorem edge_affine (e : Face n 1) (t : Times 1) :
    e.map t = vertex (e.vertices 0) + t 0 • (vertex (e.vertices 1) - vertex (e.vertices 0)) := by
  rw [e.map_eq_linear_add, edge_linear, add_comm]

/-- Vanishing of the pulled-back one-form on the project's actual closed
one-face, including both orientations relative to the root. -/
theorem primitive_on_incident_face {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {β : Form M ℝ n 2} (hβ : SmoothFamily E (ordered n) β)
    (e : Face n 1) {o : Times n}
    (ho : o = vertex (e.vertices 0) ∨ o = vertex (e.vertices 1)) (r : M)
    {t : Times 1} (ht : t ∈ ordered 1) :
    let u := relativePrimitive o β
    e.pullForm (fun z => alternatingOne (u.curry z.1) z.2) (r, t) = 0 := by
  have hc : ContinuousOn (β.curry r) (ordered n) :=
    (extends_differentiable (hβ.slice r)).continuousOn
  have h₀ := vertex_mem_ordered (e.vertices 0)
  have h₁ := vertex_mem_ordered (e.vertices 1)
  have hs := ht.1 0 (mem_univ _)
  apply ContinuousAlternatingMap.ext
  intro v
  change radialTwo o (β.curry r) (e.map t) (e.linear (v 0)) = 0
  let x := vertex (e.vertices 0)
  let y := vertex (e.vertices 1)
  rw [edge_linear, map_smul, edge_affine]
  suffices radialTwo o (β.curry r) (x + t 0 • (y - x)) (y - x) = 0 by
    exact congrArg ((v 0) 0 • ·) this |>.trans (smul_zero _)
  rcases ho with h | h
  · rw [h]
    exact radialTwo_edge (convex_ordered n) h₀ hc h₁ hs
  · have hr : 1 - t 0 ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    have rev : x + t 0 • (y - x) = y + (1 - t 0) • (x - y) := by
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h, rev, ← neg_sub x y, map_neg]
    exact neg_eq_zero.mpr (radialTwo_edge (convex_ordered n) h₁ hc h₀ hr)

end GlobalResolutions.Affine