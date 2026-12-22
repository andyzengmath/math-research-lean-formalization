module

public import GlobalResolutions.BarBlockComplex
public import GlobalResolutions.BarEdgeEquations
public import GlobalResolutions.BarActualValues

@[expose] public section

/-!
# Vertex differentials of a framed family

The object cochain preserves the object label in every simplex degree.
At a vertex it acts by the zero-form part of the structure form. The
degree-zero curvature equation makes this matrix square to zero.
-/

open CategoryTheory
open scoped Simplicial Matrix.Norms.Operator
open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.FramedAt

variable {p k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {path : Fin (k + 1) → Fin (l + 1)}
    {m : Fin k → ℤ} {f : Input k → Forms E (Matrix n n ℝ) p} {x : E}
    (h : FramedAt obj grade path m f x)

include h

theorem objectCochain_shift (a : Fin (k + 1)) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    (objectCochain obj path f x a).val q σ ∈ Grading.shift obj grade 0 (1 - q) := by
  have hg : (objectCochain obj path f x a).val q σ ∈ (Raw.matrixCoeff ℝ grade).grade (1 - q) :=
    h.objectCochain_grade a q σ
  intro r c hrc
  obtain ⟨hr, hc⟩ := h.objectCochain_block a q σ r c hrc
  exact ⟨by rw [hr, hc, sub_self], mem_matrixCoeff_iff.mp hg r c hrc⟩

/-- Flatness gives a differential on the chosen summand at every vertex. -/
theorem vertex_differential (hflat : FlatAt f x) (a : Fin (k + 1))
    (σ : (Δ[p] : SSet.{0}) _⦋0⦌) :
    BlockDifferential obj grade (path a) ((objectCochain obj path f x a).val 0 σ) := by
  refine ⟨h.objectCochain_block a 0 σ, by simpa using h.objectCochain_shift a 0 σ, ?_⟩
  have hσ : StrictMono σ := by
    intro i j hij
    omega
  let e : Face p 0 := ⟨OrderEmbedding.ofStrictMono σ hσ⟩
  have he : σ = e.simplex := SSet.stdSimplex.ext _ _ (fun _ => rfl)
  rw [he, objectCochain_vertex]
  have hc := hflat a 0 _ (vertex_mem_ordered (e.vertices 0))
  rw [curvature, Pi.add_apply, differential_zero, zero_add] at hc
  rw [← product_zero_apply (m := 1), hc]
  rfl

end GlobalResolutions.Kernel.Bar.FramedAt
