module

public import GlobalResolutions.FaceRetraction
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

@[expose] public section

/-!
# Boundary extension using facet retractions

Evaluating a boundary map on the retraction onto each facet gives a family
of simplices in a single degree. Every boundary simplex factors through one
of these retractions, including simplices of higher degree.
-/

open CategoryTheory SSet
open scoped Simplicial

namespace GlobalResolutions.Poly

/-- Extending compatible facet values in degree `n` fills the whole boundary.
The supplied simplex gives the filler when the boundary is empty. -/
theorem extend_of_retractions (D : SSet.{0}) (n : ℕ) (d : D _⦋n⦌)
    (h : ∀ w : Fin (n + 1) → D _⦋n⦌,
      (∀ (i j : Fin (n + 1)) (r : ⦋n⦌ ⟶ ⦋n⦌), (∀ a, r a ≠ i) → (∀ a, r a ≠ j) →
        D.map r.op (w i) = D.map r.op (w j)) →
      ∃ u : D _⦋n⦌, ∀ (i : Fin (n + 1)) (r : ⦋n⦌ ⟶ ⦋n⦌), (∀ a, r a ≠ i) →
        D.map r.op u = D.map r.op (w i))
    (b : (∂Δ[n] : SSet) ⟶ D) : ∃ a : Δ[n] ⟶ D, ∂Δ[n].ι ≫ a = b := by
  cases n with
  | zero => exact ⟨SSet.yonedaEquiv.symm d, boundary.hom_ext₀⟩
  | succ n =>
    choose t ht hfix using facet_retraction n
    let x (i : Fin (n + 2)) : (∂Δ[n + 1] : SSet.{0}) _⦋n + 1⦌ := by
      refine ⟨stdSimplex.objEquiv.symm (t i), ?_⟩
      intro hsurj
      obtain ⟨a, ha⟩ := hsurj i
      exact ht i a ha
    let w (i : Fin (n + 2)) : D _⦋n + 1⦌ := b.app _ (x i)
    have fix {m : ℕ} (r : ⦋m⦌ ⟶ ⦋n + 1⦌) (i : Fin (n + 2)) (hi : ∀ a, r a ≠ i) :
        r ≫ t i = r := by
      apply SimplexCategory.Hom.ext
      exact DFunLike.ext _ _ fun a => hfix i (r a) (hi a)
    have compatible (i j : Fin (n + 2)) (r : ⦋n + 1⦌ ⟶ ⦋n + 1⦌)
        (hi : ∀ a, r a ≠ i) (hj : ∀ a, r a ≠ j) :
        D.map r.op (w i) = D.map r.op (w j) := by
      dsimp only [w]
      rw [← b.naturality_apply, ← b.naturality_apply]
      apply congrArg (b.app _)
      apply Subtype.ext
      apply stdSimplex.objEquiv.injective
      exact (fix r i hi).trans (fix r j hj).symm
    obtain ⟨u, hu⟩ := h w compatible
    refine ⟨SSet.yonedaEquiv.symm u, ?_⟩
    apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    ext σ
    obtain ⟨i, hi⟩ := (mem_boundary_iff_notMem_range σ.val).mp σ.property
    let r : ⦋m⦌ ⟶ ⦋n + 1⦌ := stdSimplex.objEquiv σ.val
    have hri := fix r i (fun a ha => hi ⟨a, ha⟩)
    have hx : (∂Δ[n + 1] : SSet.{0}).map r.op (x i) = σ := by
      apply Subtype.ext
      apply stdSimplex.objEquiv.injective
      exact hri
    have pull (v : D _⦋n + 1⦌) : D.map r.op (D.map (t i).op v) = D.map r.op v := by
      rw [← Functor.map_comp_apply, ← op_comp, hri]
    change D.map r.op u = b.app _ σ
    rw [← pull u, hu i (t i) (ht i), pull]
    exact (b.naturality_apply r.op (x i)).symm.trans (congrArg (b.app _) hx)

end GlobalResolutions.Poly
