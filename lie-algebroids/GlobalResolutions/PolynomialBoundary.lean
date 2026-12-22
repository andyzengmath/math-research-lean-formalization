module

public import GlobalResolutions.BoundaryRetractions
public import GlobalResolutions.FacetExtension
public import GlobalResolutions.PolynomialMatching
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

@[expose] public section

/-!
# Polynomial extension across every simplicial boundary

The test on a nonempty intersection of facets uses a monotone retraction
onto its vertices. The pullback by that retraction detects precisely the
restriction to the intersection. Once the facets extend, naturality gives
agreement on all boundary simplices, including degeneracies of any degree.
-/

open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Poly

variable {ι : Type} [Fintype ι] {p : ℕ}

/-- An endomorphism fixing the vertices of S fixes every trace on S. -/
theorem restrict_fixed (S : Finset ι) (f : ι → ι) (h : ∀ i ∈ S, f i = i)
    (α : Cell ι p) :
    restrict (Finset.subset_univ S) p (pull f p α) =
      restrict (Finset.subset_univ S) p α := by
  obtain ⟨α, rfl⟩ := trace_surjective _ _ α
  rw [pull_trace, restrict_trace, restrict_trace, trace_eq_iff]
  intro x hx v hv
  rw [Ambient.pullLinear_apply, bary_congr f id h hx.2, bary_id_apply]
  exact congrArg (α.val x) (funext fun i =>
    (bary_congr f id h (hv i).2).trans (bary_id_apply _))

/-- An endomorphism landing in S only sees the trace on S. -/
theorem pull_eq_of_restrict (S : Finset ι) (f : ι → ι) (h : ∀ i, f i ∈ S)
    {α β : Cell ι p}
    (e : restrict (Finset.subset_univ S) p α = restrict (Finset.subset_univ S) p β) :
    pull f p α = pull f p β := by
  have h' := congrArg (facePull (S := Finset.univ) (T := S) f (fun i _ => h i) p) e
  rw [facePull_restrict, facePull_restrict] at h'
  exact h'

/-- The data are whole-simplex forms, but only their restrictions to
the corresponding facets are prescribed. -/
theorem extend_operators (n p : ℕ) (w : Fin (n + 1) → Cell (Fin (n + 1)) p)
    (h : ∀ (i j : Fin (n + 1)) (r : ⦋n⦌ ⟶ ⦋n⦌), (∀ a, r a ≠ i) → (∀ a, r a ≠ j) →
      pull r.toOrderHom p (w i) = pull r.toOrderHom p (w j)) :
    ∃ u : Cell (Fin (n + 1)) p, ∀ (i : Fin (n + 1)) (r : ⦋n⦌ ⟶ ⦋n⦌), (∀ a, r a ≠ i) →
      pull r.toOrderHom p u = pull r.toOrderHom p (w i) := by
  let b := fun i => restrict (Finset.subset_univ (facet i)) p (w i)
  have compat (i j : Fin (n + 1)) :
      restrict (S := facet i ∩ facet j) Finset.inter_subset_left p (b i) =
      restrict Finset.inter_subset_right p (b j) := by
    dsimp only [b]
    rw [restrict_restrict, restrict_restrict]
    let S := facet i ∩ facet j
    by_cases hs : S.Nonempty
    · obtain ⟨r, hr, hfix⟩ := face_retraction S hs
      have e := h i j r
        (fun a => mem_facet.mp (Finset.mem_inter.mp (hr a)).1)
        (fun a => mem_facet.mp (Finset.mem_inter.mp (hr a)).2)
      exact (restrict_fixed S r.toOrderHom hfix (w i)).symm.trans
        ((congrArg (restrict (Finset.subset_univ S) p) e).trans
          (restrict_fixed S r.toOrderHom hfix (w j)))
    · have : Subsingleton (Form S p) := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        infer_instance
      exact Subsingleton.elim _ _
  obtain ⟨α, hα⟩ := extend_facets b compat
  refine ⟨trace Finset.univ p α, fun i r hr => ?_⟩
  apply pull_eq_of_restrict (facet i) r.toOrderHom (fun a => mem_facet.mpr (hr a))
  exact hα i

/-- Every compatible family, indexed by all simplices of the boundary,
is the restriction of a polynomial form of the same exterior degree. -/
theorem extend_boundary (n p : ℕ) (b : (∂Δ[n] : SSet.{0}) ⟶ degreeValues cells p) :
    ∃ a : Δ[n] ⟶ degreeValues cells p, ∂Δ[n].ι ≫ a = b :=
  extend_of_retractions (degreeValues cells p) n (0 : Cell (Fin (n + 1)) p)
    (extend_operators n p) b

/-- The boundary map of real polynomial de Rham complexes is epic for
every simplex. No compatibility of the choices of fillers with d is required. -/
theorem restriction_epi (n : ℕ) : Epi (restriction n) :=
  regraded_restrictAt_epi cells n (extend_boundary n)

attribute [instance] restriction_epi

/-- Surjectivity on the compatible families in each integer chain degree. -/
theorem restriction_surjective (n : ℕ) (i : ℤ) :
    Function.Surjective ((restriction n).f i) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

end GlobalResolutions.Poly
