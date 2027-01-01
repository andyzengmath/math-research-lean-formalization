module

public import GlobalResolutions.ExFunctor
public import GlobalResolutions.SheafCotensors

/-!
# The functor `Ex` for simplicial sheaves

For a simplicial set `Z` the simplicial set `Ex(Z)` has the maps `Sd Δ[n] → Z` as `n`-simplices,
where the subdivision `Sd Δ[n]` of the standard simplex is the nerve of the partially ordered set of
the nonempty subsets of `{0, …, n}`. For a simplicial sheaf `X` on the site of Euclidean open sets
let `Ex_𝓔 X` be the simplicial sheaf with the simplicial sets of sections `Ex(X(U))`. Its sheaf of
`n`-simplices is the matching object `M_{Sd Δ[n]} X`, which is the definition in the paper.

The simplicial set `Sd Δ[n]` is finite. So `Ex` preserves colimits of sequences
(`KanEx.preservesColimitsOfShape_nat_ex`), and the stalks are
`(Ex_𝓔 X)_d ≅ Ex(X_d)`, naturally in `X`. This is the first step in the proof of Proposition 4.3 of
the paper. The colimit `Ex^∞_𝓔` of the iterates of `Ex_𝓔` and the proposition itself are not treated
in this file.

## Main definitions

* `SimplicialSheaf.ex`: the functor `X ↦ Ex_𝓔 X`.

## Main results

* `SimplicialSheaf.exIsoMatching`: `(Ex_𝓔 X)_n ≅ M_{Sd Δ[n]} X`, naturally in `n` and `X`.
* `SimplicialSheaf.exStalkIso`: `(Ex_𝓔 X)_d ≅ Ex(X_d)`, naturally in `X`.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.SimplicialSheaf

universe u

/-- The `n`-simplices of `Ex(Z)` are the maps `Sd Δ[n] → Z`, naturally in `n` and `Z`. -/
def exIsoCosimplicialHom : SSet.ex.{u} ≅ cosimplicialHom SimplexCategory.sd.{u} :=
  NatIso.ofComponents
    (fun Z => NatIso.ofComponents
      (fun n => (Equiv.ulift (α := SimplexCategory.sd.{u}.obj n.unop ⟶ Z)).toIso)
      fun _ => rfl)
    fun _ => rfl

/-- The functor `Ex_𝓔` on simplicial sheaves. The simplicial sets of sections of `Ex_𝓔 X` are the
simplicial sets `Ex(X(U))`. -/
def ex : SimplicialSheaf.{u} ⥤ SimplicialSheaf.{u} := mapSections SSet.ex

/-- The simplicial sets of sections of `Ex_𝓔 X` are the simplicial sets `Ex(X(U))`. -/
theorem sections_ex (X : SimplicialSheaf.{u}) :
    sections.obj (ex.obj X) = sections.obj X ⋙ SSet.ex := rfl

/-- The sheaf of the `n`-simplices of `Ex_𝓔 X` is the matching object `M_{Sd Δ[n]} X`, naturally in
`n` and `X`. -/
def exIsoMatching : ex.{u} ≅ (SimplexCategory.sd.{u}.op ⋙ matching).flip :=
  mapSectionsIso exIsoCosimplicialHom

/-- The stalks of `Ex_𝓔 X` are the simplicial sets `Ex(X_d)`, naturally in `X`. -/
def exStalkIso (d : ℕ) : ex.{u} ⋙ stalk d ≅ stalk d ⋙ SSet.ex :=
  mapSectionsStalkIso SSet.ex d

end GlobalResolutions.SimplicialSheaf
