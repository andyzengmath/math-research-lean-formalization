module

public import GlobalResolutions.HigherPrism

@[expose] public section

/-!
# The higher prism of an edge

A shuffle path with one parameter step is determined by the number `i` of base steps in front of
this step. Hence the operator of an edge is the alternating sum over `i` which occurs in the
prism operator of a simplicial homotopy. There is no further sign.

* `Raw.prismMap_eq_higherPrism` identifies the prism operator of a homotopy given by
  `H : S ⊗ Δ[1] ⟶ Y` with the operator of the nondegenerate edge of `Δ[1]`, applied to the
  pullback along `H`.
* `Raw.edgeHomotopy` is the homotopy between the inclusions of `S` over the two vertices of an edge
  `τ` of `X`, and `Raw.higherPrism_edge` says that its prism operator is the operator of `τ`.
* `Raw.higherPrism_edge_val_zero` computes the value at a vertex of `S`.
-/

open CategoryTheory MonoidalCategory
open scoped Simplicial

universe u

namespace GlobalResolutions.Raw

open HigherCoherence (first last)

variable {S X Y : SSet.{u}} {R : Type*} [Ring R]

/-- The first coordinate of the path with `i` base steps in front of the parameter step, as a
`(p + 1)`-simplex of the interval. It is zero through the vertex `i` and one thereafter. -/
private theorem map_param_single {p : ℕ} (i : Fin (p + 1)) :
    (Δ[1] : SSet.{u}).map (ShufflePath.single i).param.op (SSet.yonedaEquiv (𝟙 Δ[1])) =
      SSet.stdSimplex.objMk₁ i.succ.castSucc := by
  ext k : 1
  change Fin (p + 1 + 1) at k
  refine Fin.ext ((ShufflePath.param_single i k).trans ?_)
  change _ = (if k.castSucc < i.succ.castSucc then (0 : Fin 2) else 1).val
  have h : k.castSucc < i.succ.castSucc ↔ k.val ≤ i.val := Nat.lt_succ_iff
  simp only [h]
  split_ifs <;> rfl

/-- The prism operator of a simplicial homotopy is the higher prism operator of the nondegenerate
edge of the interval, applied to the cochain pulled back to the cylinder. -/
theorem prismMap_eq_higherPrism [Coeff R] {f g : S ⟶ Y} (H : SSet.Homotopy f g)
    (c : Cochain Y R) :
    prismMap H c = higherPrism S R (SSet.yonedaEquiv (𝟙 Δ[1])) (pullback R H.h c) := by
  ext p σ
  rw [higherPrism_val, ShufflePath.sum_single]
  change ∑ i : Fin (p + 1), (-1 : ℤ) ^ i.val •
    c.val (p + 1) (H.toSimplicialObjectHomotopy.h i σ) = _
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [ShufflePath.inv_single, ShufflePath.base_single, map_param_single, Prism.prismSimplex_eq]
  rfl

private theorem edge_start (τ : X _⦋1⦌) :
    SSet.ι₀ ≫ S ◁ SSet.yonedaEquiv.symm τ = atVertex S (first τ) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ => ?_
  refine Prod.ext rfl ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (X.map_comp _ _) τ)
  refine congrArg (fun f : m.unop ⟶ ⦋1⦌ => X.map f.op τ) ?_
  ext k
  rfl

private theorem edge_end (τ : X _⦋1⦌) :
    SSet.ι₁ ≫ S ◁ SSet.yonedaEquiv.symm τ = atVertex S (last τ) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ => ?_
  refine Prod.ext rfl ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (X.map_comp _ _) τ)
  refine congrArg (fun f : m.unop ⟶ ⦋1⦌ => X.map f.op τ) ?_
  ext k
  rfl

/-- An edge of `X` is a homotopy between the inclusions of `S` into `S ⊗ X` over its two
vertices. -/
def edgeHomotopy (S : SSet.{u}) (τ : X _⦋1⦌) :
    SSet.Homotopy (atVertex S (first τ)) (atVertex S (last τ)) where
  h := S ◁ SSet.yonedaEquiv.symm τ
  h₀ := by exact edge_start τ
  h₁ := by exact edge_end τ
  rel := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
    exact False.elim z.1.2

/-- The higher prism operator of an edge `τ` is the prism operator of the homotopy given
by `τ`. -/
theorem higherPrism_edge [Coeff R] (τ : X _⦋1⦌) :
    higherPrism S R τ = prismMap (edgeHomotopy S τ) := by
  ext1 c
  rw [prismMap_eq_higherPrism]
  refine Eq.trans ?_ (higherPrism_pullback_parameter _ _ c).symm
  rw [SSet.yonedaEquiv_symm_app_id]

/-- At a vertex of `S` the operator of an edge `τ` evaluates the cochain on the edge `τ` over this
vertex. -/
theorem higherPrism_edge_val_zero (τ : X _⦋1⦌) (c : Cochain (S ⊗ X) R) (a : S _⦋0⦌) :
    (higherPrism S R τ c).val 0 a = c.val 1 (S.σ 0 a, τ) := by
  rw [higherPrism_val, ShufflePath.sum_single]
  refine (Fin.sum_univ_one _).trans ?_
  rw [ShufflePath.inv_single, Fin.val_zero, pow_zero, one_smul, ShufflePath.base_single]
  have h : (ShufflePath.single (0 : Fin (0 + 1))).param = 𝟙 ⦋1⦌ := by
    ext k
    have hk : k.val < 2 := k.isLt
    refine (ShufflePath.param_single 0 k).trans ?_
    change (if k.val ≤ 0 then 0 else 1) = k.val
    split_ifs <;> omega
  have h' : X.map (ShufflePath.single (0 : Fin (0 + 1))).param.op τ = τ := by
    rw [h]
    simp
  exact congrArg (fun t => c.val 1 (S.σ 0 a, t)) h'

end GlobalResolutions.Raw
