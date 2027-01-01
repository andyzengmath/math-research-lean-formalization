module

public import GlobalResolutions.CochainVertex
public import HolFol.FamilyEvaluation

/-!
# The values of families of `L∞`-morphisms on the simplices of full smooth integration

Let `X` and `Y` be `L∞`-algebroids over the manifold `M`. An `n`-simplex `K` of the mapping space
from `X` to `Y` is a family of `L∞`-morphisms from `X` to `Y`, whose parameters are the polynomial
forms on the simplex `Δ^n`. In the language of dg manifolds it is a map

`K : X[1] × T[1]Δ^n → Y[1]`.

Let `P` be a set of parameters, for example an open subset `U` of some `ℝ^d`. A `p`-simplex `σ` of
the full smooth integration of `X` over `P` is a map of dg manifolds `P × T[1]Δ^p → X[1]`. Each
operator `τ : [p] → [n]` gives the affine map

`λ_τ : Δ^p → Δ^n`, `(λ_τ t)_j = ∑_{τ(i) = j} t_i`,

in barycentric coordinates. In Theorem 5.3 of the paper the value of `K` on `σ` and `τ` is given by
the composition

`Θ_n(K)(σ, τ) = K ∘ (σ, T[1]λ_τ)`.

This is a `p`-simplex of the full smooth integration of `Y` over `P` with the same base map as `σ`.
Here we construct this simplex and prove its properties. The simplicial functor of Theorem 5.3 is
formed from these simplices in `GlobalResolutions.SimplicialIntegration`.

**The construction.** In terms of functions, `σ` consists of its base map `P × Δ^p → M` and of a
homomorphism of dg algebras `φ` from the Chevalley–Eilenberg algebra `CE(X)` to the forms along
`Δ^p` with smooth dependence on `P`. The pull-back of polynomial forms along `λ_τ` is a homomorphism
`α` from the polynomial forms on `Δ^n` to the same algebra of forms. The evaluation of the family
`K` along `α` and `φ` is a homomorphism from `CE(Y)` to these forms
(`HolFol.LInfAlgebroidCat.evalSimplex`). It is the homomorphism of `Θ_n(K)(σ, τ)`.

For this definition the module of `X` has to lie in negative degrees, and it has to be finitely
generated in each degree. This module consists of the sections of `X[1]`, so the first condition
means that `X` is connective. Nothing is assumed about `Y`. If `Y` has the same two properties and
if its module is projective, then `K` corresponds to a homomorphism of dg algebras
`K^* : CE(Y) → Ω_n ⊗ CE(X)` by the polynomial dictionary (Lemma 3.6 of the paper), where `Ω_n`
denotes the polynomial forms on `Δ^n`. In this case the homomorphism of `Θ_n(K)(σ, τ)` is the
composition of `K^*` with the homomorphism

`Ω_n ⊗ CE(X) → Ω(Δ^p; C^∞(P))`, `η ⊗ ξ ↦ λ_τ^* η · φ(ξ)`,

which is the pull-back of functions along the pair `(σ, T[1]λ_τ)`. So the formula of the paper holds
literally.

**The case `n = p`.** The simplices `σ · K = Θ_p(K)(σ, id)` determine all values, because
`Θ_n(K)(σ, τ) = σ · τ^* K`. The properties are proved for `σ · K` first.

## Main definitions

* `CochainSimplex.actAlong`: the simplex `Θ_n(K)(σ, τ)`.
* `CochainSimplex.act`: the simplex `σ · K = Θ_p(K)(σ, id)`.
* `CochainSimplex.pairHom`: the pull-back of functions along the pair `(σ, T[1]λ_τ)`.

## Main results

* `ScalarFamily.point_polynomialForms_comp_formPullback`: the formula for `λ_τ` in barycentric
  coordinates.
* `CochainSimplex.actAlong_eq_act`, `CochainSimplex.actAlong_id`: the relation between the two
  definitions.
* `CochainSimplex.pullback_act`, `CochainSimplex.pullback_actAlong`,
  `CochainSimplex.actAlong_sHom_map`: the compatibility with the simplicial operators on `σ` and on
  `K`.
* `CochainSimplex.change_act`, `CochainSimplex.restrict_act`: the compatibility with the change of
  the parameters in `P`.
* `CochainSimplex.act_eId`, `CochainSimplex.act_sHomComp`: the identity and the composition of
  families.
* `CochainSimplex.act_map_homEquiv'`: the value of the constant family of an `L∞`-morphism `F` is
  the simplex which is given by the composition with the pull-back of cochains along `F`.
* `CochainSimplex.constant_act`, `CochainSimplex.constant_actAlong`: each family sends the constant
  simplex at a smooth map `y : P → M` to the constant simplex at `y`. More generally,
  `CochainSimplex.comp_ceAug_act` describes the values on the simplices which factor through the
  augmentation `CE(X) → C^∞(M)`.
* `CochainSimplex.actAlong_map_eq`, `CochainSimplex.actAlong_map_apply_of_eq_sum`: the formula
  `Θ_n(K)(σ, τ) = K ∘ (σ, T[1]λ_τ)` in terms of the homomorphism `K^*`.
-/

@[expose] public section

open CategoryTheory SimplicialCategory HolFol HolFol.LInfAlgebroidCat Opposite Set
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions.Kernel

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {P S : Set V} {Q : Set V'} {m n p q : ℕ}

/-! ### The affine maps of simplices and the polynomial forms -/

namespace Bar.ScalarFamily

/-- **The affine map `λ_τ : Δ^m → Δ^n` of an operator `τ : [m] → [n]`.** The pull-back of polynomial
forms along `τ`, considered as smooth forms with parameters in `P`, sends the barycentric coordinate
`t_j` of `Δ^n` to the function `(x, t) ↦ ∑_{τ(i) = j} t_i` on `P × Δ^m`. So it is the pull-back
along the map `λ_τ` with `(λ_τ t)_j = ∑_{τ(i) = j} t_i`. -/
theorem point_polynomialForms_comp_formPullback (τ : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (n + 1)) (x : P)
    (t : ordered m) :
    (point x t).hom (((polynomialForms P m).comp (formPullback ℝ τ)).toAlgHom (coordForm ℝ n j)) =
      ∑ i with τ.toOrderHom i = j, weights t.val i := by
  rw [← pullbackHom_comp_polynomialForms P τ]
  refine (point_pullback _ x t _).trans ((point_polynomialForms j x _).trans ?_)
  exact SimplexMap.weights_map (SSet.stdSimplex.objEquiv.symm τ) t.val j

/-- The formula for the barycentric coordinates characterizes the pull-back of polynomial forms
along `λ_τ`. -/
theorem eq_polynomialForms_comp_formPullback_iff (τ : ⦋m⦌ ⟶ ⦋n⦌)
    {φ : CdgaHom (formCdga ℝ n) (cdga P m)} :
    φ = (polynomialForms P m).comp (formPullback ℝ τ) ↔
      ∀ (j : Fin (n + 1)) (x : P) (t : ordered m), (point x t).hom (φ.toAlgHom (coordForm ℝ n j)) =
        ∑ i with τ.toOrderHom i = j, weights t.val i := by
  constructor
  · rintro rfl
    exact point_polynomialForms_comp_formPullback τ
  · exact fun h => formHom_ext ℝ fun j => ext_zero (φ.map_mem (coordForm_mem ℝ n j))
      (((polynomialForms P m).comp (formPullback ℝ τ)).map_mem (coordForm_mem ℝ n j)) fun x t =>
        (h j x t).trans (point_polynomialForms_comp_formPullback τ j x t).symm

end Bar.ScalarFamily

namespace CE.CochainSimplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {X Y Z : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯)} (hX : X.IsConnective)
  (hX' : X.IsDegreewiseFinite)

/-! ### The values of a family -/

/-- **The value `Θ_n(K)(σ, τ) = K ∘ (σ, T[1]λ_τ)` of a family of `L∞`-morphisms.** Let `X` be zero
in all degrees `i ≥ 0` and finitely generated in each degree, and let `K` be an `n`-simplex of the
mapping space from `X` to `Y`, that is, a family of `L∞`-morphisms with the polynomial forms on
`Δ^n` as parameters. Let `σ` be a `p`-simplex of the full smooth integration of `X` over `P`, and
let `τ : [p] → [n]` be an operator. The value is the `p`-simplex of the full smooth integration of
`Y` with the base map of `σ` whose homomorphism is the evaluation of `K` along the pull-back of
polynomial forms along `λ_τ : Δ^p → Δ^n` and along the homomorphism of `σ`. For the formula with the
composition see `CochainSimplex.actAlong_map_eq`. -/
def actAlong (σ : CochainSimplex (ceFunctions X.str) P p) (K : (sHom X Y) _⦋n⦌) (τ : ⦋p⦌ ⟶ ⦋n⦌) :
    CochainSimplex (ceFunctions Y.str) P p where
  base := σ.base
  joint := σ.joint
  map := evalSimplex hX hX' ((ScalarFamily.polynomialForms P p).comp (formPullback ℝ τ)) σ.map K
  map_functions a := (evalSimplex_ceFunctions hX hX' _ σ.map K a).trans (σ.map_functions a)

/-- **The action of the mapping space on the simplices.** For a `p`-simplex `σ` of the full smooth
integration of `X` and a `p`-simplex `K` of the mapping space from `X` to `Y` of the same dimension,
this is the value `σ · K = Θ_p(K)(σ, id)` of the family `K` on `σ`, where the parameters of the
family are the coordinates of the simplex. Its base map is the base map of `σ`, and its homomorphism
is the evaluation of `K` along the inclusion of the polynomial forms on `Δ^p` into the smooth forms
and along the homomorphism of `σ`. -/
def act (σ : CochainSimplex (ceFunctions X.str) P p) (K : (sHom X Y) _⦋p⦌) :
    CochainSimplex (ceFunctions Y.str) P p where
  base := σ.base
  joint := σ.joint
  map := evalSimplex hX hX' (ScalarFamily.polynomialForms P p) σ.map K
  map_functions a := (evalSimplex_ceFunctions hX hX' _ σ.map K a).trans (σ.map_functions a)

section Formulas

variable (σ : CochainSimplex (ceFunctions X.str) P p) (K : (sHom X Y) _⦋n⦌) (τ : ⦋p⦌ ⟶ ⦋n⦌)
  (L : (sHom X Y) _⦋p⦌)

@[simp] theorem actAlong_base : (σ.actAlong hX hX' K τ).base = σ.base := rfl

theorem actAlong_map : (σ.actAlong hX hX' K τ).map =
    evalSimplex hX hX' ((ScalarFamily.polynomialForms P p).comp (formPullback ℝ τ)) σ.map K := rfl

@[simp] theorem act_base : (σ.act hX hX' L).base = σ.base := rfl

theorem act_map : (σ.act hX hX' L).map =
    evalSimplex hX hX' (ScalarFamily.polynomialForms P p) σ.map L := rfl

/-- The values of a family are determined by the action: `Θ_n(K)(σ, τ) = σ · τ^* K`. -/
theorem actAlong_eq_act :
    σ.actAlong hX hX' K τ = σ.act hX hX' ((sHom X Y).map τ.op K) :=
  ext rfl (evalSimplex_map hX hX' σ.map K τ _).symm

/-- The action is the value for the identity operator: `σ · L = Θ_p(L)(σ, id)`. -/
theorem actAlong_id : σ.actAlong hX hX' L (𝟙 ⦋p⦌) = σ.act hX hX' L := by
  rw [actAlong_eq_act, op_id, (sHom X Y).map_id]
  rfl

end Formulas

/-! ### Simplicial operators and changes of parameters -/

section Operators

variable (σ : CochainSimplex (ceFunctions X.str) P p) (K : (sHom X Y) _⦋p⦌)

/-- **The action is compatible with the simplicial operators**: `θ^* (σ · K) = θ^* σ · θ^* K` for
each operator `θ : [q] → [p]`. Here `θ` acts on the simplices of the full smooth integrations by the
pull-back along the affine map which belongs to `θ`. -/
theorem pullback_act (θ : ⦋q⦌ ⟶ ⦋p⦌) :
    (σ.act hX hX' K).pullback (SSet.stdSimplex.objEquiv.symm θ) =
      (σ.pullback (SSet.stdSimplex.objEquiv.symm θ)).act hX hX' ((sHom X Y).map θ.op K) :=
  ext rfl (comp_evalSimplex_of_comp_eq hX hX' _ σ.map K
    (ScalarFamily.pullbackHom_comp_polynomialForms P θ))

/-- **The action is compatible with the change of the parameters**: `g^* (σ · K) = g^* σ · K` for
each smooth map `g : Q → P`. -/
theorem change_act {g : V' → V} (hg : SmoothParameter g Q P) :
    (σ.act hX hX' K).change hg = (σ.change hg).act hX hX' K :=
  ext rfl ((comp_evalSimplex hX hX' _ σ.map K (ScalarFamily.changeHom hg p)).trans
    (congrArg (fun α => evalSimplex hX hX' α ((ScalarFamily.changeHom hg p).comp σ.map) K)
      (ScalarFamily.changeHom_comp_polynomialForms hg p)))

/-- The action is compatible with the restriction to a smaller set of parameters. -/
theorem restrict_act (h : S ⊆ P) :
    (σ.act hX hX' K).restrict h = (σ.restrict h).act hX hX' K :=
  σ.change_act hX hX' K (.restrict h)

variable (K : (sHom X Y) _⦋n⦌) (τ : ⦋p⦌ ⟶ ⦋n⦌)

/-- **Simplicial operators on the source and on the target**: for an operator `θ : [q] → [p]` one
has `θ^* Θ_n(K)(σ, τ) = Θ_n(K)(θ^* σ, τ θ)`. The reason is that `λ_{τ θ} = λ_τ ∘ λ_θ`. -/
theorem pullback_actAlong (θ : ⦋q⦌ ⟶ ⦋p⦌) :
    (σ.actAlong hX hX' K τ).pullback (SSet.stdSimplex.objEquiv.symm θ) =
      (σ.pullback (SSet.stdSimplex.objEquiv.symm θ)).actAlong hX hX' K (θ ≫ τ) := by
  rw [actAlong_eq_act, actAlong_eq_act, pullback_act, op_comp, Functor.map_comp_apply]

/-- **Simplicial operators on the mapping space**: for an operator `α : [m] → [n]` one has
`Θ_m(α^* K)(σ, κ) = Θ_n(K)(σ, α κ)`. -/
theorem actAlong_sHom_map (α : ⦋m⦌ ⟶ ⦋n⦌) (κ : ⦋p⦌ ⟶ ⦋m⦌) :
    σ.actAlong hX hX' ((sHom X Y).map α.op K) κ = σ.actAlong hX hX' K (κ ≫ α) := by
  rw [actAlong_eq_act, actAlong_eq_act, op_comp, Functor.map_comp_apply]

/-- The values of a family are compatible with the change of the parameters:
`g^* Θ_n(K)(σ, τ) = Θ_n(K)(g^* σ, τ)` for each smooth map `g : Q → P`. -/
theorem change_actAlong {g : V' → V} (hg : SmoothParameter g Q P) :
    (σ.actAlong hX hX' K τ).change hg = (σ.change hg).actAlong hX hX' K τ := by
  rw [actAlong_eq_act, actAlong_eq_act, change_act]

/-- The values of a family are compatible with the restriction to a smaller set of parameters. -/
theorem restrict_actAlong (h : S ⊆ P) :
    (σ.actAlong hX hX' K τ).restrict h = (σ.restrict h).actAlong hX hX' K τ :=
  σ.change_actAlong hX hX' K τ (.restrict h)

end Operators

/-! ### Identities, compositions and constant families -/

section Category

variable (σ : CochainSimplex (ceFunctions X.str) P p)

/-- **Identities.** The `p`-simplex of the mapping space which belongs to the identity of `X` acts
as the identity. -/
theorem act_eId (x : (MonoidalCategoryStruct.tensorUnit SSet) _⦋p⦌) :
    σ.act hX hX' ((eId SSet X).app (op ⦋p⦌) x) = σ :=
  ext rfl (evalSimplex_id hX hX' _ σ.map x)

/-- **Compositions.** Let `Y` also be zero in all degrees `i ≥ 0` and finitely generated in each
degree. The composition `L ∘ K` of a `p`-simplex `K` of the mapping space from `X` to `Y` and a
`p`-simplex `L` of the mapping space from `Y` to `Z` acts by `σ · (L ∘ K) = (σ · K) · L`. -/
theorem act_sHomComp (hY : Y.IsConnective) (hY' : Y.IsDegreewiseFinite) (K : (sHom X Y) _⦋p⦌)
    (L : (sHom Y Z) _⦋p⦌) :
    σ.act hX hX' ((sHomComp X Y Z).app (op ⦋p⦌) (K, L)) = (σ.act hX hX' K).act hY hY' L :=
  ext rfl (evalSimplex_comp hX hX' _ σ.map K hY hY' L)

/-- **Constant families.** The degenerate `p`-simplex of the mapping space at an `L∞`-morphism
`F : X ⟶ Y` acts in the same way as `F`: the value is the simplex with the base map of `σ` whose
homomorphism is the composition of the pull-back of cochains `F^* : CE(Y) → CE(X)` with the
homomorphism of `σ`. -/
theorem act_map_homEquiv' (θ : ⦋p⦌ ⟶ ⦋0⦌) (F : X ⟶ Y) :
    σ.act hX hX' ((sHom X Y).map θ.op (homEquiv' X Y F)) = σ.comp (cePull F) (cePull_isOver F) :=
  ext rfl (evalSimplex_map_homEquiv' hX hX' _ σ.map θ F)

variable (τ : ⦋p⦌ ⟶ ⦋n⦌)

/-- The values of the identity simplices: `Θ_n(id)(σ, τ) = σ`. -/
theorem actAlong_eId (x : (MonoidalCategoryStruct.tensorUnit SSet) _⦋n⦌) :
    σ.actAlong hX hX' ((eId SSet X).app (op ⦋n⦌) x) τ = σ :=
  ext rfl (evalSimplex_id hX hX' _ σ.map x)

/-- The values of a composition: `Θ_n(L ∘ K)(σ, τ) = Θ_n(L)(Θ_n(K)(σ, τ), τ)`. Here `Y` is also zero
in all degrees `i ≥ 0` and finitely generated in each degree. -/
theorem actAlong_sHomComp (hY : Y.IsConnective) (hY' : Y.IsDegreewiseFinite)
    (K : (sHom X Y) _⦋n⦌) (L : (sHom Y Z) _⦋n⦌) :
    σ.actAlong hX hX' ((sHomComp X Y Z).app (op ⦋n⦌) (K, L)) τ =
      (σ.actAlong hX hX' K τ).actAlong hY hY' L τ :=
  ext rfl (evalSimplex_comp hX hX' _ σ.map K hY hY' L)

/-- The values of a constant family: if `K` is the degenerate `n`-simplex at an `L∞`-morphism `F`,
then `Θ_n(K)(σ, τ)` is the simplex with the base map of `σ` whose homomorphism is the composition of
the pull-back of cochains along `F` with the homomorphism of `σ`. -/
theorem actAlong_map_homEquiv' (θ : ⦋n⦌ ⟶ ⦋0⦌) (F : X ⟶ Y) :
    σ.actAlong hX hX' ((sHom X Y).map θ.op (homEquiv' X Y F)) τ =
      σ.comp (cePull F) (cePull_isOver F) :=
  ext rfl (evalSimplex_map_homEquiv' hX hX' _ σ.map θ F)

end Category

/-! ### Constant simplices -/

section Constant

/-- The augmentation `CE(X) → C^∞(M)`, which is the value of the cochains on the empty word, is the
identity on the functions on `M`. -/
theorem isOver_ceAug (X : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯)) :
    (ceAug X.str).IsOver (ceFunctions X.str) (Cdga.Functions.ofComm ℝ C^∞⟮I, M; ℝ⟯) :=
  ceAug_toCE X.str (Cdga.Functions.ofComm ℝ C^∞⟮I, M; ℝ⟯)

/-- **The simplices which factor through the augmentation.** Let `v` be a `p`-simplex over `P` of
the algebra `C^∞(M)`, considered as a dg algebra with the differential zero. The composition with
the augmentation of the Chevalley–Eilenberg algebra gives a simplex of `X` and a simplex of `Y`.
Then each `p`-simplex `K` of the mapping space from `X` to `Y` sends the first simplex to the second
one. The reason is that the families of pull-backs of cochains are pointed: on the empty word they
do not produce forms in the parameters of the family. Nothing is assumed about `Y`. -/
theorem comp_ceAug_act
    (v : CochainSimplex (Cdga.Functions.ofComm ℝ C^∞⟮I, M; ℝ⟯) P p) (K : (sHom X Y) _⦋p⦌) :
    (v.comp (ceAug X.str) (isOver_ceAug X)).act hX hX' K =
      v.comp (ceAug Y.str) (isOver_ceAug Y) :=
  ext rfl (evalSimplex_comp_ceAug hX hX' _ K v.map)

variable {y : P → M} (h : Joint I fun x (_ : ordered p) => y x)

/-- The constant simplex at a smooth map `y : P → M` in the full smooth integration of `X` factors
through the augmentation. Here the module of `X` lies in negative degrees. -/
theorem comp_ceAug_constant :
    (constant (Cdga.Functions.isConnected_ofComm ℝ C^∞⟮I, M; ℝ⟯) h).comp (ceAug X.str)
      (isOver_ceAug X) = constant (isConnected_ceFunctions X.str hX) h :=
  comp_constant _ _ h _ _

/-- **Each family fixes the constant simplices.** Let the module of `Y` also lie in negative
degrees, and let `y : P → M` be a smooth map. Then each `p`-simplex `K` of the mapping space from
`X` to `Y` sends the constant simplex of `X` at `y` to the constant simplex of `Y` at `y`. -/
theorem constant_act (hY : Y.IsConnective) (K : (sHom X Y) _⦋p⦌) :
    (constant (isConnected_ceFunctions X.str hX) h).act hX hX' K =
      constant (isConnected_ceFunctions Y.str hY) h := by
  rw [← comp_ceAug_constant hX h, ← comp_ceAug_constant hY h, comp_ceAug_act]

/-- **Each mapping simplex fixes the constant simplices.** Let the module of `Y` also lie in
negative degrees, and let `y : P → M` be a smooth map. Then `Θ_n(K)(c_y, τ) = c_y` for each
`n`-simplex `K` of the mapping space from `X` to `Y` and each operator `τ : [p] → [n]`, where `c_y`
denotes the constant `p`-simplex at `y` in the full smooth integrations of `X` and of `Y`. -/
theorem constant_actAlong (hY : Y.IsConnective) (K : (sHom X Y) _⦋n⦌) (τ : ⦋p⦌ ⟶ ⦋n⦌) :
    (constant (isConnected_ceFunctions X.str hX) h).actAlong hX hX' K τ =
      constant (isConnected_ceFunctions Y.str hY) h := by
  rw [actAlong_eq_act, constant_act hX hX' h hY]

/-- **The values on the constant simplices at a vertex.** Let `v` be a vertex of the full smooth
integration of `X` over `P`, and let `θ` be the operator from `[p]` to `[0]`. Then
`θ^* v · K = θ^* (v · K₀)` for each `p`-simplex `K` and each vertex `K₀` of the mapping space from
`X` to `Y`. So the value on the left side is the constant simplex at a vertex, and it does not
depend on `K`. Nothing is assumed about `Y`. -/
theorem pullback_vertex_act (v : CochainSimplex (ceFunctions X.str) P 0) (θ : ⦋p⦌ ⟶ ⦋0⦌)
    (K : (sHom X Y) _⦋p⦌) (K₀ : (sHom X Y) _⦋0⦌) :
    (v.pullback (SSet.stdSimplex.objEquiv.symm θ)).act hX hX' K =
      (v.act hX hX' K₀).pullback (SSet.stdSimplex.objEquiv.symm θ) := by
  have hv : v = (vertexOfJoint (Cdga.Functions.isConnected_ofComm ℝ C^∞⟮I, M; ℝ⟯) v.joint).comp
      (ceAug X.str) (isOver_ceAug X) := vertex_ext (isConnected_ceFunctions X.str hX) rfl
  rw [hv, comp_pullback, comp_ceAug_act, comp_ceAug_act, comp_pullback]

end Constant

/-! ### The formula of the paper -/

section Pair

variable {C : Type*} [Ring C] [Algebra ℝ C] {𝓒 : Cdga ℝ C} {f : 𝓒.Functions C^∞⟮I, M; ℝ⟯}

/-- **The pull-back of functions along the pair `(σ, T[1]λ_τ)`.** Let `𝓒` be a commutative dg
algebra over the smooth functions on `M`, which is considered as the algebra of functions on a
dg manifold `𝓔`. A `p`-simplex `σ` of `𝓒` over `P` is a map from `P × T[1]Δ^p` to `𝓔`, and each
operator `τ : [p] → [n]` gives the affine map `λ_τ : Δ^p → Δ^n`. The pair of the two maps is a map
from `P × T[1]Δ^p` to `𝓔 × T[1]Δ^n`. The pull-back of functions along this pair is the homomorphism
`η ⊗ c ↦ λ_τ^* η · σ^* c` from the tensor product of the polynomial forms on `Δ^n` and `𝓒` to the
forms along `Δ^p`, see `CochainSimplex.pairHom_tm`. -/
def pairHom (σ : CochainSimplex f P p) (τ : ⦋p⦌ ⟶ ⦋n⦌) :
    CdgaHom ((formCdga ℝ n).tensor 𝓒) (ScalarFamily.cdga P p) :=
  ((ScalarFamily.polynomialForms P p).comp (formPullback ℝ τ)).tensorLift σ.map

/-- The pull-back of functions along the pair `(σ, T[1]λ_τ)` sends `η ⊗ c` to the product of the
pull-back of the polynomial form `η` along the affine map `λ_τ` and the value of the homomorphism of
`σ` on `c`. -/
theorem pairHom_tm (σ : CochainSimplex f P p) (τ : ⦋p⦌ ⟶ ⦋n⦌) (η : Form ℝ n) (c : C) :
    (σ.pairHom τ).toAlgHom (tm (formCdga ℝ n) 𝓒 η c) =
      (ScalarFamily.pullback (SSet.stdSimplex.objEquiv.symm τ) P).hom
        ((ScalarFamily.polynomialForms P n).toAlgHom η) * σ.map.toAlgHom c :=
  (CdgaHom.tensorLift_tm _ σ.map η c).trans (congrArg (· * σ.map.toAlgHom c)
    (congrArg (fun φ => φ.toAlgHom η) (ScalarFamily.pullbackHom_comp_polynomialForms P τ)).symm)

variable [Module.Projective C^∞⟮I, M; ℝ⟯ Y.carrier] (hY : Y.IsConnective)
  (hY' : Y.IsDegreewiseFinite) (σ : CochainSimplex (ceFunctions X.str) P p) (K : (sHom X Y) _⦋n⦌)
  (τ : ⦋p⦌ ⟶ ⦋n⦌)

/-- **The formula `Θ_n(K)(σ, τ) = K ∘ (σ, T[1]λ_τ)` of the paper.** Let the module of `Y` also be
zero in all degrees `i ≥ 0` and finitely generated in each degree, and let it be projective over
`C^∞(M)`. Let `K^* : CE(Y) → Ω_n ⊗ CE(X)` be the homomorphism of dg algebras which belongs to the
`n`-simplex `K` of the mapping space by the polynomial dictionary
(`HolFol.LInfAlgebroidCat.mapSSetIsoTensor`), where `Ω_n` denotes the polynomial forms on `Δ^n`.
Then the homomorphism of the value of `K` on `σ` and `τ` is the composition of `K^*` with the
pull-back of functions along the pair `(σ, T[1]λ_τ)`. -/
theorem actAlong_map_eq : (σ.actAlong hX hX' K τ).map =
    (σ.pairHom τ).comp (Subtype.val ((mapSSetIsoTensor hX hX' hY hY').hom.app (op ⦋n⦌) K)) :=
  evalSimplex_eq hX hX' _ σ.map K hY hY'

/-- The formula of the paper in terms of elements. Let `Y` and `K^*` be as in
`CochainSimplex.actAlong_map_eq`, and let `K^* c = ∑ i, η_i ⊗ ξ_i` for a cochain `c` on `Y`. Then
the homomorphism of the value of `K` on `σ` and `τ` sends `c` to `∑ i, λ_τ^* η_i · φ(ξ_i)`, where
`φ` is the homomorphism of `σ`. -/
theorem actAlong_map_apply_of_eq_sum {ι : Type*} (s : Finset ι) (η : ι → Form ℝ n)
    (ξ : ι → CEAlg X.dg.toGrModule) (c : CEAlg Y.dg.toGrModule)
    (h : (Subtype.val ((mapSSetIsoTensor hX hX' hY hY').hom.app (op ⦋n⦌) K)).toAlgHom c =
      ∑ i ∈ s, tm (formCdga ℝ n) (ceCdga X.str) (η i) (ξ i)) :
    (σ.actAlong hX hX' K τ).map.toAlgHom c =
      ∑ i ∈ s, (ScalarFamily.pullback (SSet.stdSimplex.objEquiv.symm τ) P).hom
        ((ScalarFamily.polynomialForms P n).toAlgHom (η i)) * σ.map.toAlgHom (ξ i) := by
  rw [actAlong_map_eq hX hX' hY hY']
  refine (congrArg (σ.pairHom τ).toAlgHom h).trans ((map_sum (σ.pairHom τ).toAlgHom _ s).trans ?_)
  exact Finset.sum_congr rfl fun i _ => σ.pairHom_tm τ (η i) (ξ i)

end Pair

end CE.CochainSimplex

end GlobalResolutions.Kernel
