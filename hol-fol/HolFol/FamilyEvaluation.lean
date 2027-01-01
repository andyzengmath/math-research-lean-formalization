module

public import HolFol.CochainTensor

/-!
# The evaluation of families of `L∞`-morphisms

Let `k` be a commutative ring which contains the rational numbers. Let `s` and `t` be
`L∞`-algebroids over a commutative dg algebra `𝓐` over `k`, and let `𝓑` be a commutative dg algebra
of parameters over `k`, for example the polynomial forms on a simplex. A family of `L∞`-morphisms
from `s` to `t` with the parameters `𝓑` is an `L∞`-morphism `K` over `𝓑 ⊗ 𝓐` from `𝓑 ⊗ s` to
`𝓑 ⊗ t`. We evaluate `K` along two homomorphisms with values in an arbitrary commutative dg algebra
`𝓕`:

* a homomorphism `φ` from the Chevalley–Eilenberg algebra of `s` to `𝓕`,
* a homomorphism `α` from the algebra `𝓑` of parameters to `𝓕`.

The evaluation is a homomorphism from the Chevalley–Eilenberg algebra of `t` to `𝓕`.

**Geometric meaning.** Let `𝓕` be the algebra of differential forms on a manifold `N`. Then `φ`
describes a map from the tangent algebroid of `N` to `s`, and the pull-back of forms along a map
from `N` to the space of parameters is an example of `α`. The family `K` describes a map to `t` from
the product of `s` and the tangent algebroid of the space of parameters. The evaluation describes
the composition of the pair of the two maps on `N` with `K`.

**Constant families.** An `L∞`-morphism `F` from `s` to `t` gives the constant family
`HolFol.LInfHom.tensor` from `𝓑 ⊗ s` to `𝓑 ⊗ t`.

* `HolFol.ceFamily_tensor`: the pull-back of a cochain along the constant family of `F` is the
  constant family of its pull-back along `F`.

**The evaluation.** We assume that the comparison homomorphism `HolFol.ceTensor` from the tensor
product of `𝓑` and the Chevalley–Eilenberg algebra of `s` to the algebra of families of cochains is
bijective. By `HolFol.ceTensor_bijective_of_hasNegGenerators` this is true if `𝓑` is a projective
module over `k`, for example because `k` is a field, if `𝓐` and `𝓑` have no elements of negative
degree, and if `s` is generated over `𝓐` by elements of negative degree, finitely many in each
degree. If `𝓐` is a commutative algebra in degree zero, then the last condition is satisfied if `s`
is zero in all degrees `i ≥ 0` and finitely generated in each degree (`HolFol.ceTensor_bijective`).
For the evaluation of a composition `L ∘ K` we need the same assumption for `t`, except if `L` is a
constant family. For the change of parameters we need it for both algebras of parameters.

* `HolFol.ceExtend`: the extension of `α` and `φ` to the families of cochains on `s`. It is the only
  homomorphism which is `α` on the parameters and `φ` on the constant families
  (`HolFol.eq_ceExtend_iff`).
* `HolFol.ceEvalAlong`: the evaluation of `K` along `α` and `φ`. It is the composition of
  `HolFol.ceFamily K`, which sends a cochain on `t` to the family of its pull-backs along `K`, with
  the extension of `α` and `φ`.

We write `ev α φ K` for the evaluation. It has the following properties.

* `HolFol.ceEvalAlong_id`, `HolFol.ceEvalAlong_comp`: the evaluation of the identity is `φ`, and
  `ev α φ (L ∘ K) = ev α (ev α φ K) L`.
* `HolFol.ceEvalAlong_map`: the change of parameters along a homomorphism `ψ` satisfies
  `ev α φ (ψ K) = ev (α ∘ ψ) φ K`.
* `HolFol.comp_ceEvalAlong`: `χ ∘ ev α φ K = ev (χ ∘ α) (χ ∘ φ) K` for all homomorphisms `χ` on `𝓕`.
* `HolFol.ceEvalAlong_tensor`: the evaluation of the constant family of `F` is the composition of
  the pull-back of cochains along `F` with `φ`.
* `HolFol.ceEvalAlong_of_point`: if `α` is given by a point of the parameters, then the evaluation
  of `K` is the composition of the pull-back of cochains along the value of `K` at this point with
  `φ`.
* `HolFol.ceEvalAlong_toCE`, `HolFol.ceEvalAlong_ceFunctions`: `ev α φ K` and `φ` agree on
  functions.
* `HolFol.ceEvalAlong_comp_ceAug`: if `φ` is the composition of the augmentation with a homomorphism
  `θ` on `𝓐`, then `ev α φ K` is also the composition of the augmentation with `θ`.

**Mapping spaces.** Let `X`, `Y` and `Z` be objects of the simplicial category of `L∞`-algebroids
over a commutative algebra `A` over a field of characteristic zero. An `n`-simplex of the mapping
space from `X` to `Y` is a family of `L∞`-morphisms with the polynomial forms on `Δ ^ n` as
parameters. Let `X` be zero in all degrees `i ≥ 0` and finitely generated in each degree. The
theorems on the composition of two simplices and on the composition of a morphism to `Y` with a
simplex need the same conditions for `Y`. The theorems on the polynomial dictionary need them too,
and there the module of `Y` is also projective.

* `HolFol.LInfAlgebroidCat.evalSimplex`: the evaluation of an `n`-simplex `K` along `φ` and a
  homomorphism `α` from the polynomial forms on `Δ ^ n` to `𝓕`.
* `HolFol.LInfAlgebroidCat.evalSimplex_map`, `HolFol.LInfAlgebroidCat.comp_evalSimplex_of_comp_eq`:
  the simplicial operators.
* `HolFol.LInfAlgebroidCat.evalSimplex_id`, `HolFol.LInfAlgebroidCat.evalSimplex_comp`: the
  identities and the compositions of the simplicial category.
* `HolFol.LInfAlgebroidCat.evalSimplex_homEquiv'`,
  `HolFol.LInfAlgebroidCat.evalSimplex_map_homEquiv'`,
  `HolFol.LInfAlgebroidCat.evalSimplex_comp_formPullback_const`: the vertices and the simplices
  which are degenerate at a vertex.
* `HolFol.LInfAlgebroidCat.evalSimplex_eHomWhiskerLeft`,
  `HolFol.LInfAlgebroidCat.evalSimplex_eHomWhiskerRight`: the composition of a simplex with a
  morphism.
* `HolFol.LInfAlgebroidCat.evalSimplex_ceFunctions`,
  `HolFol.LInfAlgebroidCat.evalSimplex_comp_ceAug`: functions and the augmentation.
* `HolFol.LInfAlgebroidCat.evalSimplex_eq`: the evaluation in terms of the pointed homomorphism of
  dg algebras which belongs to `K` by the polynomial dictionary. If `K` is degenerate at a vertex
  `F`, then this homomorphism is `x ↦ 1 ⊗ F^* x`, where `F^*` is the pull-back of cochains along `F`
  (`HolFol.LInfAlgebroidCat.mapSSetIsoTensor_map_homEquiv'`).

**The simplicial integration functor.** In the paper on global `L∞`-algebroid resolutions, an
`m`-simplex of the integration of `X` over a manifold `U` is a map from the product of `U` and the
tangent algebroid of `Δ ^ m` to `X`. In terms of cochains it is a homomorphism `φ` from the
Chevalley–Eilenberg algebra of `X` to the algebra of the smooth forms along `Δ ^ m` on the product
of `U` and `Δ ^ m`. Let `π` be the inclusion of the polynomial forms on `Δ ^ m` into this algebra.
An `n`-simplex `K` of the mapping space from `X` to `Y` and a simplicial operator `τ : ⦋m⦌ ⟶ ⦋n⦌`
send `φ` to the evaluation `Θ K (φ, τ)` of `K` along `π ∘ τ^*` and `φ`. The following theorems
contain the formulas which are necessary for a simplicial functor. They hold for arbitrary
commutative dg algebras with homomorphisms `π`, and the algebra of smooth forms is not constructed
here.

* `HolFol.LInfAlgebroidCat.comp_evalSimplex_comp_formPullback`: the evaluation is compatible with
  the simplicial operators `f : ⦋m'⦌ ⟶ ⦋m⦌` on the integrations,
  `f^* (Θ K (φ, τ)) = Θ K (f^* φ, τ f)`.
* `HolFol.LInfAlgebroidCat.evalSimplex_comp_formPullback_map`: it is compatible with the simplicial
  operators `θ : ⦋n'⦌ ⟶ ⦋n⦌` on the mapping space, `Θ (θ^* K) (φ, τ) = Θ K (φ, θ τ)`.
* `HolFol.LInfAlgebroidCat.evalSimplex_id` and `HolFol.LInfAlgebroidCat.evalSimplex_comp` contain
  the formulas for the identities, `Θ id (φ, τ) = φ`, and for the compositions,
  `Θ (L ∘ K) (φ, τ) = Θ L (Θ K (φ, τ), τ)`.
* `HolFol.LInfAlgebroidCat.evalSimplex_comp_ceAug`: a map from `U` to the base gives degenerate
  simplices of the integrations of `X` and of `Y`, and the evaluation of each simplex `K` sends the
  first one to the second one.
-/

@[expose] public section

universe u

namespace HolFol

open DirectSum GSym TensorProduct CEAlg

/-! ### Pull-backs along constant families -/

section ConstantFamilies

variable {k A B W M : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] {𝓐 : Cdga k A} (𝓑 : Cdga k B) [AddCommGroup W] [Module k W] [Module A W]
  [IsScalarTower k A W] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  {𝓦 : DGModule 𝓐 W} {𝓜 : DGModule 𝓐 M} {s : LInfAlgebroid 𝓦.toGrModule}
  (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) {t : LInfAlgebroid 𝓜.toGrModule}
  (ht : ∀ x, t.q (ι 𝓜.gr x) = 𝓜.d x)

/-- **Pull-backs along a constant family.** The family of the pull-backs of a cochain `x` along the
constant family of `F` is the constant family of the pull-back of `x` along `F`. -/
theorem ceFamily_tensor (F : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid) :
    ceFamily (F.tensor 𝓑 hs ht) = (ceConst 𝓑 s hs).comp (cePull F) :=
  ceCdga_hom_ext fun n φ ↦ by
    refine (ceFamily_ofCochain _ φ).trans (Eq.trans ?_
      (congrArg (ceConst 𝓑 s hs).toAlgHom (cePull_ofCochain F φ)).symm)
    rw [ceConst_ofCochain]
    refine congrArg (ofCochain n) (Subtype.ext (eq_constFamily 𝓑
      ((F.tensor 𝓑 hs ht).comp_expo_mem_cochains (Subtype.property _)) fun c ↦ ?_).symm)
    exact (constFamily_incS φ _).symm.trans (congrArg _
      (LInfHom.expo_incS F.isHomog_F F.F_one (F.tensor_incS 𝓑 hs ht) c).symm)

end ConstantFamilies

/-! ### The extension of two homomorphisms to the families of cochains -/

section Extend

variable {k A B B' C C' W : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring B'] [Algebra k B'] [Ring C] [Algebra k C] [Ring C'] [Algebra k C'] {𝓐 : Cdga k A}
  {𝓑 : Cdga k B} {𝓑' : Cdga k B'} {𝓕 : Cdga k C} {𝓕' : Cdga k C'} [AddCommGroup W] [Module k W]
  [Module A W] [IsScalarTower k A W] {𝓦 : DGModule 𝓐 W} {s : LInfAlgebroid 𝓦.toGrModule}
  {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}

/-- Suppose that the comparison homomorphism is surjective. Then two homomorphisms on the families
of cochains on `s` are equal if they agree on the parameters and on the constant families. -/
theorem ceParam_ceConst_hom_ext (h : Function.Surjective (ceTensor 𝓑 s hs).toAlgHom)
    {χ χ' : CdgaHom (ceCdga (s.tensor 𝓑 hs)) 𝓕}
    (h₁ : χ.comp (ceParam 𝓑 s hs) = χ'.comp (ceParam 𝓑 s hs))
    (h₂ : χ.comp (ceConst 𝓑 s hs) = χ'.comp (ceConst 𝓑 s hs)) : χ = χ' :=
  (CdgaHom.cancel_right h).1 (by rw [comp_ceTensor_eq, comp_ceTensor_eq, h₁, h₂])

variable (h : Function.Bijective (ceTensor 𝓑 s hs).toAlgHom)
  (h' : Function.Bijective (ceTensor 𝓑' s hs).toAlgHom) (α : CdgaHom 𝓑 𝓕) (φ : CdgaHom (ceCdga s) 𝓕)

/-- **The extension of two homomorphisms to the families of cochains.** Let `α` be a homomorphism
from the parameters `𝓑` to `𝓕`, and let `φ` be a homomorphism from the cochains on `s` to `𝓕`. If
the comparison homomorphism is bijective, then the homomorphism `b ⊗ x ↦ α b * φ x` on the tensor
product gives a homomorphism from the cochains on `𝓑 ⊗ s` to `𝓕`. It is the only homomorphism which
is `α` on the parameters and `φ` on the constant families (`HolFol.eq_ceExtend_iff`). -/
noncomputable def ceExtend : CdgaHom (ceCdga (s.tensor 𝓑 hs)) 𝓕 :=
  (α.tensorLift φ).comp ((ceTensor 𝓑 s hs).inverse h)

/-- On the tensor product of `𝓑` and the cochains on `s`, the extension is `b ⊗ x ↦ α b * φ x`. -/
theorem ceExtend_comp_ceTensor : (ceExtend h α φ).comp (ceTensor 𝓑 s hs) = α.tensorLift φ := by
  rw [ceExtend, CdgaHom.comp_assoc, CdgaHom.inverse_comp]
  rfl

/-- The value of the extension on the product of a parameter `b` and the constant family of a
cochain `x` is `α b * φ x`. -/
theorem ceExtend_ceTensor_tm (b : B) (x : CEAlg 𝓦.toGrModule) :
    (ceExtend h α φ).toAlgHom ((ceTensor 𝓑 s hs).toAlgHom (tm 𝓑 (ceCdga s) b x)) =
      α.toAlgHom b * φ.toAlgHom x :=
  CdgaHom.congr_apply (ceExtend_comp_ceTensor h α φ) _

/-- The extension is `α` on the parameters. -/
theorem ceExtend_comp_ceParam : (ceExtend h α φ).comp (ceParam 𝓑 s hs) = α := by
  rw [← ceTensor_comp_inclB, ← CdgaHom.comp_assoc, ceExtend_comp_ceTensor,
    CdgaHom.tensorLift_comp_inclB]

/-- The extension is `φ` on the constant families. -/
theorem ceExtend_comp_ceConst : (ceExtend h α φ).comp (ceConst 𝓑 s hs) = φ := by
  rw [← ceTensor_comp_inclA, ← CdgaHom.comp_assoc, ceExtend_comp_ceTensor,
    CdgaHom.tensorLift_comp_inclA]

variable {h α φ} in
/-- **The characterization of the extension.** The extension of `α` and `φ` is the only homomorphism
from the cochains on `𝓑 ⊗ s` to `𝓕` which is `α` on the parameters and `φ` on the constant
families. -/
theorem eq_ceExtend_iff {χ : CdgaHom (ceCdga (s.tensor 𝓑 hs)) 𝓕} : χ = ceExtend h α φ ↔
    χ.comp (ceParam 𝓑 s hs) = α ∧ χ.comp (ceConst 𝓑 s hs) = φ := by
  refine ⟨?_, fun e ↦ ceParam_ceConst_hom_ext h.2 (e.1.trans (ceExtend_comp_ceParam h α φ).symm)
    (e.2.trans (ceExtend_comp_ceConst h α φ).symm)⟩
  rintro rfl
  exact ⟨ceExtend_comp_ceParam h α φ, ceExtend_comp_ceConst h α φ⟩

/-- **Naturality in the parameters.** The composition of the change of parameters along a
homomorphism `ψ` from `𝓑'` to `𝓑` with the extension of `α` and `φ` is the extension of `α ∘ ψ` and
`φ`. -/
theorem ceExtend_comp_ceParamMap (ψ : CdgaHom 𝓑' 𝓑) :
    (ceExtend h α φ).comp (ceParamMap s hs ψ) = ceExtend h' (α.comp ψ) φ :=
  eq_ceExtend_iff.2 ⟨by
    rw [CdgaHom.comp_assoc, ceParamMap_comp_ceParam, ← CdgaHom.comp_assoc, ceExtend_comp_ceParam],
    by rw [CdgaHom.comp_assoc, ceParamMap_comp_ceConst, ceExtend_comp_ceConst]⟩

/-- **Naturality in the target.** The composition of the extension of `α` and `φ` with a
homomorphism `χ` from `𝓕` to `𝓕'` is the extension of `χ ∘ α` and `χ ∘ φ`. -/
theorem comp_ceExtend (χ : CdgaHom 𝓕 𝓕') :
    χ.comp (ceExtend h α φ) = ceExtend h (χ.comp α) (χ.comp φ) :=
  eq_ceExtend_iff.2 ⟨by rw [CdgaHom.comp_assoc, ceExtend_comp_ceParam],
    by rw [CdgaHom.comp_assoc, ceExtend_comp_ceConst]⟩

/-- Let `α` be the composition of a point `ε : 𝓑 → k` of the parameters with the unit `k → 𝓕`. Then
the value of the extension on a family of cochains is the value of `φ` on the member of the family
at `ε`. -/
theorem ceExtend_of_point (ε : 𝓑.Point) (hα : ∀ b, α.toAlgHom b = algebraMap k C (ε.toAlgHom b)) :
    ceExtend h α φ = φ.comp (ceEval s hs ε) := by
  have h₁ : (φ.comp (ceEval s hs ε)).comp (ceParam 𝓑 s hs) = α := CdgaHom.ext fun b ↦
    (congrArg φ.toAlgHom (ceEval_ceParam s hs ε b)).trans
      ((φ.toAlgHom.commutes _).trans (hα b).symm)
  have h₂ : (φ.comp (ceEval s hs ε)).comp (ceConst 𝓑 s hs) = φ := CdgaHom.ext fun x ↦
    congrArg φ.toAlgHom (ceEval_ceConst s hs ε x)
  exact (eq_ceExtend_iff.2 ⟨h₁, h₂⟩).symm

/-- If `φ` is the composition of the augmentation of the cochains on `s` with a homomorphism `θ` on
`𝓐`, then the extension of `α` and `φ` is the composition of the augmentation of the cochains on
`𝓑 ⊗ s` with the homomorphism `b ⊗ a ↦ α b * θ a`. -/
theorem ceExtend_comp_ceAug (θ : CdgaHom 𝓐 𝓕) : ceExtend h α (θ.comp (ceAug s)) =
    (α.tensorLift θ).comp (ceAug (s.tensor 𝓑 hs)) :=
  (eq_ceExtend_iff.2 ⟨by
    rw [CdgaHom.comp_assoc, ceAug_comp_ceParam, CdgaHom.tensorLift_comp_inclB],
    by rw [CdgaHom.comp_assoc, ceAug_comp_ceConst, ← CdgaHom.comp_assoc,
      CdgaHom.tensorLift_comp_inclA]⟩).symm

end Extend

/-! ### The evaluation of a family of `L∞`-morphisms -/

section Evaluate

variable {k A B B' C C' W M P : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] [Ring B'] [Algebra k B'] [Ring C] [Algebra k C] [Ring C'] [Algebra k C']
  {𝓐 : Cdga k A} {𝓑 : Cdga k B} {𝓑' : Cdga k B'} {𝓕 : Cdga k C} {𝓕' : Cdga k C'}
  [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W] [AddCommGroup M] [Module k M]
  [Module A M] [IsScalarTower k A M] [AddCommGroup P] [Module k P] [Module A P]
  [IsScalarTower k A P] {𝓦 : DGModule 𝓐 W} {𝓜 : DGModule 𝓐 M} {𝓟 : DGModule 𝓐 P}
  {s : LInfAlgebroid 𝓦.toGrModule} {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}
  {t : LInfAlgebroid 𝓜.toGrModule} {ht : ∀ x, t.q (ι 𝓜.gr x) = 𝓜.d x}
  {p : LInfAlgebroid 𝓟.toGrModule} {hp : ∀ x, p.q (ι 𝓟.gr x) = 𝓟.d x}
  (h : Function.Bijective (ceTensor 𝓑 s hs).toAlgHom)
  (h' : Function.Bijective (ceTensor 𝓑' s hs).toAlgHom)
  (ht' : Function.Bijective (ceTensor 𝓑 t ht).toAlgHom) (α : CdgaHom 𝓑 𝓕)
  (φ : CdgaHom (ceCdga s) 𝓕)

/-- **The evaluation of a family of `L∞`-morphisms.** Let `K` be a family of `L∞`-morphisms from `s`
to `t` with the parameters `𝓑`, let `α` be a homomorphism from `𝓑` to `𝓕`, and let `φ` be a
homomorphism from the cochains on `s` to `𝓕`. The evaluation of `K` along `α` and `φ` is the
homomorphism from the cochains on `t` to `𝓕` which sends a cochain to the value of the extension of
`α` and `φ` on the family of its pull-backs along `K`. -/
noncomputable def ceEvalAlong
    (K : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid) :
    CdgaHom (ceCdga t) 𝓕 :=
  (ceExtend h α φ).comp (ceFamily K)

variable (K : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid)

/-- The value of the evaluation on a cochain `x` on `t`. Let the family of the pull-backs of `x`
along `K` be the image of the element `z` of the tensor product of `𝓑` and the cochains on `s`. Then
the value is the image of `z` under the homomorphism `b ⊗ y ↦ α b * φ y`. -/
theorem ceEvalAlong_apply {x : CEAlg 𝓜.toGrModule} {z : TAlg 𝓑 (ceCdga s)}
    (hz : (ceTensor 𝓑 s hs).toAlgHom z = (ceFamily K).toAlgHom x) :
    (ceEvalAlong h α φ K).toAlgHom x = (α.tensorLift φ).toAlgHom z :=
  (congrArg (ceExtend h α φ).toAlgHom hz).symm.trans
    (CdgaHom.congr_apply (ceExtend_comp_ceTensor h α φ) z)

/-- If the pull-backs of the cochains on `t` along `K` are given by a homomorphism `H` to the tensor
product of `𝓑` and the cochains on `s`, then the evaluation of `K` is the composition of `H` with
the homomorphism `b ⊗ y ↦ α b * φ y`. -/
theorem ceEvalAlong_eq_of_ceTensor_comp {H : CdgaHom (ceCdga t) (𝓑.tensor (ceCdga s))}
    (hH : (ceTensor 𝓑 s hs).comp H = ceFamily K) :
    ceEvalAlong h α φ K = (α.tensorLift φ).comp H := by
  rw [ceEvalAlong, ← hH, ← CdgaHom.comp_assoc, ceExtend_comp_ceTensor]

/-- **The extension and the pull-back along a family.** The composition of the pull-back of cochains
along `K` with the extension of `α` and `φ` is the extension of `α` and the evaluation of `K`. -/
theorem ceExtend_comp_cePull :
    (ceExtend h α φ).comp (cePull K) = ceExtend ht' α (ceEvalAlong h α φ K) :=
  eq_ceExtend_iff.2 ⟨by
    rw [CdgaHom.comp_assoc, cePull_comp_ceParam, ceExtend_comp_ceParam], rfl⟩

/-- **The identity.** The evaluation of the identity along `α` and `φ` is `φ`. -/
theorem ceEvalAlong_id :
    ceEvalAlong h α φ (LInfHom.id (s.tensor 𝓑 hs).toPreLInfAlgebroid) = φ := by
  rw [ceEvalAlong, ceFamily, cePull_id]
  exact ceExtend_comp_ceConst h α φ

/-- **Compositions.** The evaluation of the composition of two families `K` and `L` along `α` and
`φ` is the evaluation of `L` along `α` and the evaluation of `K`. -/
theorem ceEvalAlong_comp
    (L : LInfHom (t.tensor 𝓑 ht).toPreLInfAlgebroid (p.tensor 𝓑 hp).toPreLInfAlgebroid) :
    ceEvalAlong h α φ (L.comp K) = ceEvalAlong ht' α (ceEvalAlong h α φ K) L := by
  rw [ceEvalAlong, ceFamily_comp, ← CdgaHom.comp_assoc, ceExtend_comp_cePull h ht']
  rfl

/-- **Change of parameters.** Let `ψ` be a homomorphism from `𝓑'` to `𝓑`, and let `K` be a family
with the parameters `𝓑'`. The evaluation of the image of `K` under `ψ` along `α` and `φ` is the
evaluation of `K` along `α ∘ ψ` and `φ`. -/
theorem ceEvalAlong_map (ψ : CdgaHom 𝓑' 𝓑)
    (K : LInfHom (s.tensor 𝓑' hs).toPreLInfAlgebroid (t.tensor 𝓑' ht).toPreLInfAlgebroid) :
    ceEvalAlong h α φ (K.map ψ) = ceEvalAlong h' (α.comp ψ) φ K := by
  rw [ceEvalAlong, ceFamily_map, ← CdgaHom.comp_assoc, ceExtend_comp_ceParamMap h h']
  rfl

/-- **Naturality in the target.** The composition of the evaluation of `K` along `α` and `φ` with a
homomorphism `χ` from `𝓕` to `𝓕'` is the evaluation of `K` along `χ ∘ α` and `χ ∘ φ`. -/
theorem comp_ceEvalAlong (χ : CdgaHom 𝓕 𝓕') :
    χ.comp (ceEvalAlong h α φ K) = ceEvalAlong h (χ.comp α) (χ.comp φ) K := by
  rw [ceEvalAlong, ← CdgaHom.comp_assoc, comp_ceExtend]
  rfl

/-- **Constant families.** The evaluation of the constant family of an `L∞`-morphism `F` from `s` to
`t` along `α` and `φ` is the composition of the pull-back of cochains along `F` with `φ`. -/
theorem ceEvalAlong_tensor (F : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid) :
    ceEvalAlong h α φ (F.tensor 𝓑 hs ht) = φ.comp (cePull F) := by
  rw [ceEvalAlong, ceFamily_tensor, ← CdgaHom.comp_assoc, ceExtend_comp_ceConst]

/-- The evaluation of the composition of a family `K` with the constant family of an `L∞`-morphism
`G` from `t` to `p` is the composition of the pull-back of cochains along `G` with the evaluation of
`K`. -/
theorem ceEvalAlong_tensor_comp (G : LInfHom t.toPreLInfAlgebroid p.toPreLInfAlgebroid) :
    ceEvalAlong h α φ ((G.tensor 𝓑 ht hp).comp K) = (ceEvalAlong h α φ K).comp (cePull G) := by
  rw [ceEvalAlong, ceFamily_comp, ceFamily_tensor]
  rfl

/-- The evaluation along `α` and `φ` of the composition of the constant family of an `L∞`-morphism
`F` from `s` to `t` with a family `L` is the evaluation of `L` along `α` and the composition of the
pull-back of cochains along `F` with `φ`. -/
theorem ceEvalAlong_comp_tensor (F : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid)
    (L : LInfHom (t.tensor 𝓑 ht).toPreLInfAlgebroid (p.tensor 𝓑 hp).toPreLInfAlgebroid) :
    ceEvalAlong h α φ (L.comp (F.tensor 𝓑 hs ht)) = ceEvalAlong ht' α (φ.comp (cePull F)) L := by
  rw [ceEvalAlong_comp h ht', ceEvalAlong_tensor]

/-- **Points of the parameters.** Let `α` be the composition of a point `ε : 𝓑 → k` of the
parameters with the unit `k → 𝓕`. Then the evaluation of `K` along `α` and `φ` is the composition of
the pull-back of cochains along the value of `K` at `ε` with `φ`. -/
theorem ceEvalAlong_of_point (ε : 𝓑.Point)
    (hα : ∀ b, α.toAlgHom b = algebraMap k C (ε.toAlgHom b)) :
    ceEvalAlong h α φ K = φ.comp (cePull (K.eval ε)) := by
  rw [ceEvalAlong, ceExtend_of_point h α φ ε hα, CdgaHom.comp_assoc, ceEval_comp_ceFamily]

/-- **Functions.** The evaluation of `K` along `α` and `φ` agrees with `φ` on functions. Here `f₀`
is an algebra of functions in `𝓐`, for example the algebra `A` if `𝓐` is the algebra `A` in degree
zero (`HolFol.ceEvalAlong_ceFunctions`). -/
theorem ceEvalAlong_toCE {A₀ : Type*} [CommRing A₀] [Algebra k A₀] (f₀ : 𝓐.Functions A₀) (a : A₀) :
    (ceEvalAlong h α φ K).toAlgHom ((f₀.toCE t).toAlgHom a) =
      φ.toAlgHom ((f₀.toCE s).toAlgHom a) :=
  (congrArg (ceExtend h α φ).toAlgHom ((ceFamily_isOver K f₀ a).trans
    (ceConst_isOver s hs f₀ a).symm)).trans
      (CdgaHom.congr_apply (ceExtend_comp_ceConst h α φ) _)

/-- **The augmentation.** Let `φ` be the composition of the augmentation of the cochains on `s` with
a homomorphism `θ` on `𝓐`. Then the evaluation of every family is the composition of the
augmentation of the cochains on `t` with `θ`. The reason is that the families of pull-backs of
cochains are pointed (`HolFol.isPointedFamily_ceFamily`). -/
theorem ceEvalAlong_comp_ceAug (θ : CdgaHom 𝓐 𝓕) :
    ceEvalAlong h α (θ.comp (ceAug s)) K = θ.comp (ceAug t) := by
  have e : (ceAug (s.tensor 𝓑 hs)).comp (ceFamily K) = (inclA 𝓑 𝓐).comp (ceAug t) :=
    isPointedFamily_ceFamily K
  rw [ceEvalAlong, ceExtend_comp_ceAug, CdgaHom.comp_assoc, e, ← CdgaHom.comp_assoc,
    CdgaHom.tensorLift_comp_inclA]

end Evaluate

section Functions

variable {k A B C W M : Type*} [CommRing k] [Algebra ℚ k] [CommRing A] [Algebra k A] [Ring B]
  [Algebra k B] [Ring C] [Algebra k C] {𝓑 : Cdga k B} {𝓕 : Cdga k C} [AddCommGroup W] [Module k W]
  [Module A W] [IsScalarTower k A W] [AddCommGroup M] [Module k M] [Module A M]
  [IsScalarTower k A M] {𝓦 : DGModule (Cdga.ofComm k A) W} {𝓜 : DGModule (Cdga.ofComm k A) M}
  {s : LInfAlgebroid 𝓦.toGrModule} {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}
  {t : LInfAlgebroid 𝓜.toGrModule} {ht : ∀ x, t.q (ι 𝓜.gr x) = 𝓜.d x}

/-- **Functions.** For `L∞`-algebroids over a commutative algebra `A`, the evaluation of `K` along
`α` and `φ` agrees with `φ` on the elements of `A`. -/
theorem ceEvalAlong_ceFunctions (h : Function.Bijective (ceTensor 𝓑 s hs).toAlgHom)
    (α : CdgaHom 𝓑 𝓕) (φ : CdgaHom (ceCdga s) 𝓕)
    (K : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid) (a : A) :
    (ceEvalAlong h α φ K).toAlgHom ((ceFunctions t).toAlgHom a) =
      φ.toAlgHom ((ceFunctions s).toAlgHom a) :=
  ceEvalAlong_toCE h α φ K (Cdga.Functions.ofComm k A) a

end Functions

/-! ### The evaluation of the simplices of a mapping space -/

namespace LInfAlgebroidCat

open CategoryTheory SimplicialCategory Simplicial Opposite MonoidalCategory

section Vertices

variable {k A : Type u} [Field k] [CharZero k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
  {X Y Z : LInfAlgebroidCat 𝓐} {n : ℕ}

/-- **The simplices which are degenerate at a vertex.** The degenerate `n`-simplex of the mapping
space at the vertex `F` is the constant family of `F` with the polynomial forms on `Δ ^ n` as
parameters. -/
theorem map_homEquiv' (F : X ⟶ Y) (f : ⦋n⦌ ⟶ ⦋0⦌) :
    (sHom X Y).map f.op (homEquiv' X Y F) =
      LInfHom.tensor (formCdga k n) X.str_ι Y.str_ι F := by
  rw [homEquiv'_eq, LInfHom.baseEquiv_eq_tensor]
  exact LInfHom.tensor_map (formCdga k 0) X.str_ι Y.str_ι F (formPullback k f)

/-- **The vertices of a simplex.** The vertex `i` of an `n`-simplex `K` of the mapping space is the
value of `K` at the vertex `i` of `Δ ^ n`. -/
theorem homEquiv'_eval (K : (sHom X Y) _⦋n⦌) (i : Fin (n + 1)) :
    homEquiv' X Y (LInfHom.eval (hs := X.str_ι) (hs' := Y.str_ι) (formVertex k n i) K) =
      (sHom X Y).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op K := by
  rw [homEquiv'_eq]
  refine ((LInfHom.eq_baseEquiv_iff (bijective_algebraMap_form_zero k) (formPoint k)).2 ?_).symm
  exact LInfHom.eval_map (formPoint k) (formPullback k (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) K

/-- The map from the point to the mapping space which belongs to a morphism `F`. Its value in degree
`n` is the constant family of `F`. -/
theorem eHomEquiv_app (F : X ⟶ Y) (x : (𝟙_ SSet.{u}) _⦋n⦌) :
    (eHomEquiv SSet.{u} F).app (op ⦋n⦌) x =
      LInfHom.tensor (formCdga k n) X.str_ι Y.str_ι F := by
  rw [← map_homEquiv' F (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0), homEquiv'_eq]
  rfl

/-- The composition of an `n`-simplex `K` of the mapping space with a morphism `G : Y ⟶ Z` is the
composition of `K` with the constant family of `G`. -/
theorem eHomWhiskerLeft_app (G : Y ⟶ Z) (K : (sHom X Y) _⦋n⦌) :
    (eHomWhiskerLeft SSet.{u} X G).app (op ⦋n⦌) K =
      LInfHom.comp (LInfHom.tensor (formCdga k n) Y.str_ι Z.str_ι G) K :=
  congrArg (fun L ↦ LInfHom.comp L K) (eHomEquiv_app G PUnit.unit)

/-- The composition of a morphism `F : X ⟶ Y` with an `n`-simplex `L` of the mapping space is the
composition of the constant family of `F` with `L`. -/
theorem eHomWhiskerRight_app (F : X ⟶ Y) (L : (sHom Y Z) _⦋n⦌) :
    (eHomWhiskerRight SSet.{u} F Z).app (op ⦋n⦌) L =
      LInfHom.comp L (LInfHom.tensor (formCdga k n) X.str_ι Y.str_ι F) :=
  congrArg (fun K ↦ LInfHom.comp L K) (eHomEquiv_app F PUnit.unit)

end Vertices

variable {k A : Type u} {C C' : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] [Ring C]
  [Algebra k C] [Ring C'] [Algebra k C'] {𝓕 : Cdga k C} {𝓕' : Cdga k C'}
  {X Y Z : LInfAlgebroidCat (Cdga.ofComm k A)} (hX : X.IsConnective) (hX' : X.IsDegreewiseFinite)
  {m m' n n' : ℕ}

/-- **The evaluation of a simplex of a mapping space.** Let `X` be zero in all degrees `i ≥ 0` and
finitely generated in each degree, and let `K` be an `n`-simplex of the mapping space from `X` to
`Y`. This is a family of `L∞`-morphisms from `X` to `Y` with the polynomial forms on `Δ ^ n` as
parameters. Its evaluation along a homomorphism `α` from the polynomial forms on `Δ ^ n` to `𝓕` and
a homomorphism `φ` from the Chevalley–Eilenberg algebra of `X` to `𝓕` is a homomorphism from the
Chevalley–Eilenberg algebra of `Y` to `𝓕`. -/
noncomputable def evalSimplex (α : CdgaHom (formCdga k n) 𝓕) (φ : CdgaHom (ceCdga X.str) 𝓕)
    (K : (sHom X Y) _⦋n⦌) : CdgaHom (ceCdga Y.str) 𝓕 :=
  ceEvalAlong (hs := X.str_ι) (ht := Y.str_ι)
    (ceTensor_bijective_formCdga n X.str X.str_ι hX hX') α φ K

variable (α : CdgaHom (formCdga k n) 𝓕) (φ : CdgaHom (ceCdga X.str) 𝓕) (K : (sHom X Y) _⦋n⦌)

/-- **Simplicial operators.** For a simplicial operator `f : ⦋m⦌ ⟶ ⦋n⦌`, the evaluation of the
`m`-simplex `f^* K` along `α` and `φ` is the evaluation of `K` along `α ∘ f^*` and `φ`, where `f^*`
is the pull-back of polynomial forms from `Δ ^ n` to `Δ ^ m`. -/
theorem evalSimplex_map (f : ⦋m⦌ ⟶ ⦋n⦌) (α : CdgaHom (formCdga k m) 𝓕) :
    evalSimplex hX hX' α φ ((sHom X Y).map f.op K) =
      evalSimplex hX hX' (α.comp (formPullback k f)) φ K :=
  ceEvalAlong_map _ _ α φ (formPullback k f) K

/-- **Naturality in the target.** The composition of the evaluation of `K` along `α` and `φ` with a
homomorphism `χ` from `𝓕` to `𝓕'` is the evaluation of `K` along `χ ∘ α` and `χ ∘ φ`. -/
theorem comp_evalSimplex (χ : CdgaHom 𝓕 𝓕') :
    χ.comp (evalSimplex hX hX' α φ K) = evalSimplex hX hX' (χ.comp α) (χ.comp φ) K :=
  comp_ceEvalAlong _ α φ K χ

/-- **The evaluation is simplicial.** Let `f : ⦋m⦌ ⟶ ⦋n⦌` be a simplicial operator, and let `χ` be a
homomorphism from `𝓕` to `𝓕'` which is compatible with the pull-back `f^*` of polynomial forms, that
is, `χ ∘ α = α' ∘ f^*` for the homomorphisms `α` and `α'` from the polynomial forms on `Δ ^ n` and
`Δ ^ m` to `𝓕` and `𝓕'`. Then the composition of the evaluation of `K` along `α` and `φ` with `χ` is
the evaluation of the `m`-simplex `f^* K` along `α'` and `χ ∘ φ`. For example, `𝓕` and `𝓕'` can be
the algebras in the degrees `n` and `m` of a simplicial dg algebra over the polynomial forms. -/
theorem comp_evalSimplex_of_comp_eq {f : ⦋m⦌ ⟶ ⦋n⦌} {χ : CdgaHom 𝓕 𝓕'}
    {α' : CdgaHom (formCdga k m) 𝓕'} (h : χ.comp α = α'.comp (formPullback k f)) :
    χ.comp (evalSimplex hX hX' α φ K) =
      evalSimplex hX hX' α' (χ.comp φ) ((sHom X Y).map f.op K) := by
  rw [comp_evalSimplex, evalSimplex_map, h]

/-- **The evaluation along simplicial operators, naturality in the mapping space.** Let `π` be a
homomorphism from the polynomial forms on `Δ ^ m` to `𝓕`. For a simplicial operator `τ : ⦋m⦌ ⟶ ⦋n'⦌`
we evaluate `n'`-simplices along `π ∘ τ^*` and `φ`. Let `θ : ⦋n'⦌ ⟶ ⦋n⦌` be another simplicial
operator. Then the evaluation of the `n'`-simplex `θ^* K` with `τ` is the evaluation of the
`n`-simplex `K` with the composition of `τ` and `θ`. In the notation of the paper this is the
formula `Θ (θ^* K) (φ, τ) = Θ K (φ, θ τ)`. -/
theorem evalSimplex_comp_formPullback_map (π : CdgaHom (formCdga k m) 𝓕) (θ : ⦋n'⦌ ⟶ ⦋n⦌)
    (τ : ⦋m⦌ ⟶ ⦋n'⦌) :
    evalSimplex hX hX' (π.comp (formPullback k τ)) φ ((sHom X Y).map θ.op K) =
      evalSimplex hX hX' (π.comp (formPullback k (τ ≫ θ))) φ K := by
  rw [evalSimplex_map, formPullback_comp]
  rfl

/-- **The evaluation along simplicial operators, naturality in the target.** Let `π` and `π'` be
homomorphisms from the polynomial forms on `Δ ^ m` and `Δ ^ m'` to `𝓕` and `𝓕'`, and let `χ` be a
homomorphism from `𝓕` to `𝓕'` which is compatible with the pull-back of polynomial forms along a
simplicial operator `f : ⦋m'⦌ ⟶ ⦋m⦌`, that is, `χ ∘ π = π' ∘ f^*`. Let `τ : ⦋m⦌ ⟶ ⦋n⦌` be a
simplicial operator. Then the composition of the evaluation of `K` along `π ∘ τ^*` and `φ` with `χ`
is the evaluation of `K` along `π' ∘ (τ f)^*` and `χ ∘ φ`, where `τ f` is the composition of `f` and
`τ`. In the notation of the paper this is the formula `f^* (Θ K (φ, τ)) = Θ K (f^* φ, τ f)`. -/
theorem comp_evalSimplex_comp_formPullback {π : CdgaHom (formCdga k m) 𝓕}
    {π' : CdgaHom (formCdga k m') 𝓕'} {χ : CdgaHom 𝓕 𝓕'} {f : ⦋m'⦌ ⟶ ⦋m⦌}
    (h : χ.comp π = π'.comp (formPullback k f)) (τ : ⦋m⦌ ⟶ ⦋n⦌) :
    χ.comp (evalSimplex hX hX' (π.comp (formPullback k τ)) φ K) =
      evalSimplex hX hX' (π'.comp (formPullback k (f ≫ τ))) (χ.comp φ) K := by
  rw [comp_evalSimplex, formPullback_comp, ← CdgaHom.comp_assoc, h]
  rfl

/-- **Identities.** The evaluation of the `n`-simplex of the mapping space from `X` to `X` which
belongs to the identity of `X` is `φ`. -/
theorem evalSimplex_id (x : (𝟙_ SSet.{u}) _⦋n⦌) :
    evalSimplex hX hX' α φ ((eId SSet.{u} X).app (op ⦋n⦌) x) = φ :=
  ceEvalAlong_id _ α φ

/-- **Compositions.** Let `Y` also be zero in all degrees `i ≥ 0` and finitely generated in each
degree. The evaluation of the composition of an `n`-simplex `K` of the mapping space from `X` to `Y`
and an `n`-simplex `L` of the mapping space from `Y` to `Z` along `α` and `φ` is the evaluation of
`L` along `α` and the evaluation of `K`. -/
theorem evalSimplex_comp (hY : Y.IsConnective) (hY' : Y.IsDegreewiseFinite)
    (L : (sHom Y Z) _⦋n⦌) :
    evalSimplex hX hX' α φ ((sHomComp X Y Z).app (op ⦋n⦌) (K, L)) =
      evalSimplex hY hY' α (evalSimplex hX hX' α φ K) L :=
  ceEvalAlong_comp _ _ α φ K L

/-- **Vertices.** The evaluation of the vertex `F` of the mapping space is the composition of the
pull-back of cochains along `F` with `φ`. -/
theorem evalSimplex_homEquiv' (F : X ⟶ Y) (α : CdgaHom (formCdga k 0) 𝓕) :
    evalSimplex hX hX' α φ (homEquiv' X Y F) = φ.comp (cePull F) := by
  rw [homEquiv'_eq, LInfHom.baseEquiv_eq_tensor]
  exact ceEvalAlong_tensor _ α φ F

/-- **The simplices which are degenerate at a vertex.** The evaluation of the degenerate `n`-simplex
at the vertex `F` is the composition of the pull-back of cochains along `F` with `φ`. -/
theorem evalSimplex_map_homEquiv' (f : ⦋n⦌ ⟶ ⦋0⦌) (F : X ⟶ Y) :
    evalSimplex hX hX' α φ ((sHom X Y).map f.op (homEquiv' X Y F)) = φ.comp (cePull F) := by
  rw [map_homEquiv']
  exact ceEvalAlong_tensor _ α φ F

/-- **The constant map to a vertex.** Let `α` be a homomorphism from the polynomial forms on
`Δ ^ m` to `𝓕`, and let `c` be the constant map from `Δ ^ m` to the vertex `i` of `Δ ^ n`. The
evaluation of `K` along `α ∘ c^*` and `φ` is the composition of the pull-back of cochains along the
vertex `i` of `K` with `φ` (see `HolFol.LInfAlgebroidCat.homEquiv'_eval`). -/
theorem evalSimplex_comp_formPullback_const (i : Fin (n + 1)) (α : CdgaHom (formCdga k m) 𝓕) :
    evalSimplex hX hX' (α.comp (formPullback k (SimplexCategory.const ⦋m⦌ ⦋n⦌ i))) φ K =
      φ.comp (cePull (LInfHom.eval (hs := X.str_ι) (hs' := Y.str_ι) (formVertex k n i) K)) :=
  ceEvalAlong_of_point _ _ φ K (formVertex k n i) fun b ↦
    (congrArg α.toAlgHom (formMap_const k m n i b)).trans (α.toAlgHom.commutes _)

/-- **The composition with a morphism.** The evaluation of the composition of an `n`-simplex `K` of
the mapping space from `X` to `Y` with a morphism `G : Y ⟶ Z` is the composition of the pull-back of
cochains along `G` with the evaluation of `K`. -/
theorem evalSimplex_eHomWhiskerLeft (G : Y ⟶ Z) :
    evalSimplex hX hX' α φ ((eHomWhiskerLeft SSet.{u} X G).app (op ⦋n⦌) K) =
      (evalSimplex hX hX' α φ K).comp (cePull G) := by
  rw [eHomWhiskerLeft_app]
  exact ceEvalAlong_tensor_comp _ α φ K G

/-- **The composition with a morphism.** Let `Y` also be zero in all degrees `i ≥ 0` and finitely
generated in each degree. The evaluation along `α` and `φ` of the composition of a morphism
`F : X ⟶ Y` with an `n`-simplex `L` of the mapping space from `Y` to `Z` is the evaluation of `L`
along `α` and the composition of the pull-back of cochains along `F` with `φ`. -/
theorem evalSimplex_eHomWhiskerRight (hY : Y.IsConnective) (hY' : Y.IsDegreewiseFinite)
    (F : X ⟶ Y) (L : (sHom Y Z) _⦋n⦌) :
    evalSimplex hX hX' α φ ((eHomWhiskerRight SSet.{u} F Z).app (op ⦋n⦌) L) =
      evalSimplex hY hY' α (φ.comp (cePull F)) L := by
  rw [eHomWhiskerRight_app]
  exact ceEvalAlong_comp_tensor _ _ α φ F L

/-- **Functions.** The evaluation of `K` along `α` and `φ` agrees with `φ` on the elements of
`A`. -/
theorem evalSimplex_ceFunctions (a : A) :
    (evalSimplex hX hX' α φ K).toAlgHom ((ceFunctions Y.str).toAlgHom a) =
      φ.toAlgHom ((ceFunctions X.str).toAlgHom a) :=
  ceEvalAlong_ceFunctions _ α φ K a

/-- **The augmentation.** Let `φ` be the composition of the augmentation of the Chevalley–Eilenberg
algebra of `X` with a homomorphism `θ` on `A`. Then the evaluation of every simplex is the
composition of the augmentation of the Chevalley–Eilenberg algebra of `Y` with `θ`. -/
theorem evalSimplex_comp_ceAug (θ : CdgaHom (Cdga.ofComm k A) 𝓕) :
    evalSimplex hX hX' α (θ.comp (ceAug X.str)) K = θ.comp (ceAug Y.str) :=
  ceEvalAlong_comp_ceAug _ α K θ

/-- **The evaluation in terms of the polynomial dictionary.** Let `Y` be projective, zero in all
degrees `i ≥ 0` and finitely generated in each degree. Let `H` be the homomorphism of dg algebras
from the Chevalley–Eilenberg algebra of `Y` to the tensor product of the polynomial forms on `Δ ^ n`
and the Chevalley–Eilenberg algebra of `X` which belongs to the `n`-simplex `K`
(`HolFol.LInfAlgebroidCat.mapSSetIsoTensor`). Then the evaluation of `K` along `α` and `φ` is the
composition of `H` with the homomorphism `b ⊗ x ↦ α b * φ x`. -/
theorem evalSimplex_eq [Module.Projective A Y.carrier] (hY : Y.IsConnective)
    (hY' : Y.IsDegreewiseFinite) :
    evalSimplex hX hX' α φ K = (α.tensorLift φ).comp
      (Subtype.val ((mapSSetIsoTensor hX hX' hY hY').hom.app (op ⦋n⦌) K)) :=
  ceEvalAlong_eq_of_ceTensor_comp _ α φ K
    (ceTensor_comp_mapSSetIsoTensor hX hX' hY hY' (op ⦋n⦌) K)

/-- **The polynomial dictionary on degenerate simplices.** Let `X` and `Y` be zero in all degrees
`i ≥ 0` and finitely generated in each degree, and let `Y` be projective. The homomorphism of dg
algebras which belongs to the degenerate `n`-simplex at the vertex `F` of the mapping space from `X`
to `Y` (`HolFol.LInfAlgebroidCat.mapSSetIsoTensor`) is the composition of the pull-back of cochains
along `F` with the inclusion `x ↦ 1 ⊗ x`. -/
theorem mapSSetIsoTensor_map_homEquiv' [Module.Projective A Y.carrier] (hY : Y.IsConnective)
    (hY' : Y.IsDegreewiseFinite) (F : X ⟶ Y) (f : ⦋n⦌ ⟶ ⦋0⦌) :
    Subtype.val ((mapSSetIsoTensor hX hX' hY hY').hom.app (op ⦋n⦌)
      ((sHom X Y).map f.op (homEquiv' X Y F))) =
    (inclA (formCdga k n) (ceCdga X.str)).comp (cePull F) := by
  refine (CdgaHom.cancel_left (ceTensor_injective (formCdga k n) X.str X.str_ι)).1 ?_
  refine (ceTensor_comp_mapSSetIsoTensor hX hX' hY hY' (op ⦋n⦌) _).trans ?_
  rw [map_homEquiv', ← CdgaHom.comp_assoc, ceTensor_comp_inclA]
  exact ceFamily_tensor _ _ _ F

end LInfAlgebroidCat

end HolFol
