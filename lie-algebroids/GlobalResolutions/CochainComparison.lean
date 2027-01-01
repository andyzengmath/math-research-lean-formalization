module

public import GlobalResolutions.CochainBrackets
public import GlobalResolutions.CochainFields
public import GlobalResolutions.CochainIntegration
public import GlobalResolutions.CochainSplit
public import GlobalResolutions.GeometricResolutions
import GlobalResolutions.FieldSimplexValues

/-!
# The comparison of the two models of full smooth integration

Let `E` be an `L∞`-algebroid over a manifold `M`. There are two models of its full smooth
integration `Int(E)_n(U) = Map_NQ(U × T[1]Δ^n, E[1])`:

* `integration X`, where `X` is the `L∞`-algebroid on the module of sections. A simplex is a base
  map together with a homomorphism from the algebra of the multilinear cochains to the forms along
  the simplex. This model is a functor in `X`.
* `Kernel.CE.FieldSimplex.simplicialPresheaf I M G Q`, where `G i` is the module of the sections of
  the homogeneous part `E_i`, and `Q` is the differential on the free graded commutative algebra on
  the dual modules. A simplex is a base map together with fields with values in the modules `G i`.

In this file we construct an isomorphism between the two models over the smooth simplices of `M`.
The module of `X` has to lie in negative degrees, and its part of degree `-(i + 1)` has to be
isomorphic to a finitely generated projective module `G i`. These are the hypotheses of the paper:
`E_i` is a vector bundle of finite rank in the homological degree `i ≥ 0`. The number of the nonzero
modules `G i` is not bounded. The differential `Q` is the differential of the Chevalley–Eilenberg
algebra of `X`, which is transported along the isomorphism `Kernel.CE.splitEquiv`. By
`Kernel.CE.realPairing_splitDifferential` it is given by the formula of the paper in terms of the
brackets and the anchor of `X`.

## Main definitions

* `integrationIso hX e`: the isomorphism between the two models.
* `fieldSimplexOf hX e σ`: the base map and the fields of a simplex `σ` of `integration X`.
* `integrationIsoOfComplex`: the case of an `L∞`-algebroid on the sum of the terms of a complex.
* `integrationIsoOfParts`, `integrationIsoOfGeometricResolution`: the case where `G i` is the
  homogeneous part of `X`, for example for a geometric resolution `X`.

## Main results

* `base_fieldSimplexOf`, `contract_fieldSimplexOf`: the base map is not changed, and the fields are
  the values of the homomorphism on the linear cochains.
-/

@[expose] public section

open CategoryTheory HolFol Opposite Set
open GlobalResolutions.Kernel
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open GlobalResolutions.Kernel.Bar.TestOpen
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions

universe u

namespace Kernel.CE

/-! ### The Chevalley–Eilenberg algebra -/

section ChevalleyEilenberg

variable {A W : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup W] [Module ℝ W] [Module A W]
  [IsScalarTower ℝ A W] {𝓦 : GrModule (Cdga.ofComm ℝ A) W}
  {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
  [∀ i, IsScalarTower ℝ A (G i)] [∀ i, Module.Finite A (G i)] [∀ i, Module.Projective A (G i)]
  (e : ∀ i : ℕ, G i ≃ₗ[A] 𝓦.baseGr (-(i + 1))) (neg : ∀ n, 0 ≤ n → 𝓦.gr n = ⊥)
  (s : LInfAlgebroid 𝓦)

/-- The isomorphism `splitEquiv` as a homomorphism of dg algebras from the free graded commutative
algebra on the dual modules to the Chevalley–Eilenberg algebra of `s`. -/
def splitToCochains : CdgaHom (splitCdga (splitDifferential e neg s)) (ceCdga s) where
  toAlgHom := (splitEquiv e neg).toAlgHom
  map_mem hf := splitEquiv_mem e neg s hf
  map_d := splitEquiv_splitDifferential e neg s

/-- The inverse of `splitToCochains`. -/
def cochainsToSplit : CdgaHom (ceCdga s) (splitCdga (splitDifferential e neg s)) where
  toAlgHom := (splitEquiv e neg).symm.toAlgHom
  map_mem hx := splitEquiv_symm_mem e neg s hx
  map_d x := by
    refine ((splitEquiv e neg).symm_apply_eq).mpr (.symm ?_)
    refine (splitEquiv_splitDifferential e neg s _).trans ?_
    exact congrArg (ceCdga s).d ((splitEquiv e neg).apply_symm_apply x)

/-- The homomorphism `splitToCochains` is the identity on the functions. -/
theorem splitToCochains_isOver : (splitToCochains e neg s).IsOver
    (splitFunctions (splitDifferential e neg s)) (ceFunctions s) := splitEquiv_algebraMap e neg s

/-- The homomorphism `cochainsToSplit` is the identity on the functions. -/
theorem cochainsToSplit_isOver : (cochainsToSplit e neg s).IsOver (ceFunctions s)
    (splitFunctions (splitDifferential e neg s)) := fun a =>
  ((splitEquiv e neg).symm_apply_eq).mpr (splitEquiv_algebraMap e neg s a).symm

theorem splitToCochains_comp_cochainsToSplit :
    (splitToCochains e neg s).comp (cochainsToSplit e neg s) = .id (ceCdga s) :=
  CdgaHom.ext (splitEquiv e neg).apply_symm_apply

theorem cochainsToSplit_comp_splitToCochains :
    (cochainsToSplit e neg s).comp (splitToCochains e neg s) = .id _ :=
  CdgaHom.ext (splitEquiv e neg).symm_apply_apply

end ChevalleyEilenberg

end Kernel.CE

/-! ### The comparison for an `L∞`-algebroid -/

section Integration

open Kernel.CE

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {X : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯)}
  {G : ℕ → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, M; ℝ⟯ (G i)]
  [∀ i, Module ℝ (G i)] [∀ i, IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ (G i)]
  [∀ i, Module.Finite C^∞⟮I, M; ℝ⟯ (G i)] [∀ i, Module.Projective C^∞⟮I, M; ℝ⟯ (G i)]
  (hX : X.IsConnective)
  (e : ∀ i : ℕ, G i ≃ₗ[C^∞⟮I, M; ℝ⟯] X.dg.toGrModule.baseGr (-(i + 1)))

/-- **The comparison of the two models of full smooth integration.** Let `X` be an `L∞`-algebroid
over `M` whose module lies in negative degrees, and let `e i` be isomorphisms from finitely
generated projective modules `G i` to the parts of degree `-(i + 1)`. The differential of the
Chevalley–Eilenberg algebra of `X` corresponds to a differential `Q` on the free graded commutative
algebra on the dual modules. Then the full smooth integration of `X` is isomorphic to the simplicial
presheaf whose simplices are the base maps together with the fields with values in the modules `G i`
which satisfy the equations of `Q`. The isomorphism is an isomorphism over the smooth simplices of
`M`. -/
def integrationIso : integration X ≅
    .mk (FieldSimplex.baseMap I M G (splitDifferential e hX X.str)) :=
  CochainSimplex.overIso (splitToCochains e hX X.str) (cochainsToSplit e hX X.str)
    (splitToCochains_isOver e hX X.str) (cochainsToSplit_isOver e hX X.str)
    (splitToCochains_comp_cochainsToSplit e hX X.str)
    (cochainsToSplit_comp_splitToCochains e hX X.str) ≪≫ CochainSimplex.fieldOverIso _

/-- The base map and the fields which belong to a simplex `σ` of the full smooth integration of `X`.
This is the image of `σ` under the isomorphism `integrationIso`. -/
def fieldSimplexOf {U : TestOpen} {n : ℕ} (σ : (integration X).left.Simplex U n) :
    FieldSimplex I M G (splitDifferential e hX X.str) U.domain n :=
  SimplicialPresheaf.Hom.app (integrationIso hX e).hom.left σ

variable {U : TestOpen} {n : ℕ} (σ : (integration X).left.Simplex U n)

/-- The isomorphism does not change the base map of a simplex. -/
theorem base_fieldSimplexOf : (fieldSimplexOf hX e σ).base = (integrationEquiv X U n σ).base :=
  CochainSimplex.base_equivFieldSimplex
    ((integrationEquiv X U n σ).comp _ (splitToCochains_isOver e hX X.str))

/-- **The fields of a simplex.** Let `α` be a linear map over `C^∞(M)` from the module of `X` to
`C^∞(M)` which vanishes on the parts whose degree is not `-(i + 1)`. So `α` is an element of the
dual of `G i`. Let `φ` be the cochain of degree `i + 1` which sends a letter `x` to `α x` and
vanishes on the words whose number of letters is not one. If one evaluates `α` on the field of
degree `i + 1` of a simplex `σ`, then the result is the form which the homomorphism of `σ` assigns
to `φ`. These values determine the fields, because the modules `G i` are finitely generated and
projective. -/
theorem contract_fieldSimplexOf (i : ℕ) (α : X.carrier →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (hα : ∀ j, j ≠ i → ∀ x, α (gradedLetter e j x) = 0) (φ : cochains X.dg.toGrModule (i + 1))
    (hφ : (φ : GSym X.dg.gr →ₗ[ℝ] C^∞⟮I, M; ℝ⟯) = α.restrictScalars ℝ ∘ₗ GSym.letter X.dg.gr)
    (x : U.domain) (t : ordered n) (v : Fin (i + 1) → Times n) :
    FiberForm.contract ((fieldSimplexOf hX e σ).fields i).val
        (α ∘ₗ (X.dg.toGrModule.baseGr (-(i + 1))).subtype ∘ₗ (e i).toLinearMap) x t v =
      ScalarFamily.value x (i + 1) t v
        ((integrationEquiv X U n σ).map.toAlgHom (CEAlg.ofCochain (i + 1) φ)) := by
  rw [← FieldSimplex.toSplit_unsigned]
  refine congrArg (ScalarFamily.value x (i + 1) t v) ?_
  have h := CochainSimplex.toSplit_equivFieldSimplex
    ((integrationEquiv X U n σ).comp _ (splitToCochains_isOver e hX X.str))
  refine (congrArg (fun a : SplitSimplex I M _ _ U.domain n => a.map.hom _) h).trans ?_
  refine congrArg (integrationEquiv X U n σ).map.toAlgHom ?_
  refine (splitEquiv_of_mem e hX (n := i + 1) (.gen i _)).trans ?_
  exact congrArg (CEAlg.ofCochain (i + 1))
    (Subtype.ext ((wordPairing_unsigned e hX i α hα).trans hφ.symm))

/-! ### Examples -/

/-- The term `P i` of a complex `⋯ → P 1 → P 0` of `A`-modules is the part of degree `-(i + 1)` of
the dg module which is the sum of the terms. -/
def ofComplexPart {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {P : ℕ → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)] [∀ i, Module A (P i)]
    [∀ i, IsScalarTower k A (P i)] {d : ∀ i, P (i + 1) →ₗ[A] P i}
    (hd : ∀ i x, d i (d (i + 1) x) = 0) (i : ℕ) :
    P i ≃ₗ[A] (DGModule.ofComplex (k := k) d hd).toGrModule.baseGr (-(i + 1)) where
  toFun x := ⟨DirectSum.lof A ℕ P i x, lof_mem_complexGr (k := k) i x⟩
  invFun x := x.1 i
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv x := DirectSum.lof_apply A i x
  right_inv x := Subtype.ext (lof_apply_of_mem_complexGr x.2)

/-- **The sum of the terms of a complex.** Let `⋯ → G 1 → G 0` be a complex of finitely generated
projective modules over `C^∞(M)`. Let `s` be an `L∞`-algebroid on the sum of the modules `G i`,
where `G i` has the degree `-(i + 1)`, whose unary bracket is the differential of the complex. Then
the two models of its full smooth integration are isomorphic. -/
def integrationIsoOfComplex {d : ∀ i, G (i + 1) →ₗ[C^∞⟮I, M; ℝ⟯] G i}
    (hd : ∀ i x, d i (d (i + 1) x) = 0) (s : LInfAlgebroid (DGModule.ofComplex d hd).toGrModule)
    (hs : ∀ x, s.q (GSym.ι _ x) = complexD d x) :
    integration ⟨_, DGModule.ofComplex d hd, s, hs⟩ ≅
      .mk (FieldSimplex.baseMap I M G (splitDifferential (ofComplexPart hd)
        (fun _ => DGModule.ofComplex_gr_eq_bot d hd) s)) :=
  integrationIso (X := ⟨_, DGModule.ofComplex d hd, s, hs⟩) _ (ofComplexPart hd)

end Integration

section GeometricResolution

open Kernel.CE

/-- The homogeneous parts of a geometric resolution are finitely generated modules. -/
theorem IsGeometricResolution.finite_part {k A : Type u} [Field k] [CharZero k] [CommRing A]
    [Algebra k A] {𝔣 : Submodule A (Derivation k A A)} {X : LInfAlgebroidCat (Cdga.ofComm k A)}
    (hX : IsGeometricResolution 𝔣 X) (n : ℤ) : Module.Finite A (X.dg.toGrModule.baseGr n) :=
  .of_fg (hX.2 n)

/-- The homogeneous parts of a geometric resolution are projective modules. -/
theorem IsGeometricResolution.projective_part {k A : Type u} [Field k] [CharZero k] [CommRing A]
    [Algebra k A] {𝔣 : Submodule A (Derivation k A A)} {X : LInfAlgebroidCat (Cdga.ofComm k A)}
    (hX : IsGeometricResolution 𝔣 X) (n : ℤ) : Module.Projective A (X.dg.toGrModule.baseGr n) :=
  have := hX.1.projective
  projective_gr_of_projective _ n

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {X : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯)}

/-- **The homogeneous parts as modules of fields.** Let `X` be an `L∞`-algebroid over `M` whose
module lies in negative degrees and whose homogeneous parts are finitely generated and projective.
Then the two models of its full smooth integration are isomorphic, where `G i` is the part of `X` of
degree `-(i + 1)`. -/
def integrationIsoOfParts (hX : X.IsConnective)
    [∀ i : ℕ, Module.Finite C^∞⟮I, M; ℝ⟯ (X.dg.toGrModule.baseGr (-(i + 1)))]
    [∀ i : ℕ, Module.Projective C^∞⟮I, M; ℝ⟯ (X.dg.toGrModule.baseGr (-(i + 1)))] :
    integration X ≅ .mk (FieldSimplex.baseMap I M
      (fun i : ℕ => X.dg.toGrModule.baseGr (-(i + 1)))
      (splitDifferential (fun _ => .refl _ _) hX X.str)) :=
  integrationIso hX fun _ => .refl _ _

/-- **Geometric resolutions.** Let `X` be a geometric resolution of a module of derivations of
`C^∞(M)`, for example of a singular foliation. Then the two models of the full smooth integration of
`X` are isomorphic, where `G i` is the part of `X` of degree `-(i + 1)`. -/
def integrationIsoOfGeometricResolution
    {𝔣 : Submodule C^∞⟮I, M; ℝ⟯ (Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯)}
    (hX : IsGeometricResolution 𝔣 X) :
    haveI (i : ℕ) := hX.finite_part (-(i + 1))
    haveI (i : ℕ) := hX.projective_part (-(i + 1))
    integration X ≅ .mk (FieldSimplex.baseMap I M
      (fun i : ℕ => X.dg.toGrModule.baseGr (-(i + 1)))
      (splitDifferential (fun _ => .refl _ _) hX.1.gr_eq_bot X.str)) :=
  haveI (i : ℕ) := hX.finite_part (-(i + 1))
  haveI (i : ℕ) := hX.projective_part (-(i + 1))
  integrationIsoOfParts hX.1.gr_eq_bot

end GeometricResolution

end GlobalResolutions
