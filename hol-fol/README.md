# Adapted transfer of Dolbeault L∞ algebroids in Lean 4

This package proves the algebraic form of the main theorem in *Global Dolbeault L∞ algebroid resolutions of
singular holomorphic foliations* by Jonathan Block, Zhaoting Wei and Qingyun Zeng, a paper in preparation.
An adapted resolution of a dg Lie algebroid carries the structure of an L∞ algebroid for which the
resolution is a strict morphism, and the space of these structures is contractible. For two adapted
resolutions of the same dg Lie algebroid with such structures, the space of L∞ morphisms between them over
the dg Lie algebroid is contractible as well. This also holds for the restriction of a global resolution
to a Stein open set and the Dolbeault realization of a holomorphic resolution. An adapted resolution
exists if a finite resolution by projective modules is given. The geometric input is not proved in Lean;
it is listed under [Results that are not included](#results-that-are-not-included). A
[separate section](#l-algebroids-over-a-commutative-algebra) is about L∞ algebroids over a commutative
algebra and the resolutions of singular foliations.

Claude Opus 5.6 wrote the Lean code and this guide. AI models reviewed the statements and the texts. No human
has reviewed the project.

The package uses Lean 4.37.1 and mathlib v4.37.1. With Git and [elan](https://github.com/leanprover/elan)
installed, run the following commands in this directory.

```sh
lake exe cache get
lake --wfail build
```

[HolFol.lean](HolFol.lean) imports the library.

## Main theorem index

The declarations are in the `HolFol` namespace. The numbers are those of the manuscript of December 2026.

| Manuscript | Lean |
| --- | --- |
| Theorem 2.8, the algebraic part: a finite projective resolution of `L₀` gives an adapted resolution | [exists_adaptedResolution](HolFol/Existence.lean) |
| Proposition 3.5, the Dolbeault dg Lie–Rinehart algebra, on the sections over a Stein open set | [DGLieAlgebroid.dolbeault](HolFol/Dolbeault.lean), with the formulas (3.9) and (3.10) in [DGLieAlgebroid.dolbeault_bracket_tmul](HolFol/Dolbeault.lean) and [DGLieAlgebroid.dolbeault_anchor_tmul](HolFol/Dolbeault.lean) |
| Definition 4.1, the structure as a derivation of square zero | [LInfAlgebroid.ceD_ceD](HolFol/ChevalleyEilenberg.lean), with the converse [PreLInfAlgebroid.exists_lInfAlgebroid_iff](HolFol/ChevalleyEilenberg.lean) |
| Lemma 6.2, filtered relative acyclicity | [AdaptedResolution.relative_acyclicity](HolFol/Adapted.lean), which follows from [acyclic_funModule](HolFol/HomComplex.lean) |
| Theorem 6.5, adapted kernel transfer | [exists_adapted_transfer_strict](HolFol/Independence.lean), and in terms of the components [exists_adapted_transfer](HolFol/Classical.lean) |
| Theorem 6.5, the resolution is a quasi-isomorphism | [AdaptedResolution.isQuasiIso](HolFol/Comparison.lean) |
| Theorem 6.8, contractibility of the space of structures | [isContractibleKan_adapted_structures](HolFol/Independence.lean) |
| Theorem 6.8, contractibility of the space of comparisons | [isContractibleKan_adapted_comparisons](HolFol/Independence.lean) |
| Theorem 6.8, comparisons exist and are quasi-isomorphisms | [exists_adapted_comparison](HolFol/Independence.lean) |
| Remark 6.9, strictness is automatic for an injective anchor | [DGLieAlgebroid.IsShift.isStrictHom_of_injective_anchor](HolFol/Independence.lean), which follows from [IsStrictHom.of_injective_anchor](HolFol/StrictFiber.lean) |
| Lemma 6.10, the restriction of an enhanced adapted resolution to an open set | [AdaptedResolution.exists_enhanced_baseChange](HolFol/AdaptedBaseChange.lean), which follows from [LInfAlgebroid.exists_baseChange](HolFol/BaseChange.lean) and [AdaptedResolution.exists_baseChange](HolFol/AdaptedBaseChange.lean) |
| Proposition 6.11, the Dolbeault realization of a holomorphic L∞ algebroid | [existsUnique_dolbeault](HolFol/LocalComparison.lean) |
| Proposition 6.11, the Dolbeault realization of a holomorphic resolution | [exists_dolbeault_realization](HolFol/LocalComparison.lean), where strictness follows from the condition on the anchors by [DGLieAlgebroid.IsShift.isStrictHom_of_anchor](HolFol/LocalComparison.lean) |
| Lemma 6.12, relative acyclicity over a fixed open set, for the complexes of sections and not for the sheaves | [AdaptedResolution.relative_acyclicity](HolFol/Adapted.lean), for the forms on the open set |
| Theorem 6.13, comparisons over a fixed open set | [isContractibleKan_adapted_comparisons](HolFol/Independence.lean) and [exists_adapted_comparison](HolFol/Independence.lean), for the forms on the open set |
| Corollary 6.14, comparison with a holomorphic model | [isContractibleKan_local_comparisons](HolFol/LocalComparison.lean) |
| Remark 6.16, strict transfer fails without surjectivity | [StrictTransfer.not_exists_isStrictHom](HolFol/Counterexample.lean) |
| Example 6.17, the explicit model of the vector fields `(x, y) ∂ₓ`, over a polynomial ring | [xyModel_zero_formulas](HolFol/Example.lean), [exists_xyModel_transfer](HolFol/Example.lean) |
| Proposition 7.2, the derived normal complex represents the normal module | [isQuasiIso_cone](HolFol/Normal.lean) |
| Proposition 7.2, comparisons induce quasi-isomorphisms of these complexes | [isQuasiIso_cone_comparison](HolFol/Normal.lean) |

The theorems of [Independence](HolFol/Independence.lean) are about resolutions of a dg Lie algebroid. They
follow from theorems about resolutions of any L∞ algebroid:
[AdaptedResolution.exists_lInfAlgebroid](HolFol/Adapted.lean),
[AdaptedResolution.isContractibleKan_structSSet](HolFol/Contractible.lean),
[AdaptedResolution.isContractibleKan_homSSet](HolFol/Contractible.lean) and
[AdaptedResolution.exists_comparison](HolFol/Comparison.lean).

To inspect the statement and the axioms of a result, use a Lean file inside this package.

```lean
import HolFol

#check HolFol.exists_adapted_transfer
#print axioms HolFol.exists_adapted_transfer
```

Every result depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

The docstrings cite the paper by the labels of its LaTeX source.

| Label | Number | Label | Number |
| --- | --- | --- | --- |
| `def:adapted` | Definition 2.7 | `rem:strict-fiber` | Remark 6.9 |
| `thm:adapted-resolution` | Theorem 2.8 | `lem:sheafification-global-adapted` | Lemma 6.10 |
| `prop:dol-lie-rinehart` | Proposition 3.5 | `prop:holomorphic-dolbeault-realization` | Proposition 6.11 |
| `def:dol-linfty` | Definition 4.1 | `cor:local-comparison` | Corollary 6.14 |
| `lem:relative-acyclicity` | Lemma 6.2 | `rem:strict-transfer-counterexample` | Remark 6.16 |
| `thm:adapted-transfer` | Theorem 6.5 | `ex:xy` | Example 6.17 |
| `thm:adapted-independence` | Theorem 6.8 | `def:derived-normal-complex` | Definition 7.1 |
| | | `prop:normal-complex-independence` | Proposition 7.2 |

## L∞ algebroids over a commutative algebra

The results of this section are not part of the paper. Let `A` be a commutative algebra over a field `k`
of characteristic zero, for example the smooth functions on a manifold, and let `𝔣` be an `A`-module of
derivations of `A` that is closed under the commutator, for example the vector fields of a singular
foliation. A geometric resolution of `𝔣` (`LInfAlgebroidCat.IsResolution`) is an L∞ algebroid over `A` on
a graded projective module `X` in negative degrees for which the complex `⋯ → X⁻² → X⁻¹ → 𝔣 → 0` with the
anchor as augmentation is exact. The modules can have any rank, and the complex can have any length.
The module `𝔣` itself is an L∞ algebroid in degree `-1`, with the commutator and the action on `A`
(`LInfAlgebroidCat.ofDerivations`).

| Result | Lean |
| --- | --- |
| The L∞ algebroids over a dg algebra form a simplicial category. The simplices of its mapping spaces are the L∞ morphisms over the polynomial forms on the standard simplices | [LInfAlgebroidCat, mapSSet](HolFol/MappingSpace.lean) |
| Every resolution of `𝔣` by projective modules underlies a geometric resolution, so geometric resolutions exist | [LInfAlgebroidCat.exists_isResolution_ofComplex, LInfAlgebroidCat.exists_isResolution](HolFol/Resolutions.lean) |
| Let `Y` be a geometric resolution of `𝔣`, and let `X` be an L∞ algebroid on a graded projective module in negative degrees whose anchor has values in `𝔣`. The mapping space from `X` to `Y` is a contractible Kan complex. In particular there is an L∞ morphism from `X` to `Y` | [LInfAlgebroidCat.IsResolution.isContractibleKan_mapSSet, LInfAlgebroidCat.IsResolution.nonempty_hom](HolFol/Resolutions.lean) |
| The mapping space from such an `X` to `𝔣` is a point. So the simplices of the mapping spaces between geometric resolutions commute with the augmentations | [LInfAlgebroidCat.nonempty_unique_simplex, LInfAlgebroidCat.IsResolution.comp_augmentation](HolFol/Resolutions.lean) |
| Every L∞ algebroid over `A` has exactly one L∞ morphism to the algebroid of all derivations of `A`. Its Taylor coefficients are the anchor and the higher anchors | [LInfAlgebroidCat.toDerivations, LInfAlgebroidCat.isTerminalOfDerivations](HolFol/Resolutions.lean) |
| Let `X` lie in negative degrees, and let `Y` have no higher anchors. The mapping space from `X` to `Y` consists of the L∞ morphisms over `A` from `X` to the connective covers of `Y ⊠ Ω(Δⁿ)`, the pullback of `Ω(Δⁿ) ⊗ Y → Ω(Δⁿ) ⊗ Der A ← Der A` | [LInfAlgebroidCat.exists_iso_mapPoly](HolFol/PolynomialMappings.lean) |
| Let the anchor of `Y` be injective. Then the anchor is an isomorphism from `Y` to the module of derivations that is its image. For every commutative dg algebra `𝓑 ≠ 0` the map `y ↦ 1 ⊗ y` is a strict isomorphism from `Y` to `Y ⊠ 𝓑` and to its connective cover. For `𝓑 = 0` and every `Y` the algebroid of all derivations has the universal property of `Y ⊠ 𝓑` | [LInfAlgebroidCat.isoOfInjectiveAnchor, LInfAlgebroidCat.cotensorConstIso, LInfAlgebroidCat.cotensorConstCoverIso, LInfAlgebroidCat.tensorHomEquivOfSubsingleton](HolFol/ConstantCotensor.lean) |
| Let `X` be an L∞ algebroid on a graded projective module whose degrees are bounded above, and let `Y` have no higher anchors. The mapping space from `X` to `Y` is a Kan complex, and two L∞ morphisms from `X` to `Y` are homotopic if and only if one homotopy joins them. So the L∞ algebroids in negative degrees on graded projective modules form a simplicial category that is locally Kan | [LInfAlgebroidCat.kanComplex_mapSSet, LInfAlgebroidCat.homotopic_iff_nonempty_edge, kanComplex_sHom](HolFol/KanMapping.lean) |
| Let `X` and `Y` lie in negative degrees, on graded projective modules. An L∞ morphism from `X` to `Y` is a weak equivalence, that is, its first Taylor coefficient is a quasi-isomorphism, if and only if it has a homotopy inverse | [LInfAlgebroidCat.isWeakEquiv_iff_exists_homotopyInverse](HolFol/HomotopyInverse.lean) |
| If such `X` and `Y` are joined by a zigzag of weak equivalences, then there are weak equivalences in both directions that are inverse to each other up to homotopy. In particular this holds for two geometric resolutions of `𝔣` | [LInfAlgebroidCat.WeaklyEquivalent.exists_homotopyEquiv, LInfAlgebroidCat.IsResolution.exists_homotopyEquiv](HolFol/HomotopyInverse.lean) |
| For every L∞ algebroid `Y` in negative degrees there is a strict morphism to `Y`, surjective with acyclic kernel, from an L∞ algebroid in negative degrees on a graded free module | [LInfAlgebroidCat.exists_projectiveReplacement](HolFol/ProjectiveReplacement.lean) |
| A surjective strict morphism is an epimorphism, and every strict morphism that vanishes on its kernel factors through it. Let `Y` lie in negative degrees. A morphism to `Y` is strict and surjective with acyclic kernel if and only if it is a weak equivalence that is strict and surjective in the degrees below `-1` | [LInfAlgebroidCat.IsStrict.epi, LInfAlgebroidCat.IsStrict.exists_comp_eq, LInfAlgebroidCat.isTrivialFibration_iff_isConnectiveFibration](HolFol/StrictMorphisms.lean) |
| The objects of the homotopy category are the L∞ algebroids in negative degrees on graded projective modules, and its morphisms are the components of the mapping spaces. It is the localization of the category of these L∞ algebroids and L∞ morphisms at the weak equivalences. By projective replacements it is also the localization of the category of all L∞ algebroids in negative degrees | [isLocalization_toHomotopyCategory](HolFol/HomotopyCategory.lean), [isLocalization_replacementFunctor, localizationHomEquiv](HolFol/Localization.lean) |
| The category of the L∞ algebroids in negative degrees and the strict morphisms has the same localization at the quasi-isomorphisms as the category with the L∞ morphisms. So its localization is equivalent to the homotopy category. The equivalence restricts to the L∞ algebroids whose homogeneous parts are finitely generated projective modules | [isLocalization_strictInclusion_comp, homotopyCategoryEquivalence, geometricHomotopyCategoryEquivalence](HolFol/StrictLocalization.lean) |
| Let `X` lie in negative degrees, and let `Y` be concentrated in degree `-1`, for example a Lie–Rinehart algebra. The mapping space from `X` to `Y` is the constant simplicial set of the L∞ morphisms, so homotopic morphisms are equal. A localization of the category of all L∞ algebroids in negative degrees at the weak equivalences is bijective on the morphisms from `X` to `Y`. The module `X` need not be projective | [LInfAlgebroidCat.constIsoMapSSet, LInfAlgebroidCat.homotopic_iff_eq, LInfAlgebroidCat.bijective_localization_map](HolFol/DiscreteMapping.lean) |
| Let `X` and `Y` lie in negative degrees, on graded projective modules, and let them be isomorphic in the localization of the category with strict morphisms. Then there are weak equivalences in both directions that represent the isomorphism and its inverse, and one homotopy joins each composition to the identity. If the homogeneous parts of `X` and `Y` are finitely generated, then the homotopies are pointed polynomial cylinders, that is, homomorphisms from the Chevalley–Eilenberg algebra to its tensor product with `Ω(Δ¹)` | [exists_homotopyEquiv_of_iso_strictLocalization](HolFol/StrictLocalization.lean), [exists_cylinderEquiv_of_iso_strictLocalization](HolFol/PointedCylinders.lean) |
| The cochains on an L∞ algebroid form a commutative dg algebra, and an L∞ morphism induces a homomorphism of these algebras by pullback | [ceCdga, cePull](HolFol/CochainCdga.lean) |
| Let `Y` lie in negative degrees, and let its homogeneous parts be finitely generated projective modules. The L∞ morphisms from any `X` to `Y` correspond to the homomorphisms from the Chevalley–Eilenberg algebra of `Y` to the one of `X` that are the identity on `A` | [LInfAlgebroidCat.existsUnique_cePull_eq](HolFol/Dictionary.lean) |
| Let in addition `X` lie in negative degrees, with finitely generated homogeneous parts. The mapping space from `X` to `Y` is isomorphic to the simplicial set of the pointed homomorphisms from the Chevalley–Eilenberg algebra of `Y` to the tensor product of `Ω(Δⁿ)` with the one of `X`. In particular two L∞ morphisms are joined by an edge if and only if their pullbacks are joined by a pointed polynomial cylinder | [LInfAlgebroidCat.mapSSetIsoTensor, LInfAlgebroidCat.mapPolyIsoTensor, LInfAlgebroidCat.nonempty_edge_iff_joinedByCylinder](HolFol/CochainTensor.lean) |
| For `X` as in the last row, an `n`-simplex of the mapping space from `X` to `Y`, a homomorphism from the Chevalley–Eilenberg algebra of `X` to a commutative dg algebra `𝓕` and a homomorphism from `Ω(Δⁿ)` to `𝓕` give a homomorphism from the Chevalley–Eilenberg algebra of `Y` to `𝓕`. This evaluation is compatible with the compositions, the identities and the simplicial operators | [LInfAlgebroidCat.evalSimplex](HolFol/FamilyEvaluation.lean) |
| For polynomial cylinders between L∞ morphisms the condition that they are pointed cannot be omitted. Let `D` be a derivation of `A ≠ 0` with `D x = 1` for an element `x`. The module `A × A` in degree `-1` with the anchor `(f, u) ↦ f D` has two strict automorphisms that are joined by a polynomial cylinder which is not pointed, but that are not homotopic and have different images in the localization | [LInfAlgebroidCat.exists_unpointedCylinder, LInfAlgebroidCat.localization_map_shear_iff](HolFol/UnpointedCylinder.lean) |
| For a module in negative degrees, an L∞ algebroid over `A` is the same as symmetric brackets `β_n` of degree one with an anchor that satisfy the Jacobi identities, the compatibility of the anchor with `β₁` and `β₂`, the Leibniz rule for `β₂` and the linearity over `A` of the other brackets. The L∞ morphisms are the same as the reduced morphisms of dg coalgebras with multilinear Taylor coefficients that are compatible with the anchors. For modules in all degrees the same holds for L∞ algebroids without higher anchors, if the anchor annihilates the values of the brackets with three or more inputs and of the Taylor coefficients with two or more inputs | [LInfAlgebroid.existsUnique_q_anchor, LInfHom.existsUnique_expo_eq, LInfAlgebroid.existsUnique_q_anchor_of_higher, LInfHom.existsUnique_expo_eq_of_higher](HolFol/SymmetricBrackets.lean) |
| The multiplication of the brackets with `n` inputs by `(-1)^n` and of the Taylor coefficients with `n` inputs by `(-1)^(n+1)` is an automorphism of the category of L∞ algebroids over `A`. It is its own inverse, it preserves the anchor and the strict morphisms, and it is isomorphic to the identity functor. The higher anchor with `n` inputs is multiplied by `(-1)^(n+1)` | [LInfAlgebroidCat.signedTransportEquivalence, LInfAlgebroidCat.signedTransport_comp_signedTransport, LInfAlgebroidCat.isStrict_signedTransport_iff, LInfAlgebroidCat.idIsoSignedTransport](HolFol/SignedTransport.lean) |
| Over a dg algebra with the differential `d` the same signs give an equivalence between the category of L∞ algebroids over this dg algebra and the category of L∞ algebroids over the same algebra with the differential `-d` | [LInfAlgebroidCat.signedTransportOverEquivalence, LInfAlgebroidCat.signedTransportOver_comp_signedTransportOver, LInfAlgebroidCat.isStrict_signedTransportOver_iff](HolFol/OppositeDifferential.lean) |

## Verification

| Check | Result |
| --- | --- |
| `lake --wfail build` | The 73 modules and the root module, 36,908 lines of Lean, build without errors and warnings. |
| `lake env lean Audit.lean` | All 5,901 declarations of the library use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The file also prints the types of the main theorems and spells out the main definitions. |
| `lake env lean examples/DolbeaultExample.lean`, `lake env lean examples/LocalExample.lean` | The hypotheses of the main theorems hold in two examples with forms of positive degree. |
| `lake env lean --run Replay.lean .lake/replay.log HolFol HolFol` | Lean's kernel accepts all 5,901 declarations again. |
| `#lint in HolFol`, in a Lean file that imports `HolFol`, `Batteries.Linter` and `Mathlib.Tactic.Linter.Lint` | The 14 linters of Batteries and mathlib report nothing. |

[Replay.lean](Replay.lean) uses the replay function of Lean's tool `leanchecker`, but it loads the imported
libraries only once. The Lean files are those of revision `781b9bb6` of the private source repository, which
also contains the manuscript and the record of the checks and reviews.

## How the statements are expressed

**The algebra of forms.** `Cdga k A` is a graded-commutative dg algebra `A` over a commutative ring
`k`. In the paper `k` is the field of complex numbers and `A` is the Dolbeault algebra of a compact
complex manifold. `Cdga.IsFormAlgebra A₀` contains the properties that the proofs use: `A` has no
nonzero elements of negative degree, its degrees are bounded, and it is flat over an algebra `A₀` that
maps to its part of degree zero. In the paper `A₀` is the algebra of smooth functions.

**The adapted resolution.** `AdaptedResolution A₀ V L₀ t 𝓔 𝓛` is Definition 2.7 for modules of sections.
The complex `V` of projective `A₀`-modules lies in the degrees `t - r, …, t`, and the augmented complex
`0 → V → L₀ → 0` is exact. The dg modules are `𝓔 = A ⊗ V` and `𝓛 = A ⊗ L₀`; the differential of `𝓔` is the
one of `V` up to terms of positive form degree, and `p` is the extension of `V → L₀`. That `p` is
surjective and a quasi-isomorphism, which is condition 2 of Definition 2.7, follows by
[AdaptedResolution.p_surjective](HolFol/Adapted.lean) and
[AdaptedResolution.isQuasiIso](HolFol/Comparison.lean). The degree of `L₀` is `t = 0` in the notation of
the paper and `t = -1` after the shift.

**Open sets.** `CdgaHom 𝓐 𝓐'` is the restriction `φ` of forms to an open set `U`, over a homomorphism
`A₀ → A₀'` of the algebras of functions. `IsBaseChange φ 𝓦 𝓦' j` says that `𝓦'` is the tensor product of
`𝓐'` and `𝓦` over `𝓐`, where `j` is the restriction of sections; in the geometric case this holds for the
sections over `U` of a sheaf which has a finite presentation by vector bundles. `IsStrictHomOver φ` is a
strict morphism of L∞ algebroids over `φ`. The brackets of `𝓦` extend to `𝓦'` only if the elements of `𝓦`
act on `𝓐'`. In `LInfAlgebroid.exists_baseChange` this action comes from a strict morphism over `φ` to an
L∞ algebroid over `𝓐'`. That the augmented complex stays exact after the tensor product with `A₀'` is a
hypothesis. It holds if `A₀'` is flat over `A₀`, by
[AdaptedResolution.exact_lTensor](HolFol/AdaptedBaseChange.lean). This is so for the smooth functions on
an open set, which are a localization of the smooth functions on `X`.

**The Dolbeault realization.** Let `U` be a Stein open set. `O` is the algebra of holomorphic functions on
`U`, and `Cdga.IsClosedBase O` says that it maps to closed elements of degree zero of `𝓐'`. `F` is the Lie
algebroid over `O` of the sections of the foliation on `U`, and `DGLieAlgebroid.FormAction` is its action
on the forms, which is the Lie derivative in the paper. `𝓗` is a complex of `O`-modules, for example the
sections on `U` of a holomorphic resolution of the foliation. `DGModule.dolbeault` and
`DGLieAlgebroid.dolbeault` are the structures on `𝓐' ⊗ 𝓗` and `𝓐' ⊗ F`, with the tensor products over `O`.
The realization is the base change along `O → 𝓐'`, so Proposition 6.11 is another case of
`LInfAlgebroid.exists_baseChange`. For a holomorphic L∞ algebroid that is not a resolution of the
foliation, `F` is replaced by the Lie algebroid of all holomorphic vector fields on `U`, and the map
`𝓗 → F` is the anchor. `existsUnique_dolbeault` assumes that this map is a strict morphism. This follows
by `DGLieAlgebroid.IsShift.isStrictHom_of_anchor`, because in the paper `𝓗` has no elements of positive
degree, and a holomorphic vector field on `U` is determined by its action on the holomorphic functions.

**L∞ algebroids.** All signs are those of the shifted convention. `GSym 𝓦` is the graded-symmetric
algebra of the shifted module `𝓦 = 𝓔[1]` over `k`, so a linear map out of `GSym 𝓦` is a family of
graded-symmetric maps, one for each number of inputs. An `LInfAlgebroid` consists of the sum
`q : GSym 𝓦 → 𝓦` of all brackets and of the Chevalley–Eilenberg differential
`Q : A → Hom (GSym 𝓦, A)` of functions, which contains the differential of `A` and the anchors. `Q` is
a derivation, the brackets satisfy the Leibniz rule with these anchors, and `Q` has square zero on
functions; the last condition says that the anchor is compatible with the differentials and with the
brackets. `coder q` is the coderivation that `q` defines, and `q ∘ coder q = 0` contains all Jacobi
identities. The condition of the paper that there are no higher anchors is `StrictAnchor`. An
`LInfHom` is given by its Taylor coefficients `F : GSym 𝓦 → 𝓦'`, which are multilinear over `A`;
`expo F` is the map of coalgebras. It commutes with the brackets and is compatible with the anchors.
[Components](HolFol/Components.lean) writes out the Jacobi identities
with one, two and three inputs and the equations of a morphism with one and two inputs.

**The Chevalley–Eilenberg algebra.** Definition 4.1 of the paper describes the same data by a
derivation `D` of square zero of the completed Chevalley–Eilenberg algebra.
[ChevalleyEilenberg](HolFol/ChevalleyEilenberg.lean) constructs `D` from `q` and `Q` on the multilinear
maps `GSym 𝓦 → A` as cochains. It proves that `D` is a derivation and that `D² = 0` for an
`LInfAlgebroid`. Conversely, let `q` and `Q` satisfy the Leibniz rule and let `Q` have square zero on
functions. If `𝓦` is graded projective, then `D² = 0` implies the Jacobi identities, and `D` determines
`q` and `Q`. The pullback along an `LInfHom` commutes with `D` and with the products. It is not proved
that every derivation comes from maps `q` and `Q`. The completion, its topology and the identification of
these cochains with the completed symmetric algebra of the dual, which needs finitely generated modules,
are not formalized.

**The dg Lie algebroid.** The target `𝓛` is a `DGLieAlgebroid` in the unshifted notation of the paper.
This is the dg Lie–Rinehart algebra of Proposition 3.5, and the module `𝓛` need not be projective.
`Λ.IsShift ℓ` says that `ℓ` is the corresponding L∞ algebroid on `𝓛[1]`, which exists and is unique. In
`exists_adapted_transfer` the resulting L∞ algebroid lives on `𝓔[1]`, and its properties are written
for elements of `𝓔`, with `l₂(x, y) = (-1)^|x| s⁻¹ q(s x · s y)`: the unary bracket is the given
differential, the anchor is the one of `𝓛` composed with `p`, there are no higher anchors,
`p l₂ = [p, p]`, `p l_n = 0` for `n ≥ 3`, and `l_n = 0` for `n > r + 2`.

**Spaces of structures.** `formCdga k n` is the algebra `Ω(Δⁿ)` of polynomial forms on the simplex. An
`n`-simplex of `structSSet` is an L∞ algebroid on `Ω(Δⁿ) ⊗ 𝓦` over `Ω(Δⁿ) ⊗ A` for which `1 ⊗ p` is a
strict morphism to the scalar extension of the target. Its unary bracket is the differential of
`Ω(Δⁿ) ⊗ 𝓦`, which includes the de Rham differential of `Ω(Δⁿ)`. An `n`-simplex of `homSSet` is an L∞
morphism over the target between the scalar extensions of two structures. The parameters are the left
factor; in the paper they are the right one. `IsContractibleKan X` says that every map from the
boundary of a simplex to `X` extends to the simplex. For `n = 0` it says that `X` is not empty. By
`IsContractibleKan.rlp` this is the lifting property that defines a trivial Kan fibration from `X` to
the point. The vertices of `structSSet` are the L∞ algebroids on `𝓦` with the given differential for
which `p` is strict, and the vertices of `homSSet` are the L∞ morphisms `𝓦 → 𝓦'` over the target; this
is [structSSet_vertices and homSSet_vertices](HolFol/Vertices.lean).

**The simplicial category.** An object of `LInfAlgebroidCat 𝓐` is a dg module `X` over `𝓐` with an L∞
algebroid on `X` whose unary bracket is the differential. An `n`-simplex of the mapping space `mapSSet` is
an L∞ morphism over `Ω(Δⁿ) ⊗ 𝓐` between the scalar extensions. Like every `LInfHom` it is compatible with
the anchors. In contrast to `homSSet` there is no condition over a target. For a commutative algebra `A`
the category is the one for `Cdga.ofComm k A`, which is `A` in degree zero. All degrees are shifted: the
homological degree `i ≥ 0` of a resolution is the degree `-(i + 1)`.

**Morphisms to extensions of the target.** The row of the table on
`LInfAlgebroidCat.exists_iso_mapPoly` compares the mapping space with L∞ morphisms over `A` itself.
Let `Y` be an L∞ algebroid over `A` without higher anchors, and let `𝓑` be a nonzero algebra of
parameters. [LInfAlgebroidCat.cotensor](HolFol/PolynomialMappings.lean) is `Y ⊠ 𝓑`. It consists of
the elements of `𝓑 ⊗ Y` whose anchor is of the form `1 ⊗ D`. Its anchor is `D`, it has no higher
anchors, and its brackets are the restrictions of those of `𝓑 ⊗ Y`.
[LInfAlgebroidCat.connectiveCover](HolFol/PolynomialMappings.lean), also over `A`, contains the
elements of degree at most `-2` and the cycles of degree `-1`. The simplicial set of the L∞
morphisms from `X` to the connective covers of `Y ⊠ Ω(Δⁿ)` is the mapping space in the paper on
global L∞ algebroid resolutions, where the forms are the right factor: the element `s (y ⊗ ω)` there
is `(-1)^(|ω| |s y|) ω ⊗ s y` here. The theorem compares the mapping spaces one at a time.

**Homotopies and weak equivalences.** A homotopy between two L∞ morphisms from `X` to `Y` is an edge
of the mapping space, that is, an L∞ morphism over the polynomial forms on the interval with the two
given values at the end points. In `isWeakEquiv_iff_exists_homotopyInverse` the two compositions are
joined to the identities by finite chains of homotopies. Because the mapping spaces are Kan
complexes, one homotopy is enough for each composition
([LInfAlgebroidCat.IsWeakEquiv.exists_homotopyInverse_edge](HolFol/KanMapping.lean)). In
`WeaklyEquivalent` all L∞ algebroids of the zigzag lie in negative degrees, and their modules need
not be projective. An example is the zigzag of the augmentations of two geometric resolutions, where
the module `𝔣` is in general not projective.

**The localization.** `ConnectiveAlgebroid k A` is the category of the L∞ algebroids over `A` in
negative degrees and the L∞ morphisms, and `StrictAlgebroid k A` is the category with the same
objects and the strict morphisms. The localizations are the ordinary ones, in the sense of
`Functor.IsLocalization` in mathlib. The paper on global L∞ algebroid resolutions forms the
localization of the second category as an ∞-category. The ordinary localization is its homotopy
category. Its morphisms are the components of the mapping spaces of the ∞-category, and two objects
are equivalent in the ∞-category if and only if they are isomorphic in the ordinary localization.
The higher homotopy groups of these mapping spaces are not compared with the polynomial mapping
spaces here.

**Chevalley–Eilenberg algebras.** `ceCdga` collects the cochains of all degrees on an L∞ algebroid
`X` in a commutative dg algebra. It is the direct sum over the degrees, and the cochains of one
degree form a product over the numbers of inputs. The elements of `A` are the constant cochains. If
`X` lies in negative degrees, they are all cochains of degree zero.

**Families of cochains.** A family of cochains on `X` with parameters in a commutative dg algebra
`𝓑` is a cochain on `𝓑 ⊗ X` over `𝓑 ⊗ A`. In the paper on global L∞ algebroid resolutions the
families are the elements of the tensor product of `𝓑` with the Chevalley–Eilenberg algebra of `X`.
The two algebras are the same if `k` is a field, `𝓑` has no elements of negative degree, and `X`
lies in negative degrees and has finitely generated homogeneous parts; this is
[ceTensor_bijective](HolFol/CochainTensor.lean), which allows every commutative ring `k` if `𝓑` is a
projective module over `k`. Without the condition on `X` the theorem is false. A homomorphism `H`
from the cochains on `Y` to the families of cochains on `X` is pointed if the value of `H φ` on the
empty word is the constant family of `φ(1)` for every cochain `φ` on `Y`. Without parameters this
follows from the condition that `H` is the identity on `A`, if `Y` lies in negative degrees.

Some hypotheses are weaker than those of the paper: the modules `V` need not be finitely generated,
`k` is any commutative algebra over the rational numbers in the transfer theorem and in the theorem on
the existence of comparisons, any commutative ring in the theorems on existence, on base change and on the
Dolbeault realization, and a field of characteristic zero in the theorems on contractibility,
and in the shifted form the target may be any L∞ algebroid, also one with higher anchors. In the
general forms `exists_transfer`, `LInfHom.exists_lift`, `isContractibleKan_structSSet` and
`isContractibleKan_homSSet` the resolution can have infinite length: the degrees of the generators
must be bounded above, and the kernel of `p` must be acyclic for a finite filtration. The finite length of
an adapted resolution is used only for `l_n = 0` for `n > r + 2`. In the theorems on contractibility and
on vertices, and in the section on L∞ algebroids over a commutative algebra, all rings and modules lie in
one universe.

## Structure of the proofs

* [GSym](HolFol/GSym.lean), [Coproduct](HolFol/Coproduct.lean), [Coder](HolFol/Coder.lean) and
  [Der](HolFol/Der.lean) contain the graded-symmetric algebra, its coproduct, coderivations and
  derivations. [Algebroid](HolFol/Algebroid.lean) has the definitions, and the proof that the
  Jacobiator is multilinear over `A`.
* [Symm](HolFol/Symm.lean) proves that multilinear maps on a graded projective module lift along
  surjections. [HomComplex](HolFol/HomComplex.lean) proves the acyclicity of the graded pieces in
  Lemma 6.2 by induction on the number of inputs and on the degrees of the generators.
* [Correction](HolFol/Correction.lean) and [Transfer](HolFol/Transfer.lean) prove Theorem 6.5. The
  brackets with at least two inputs are first defined by symmetrizing a connection. The difference
  between the two sides of the equation that says that `p` commutes with the brackets is then
  multilinear. A lift of it along `p` is subtracted from the brackets, so that the equation holds. The
  Jacobiator then has values in the kernel of `p`, and it is removed one number of inputs at a time by
  Lemma 6.2.
* [Expo](HolFol/Expo.lean) and [Morphism](HolFol/Morphism.lean) prove by the same method that an
  L∞ morphism to `𝓜` lifts along `p' : 𝓦' → 𝓜`.
* [Adapted](HolFol/Adapted.lean) derives the hypotheses of these theorems from the definition of an
  adapted resolution. [Classical](HolFol/Classical.lean) translates to the unshifted notation, and
  [Comparison](HolFol/Comparison.lean) treats quasi-isomorphisms.
* [Existence](HolFol/Existence.lean) constructs the differential of an adapted resolution. It starts with
  the sum of the differential of `V`, a connection on the projective modules and a correction, such that
  this operator is compatible with the differential of `𝓛`. Its square has values in the kernel of `p`.
  The operator is changed so that its square vanishes in one more form degree in each step. The paper
  cites a theorem of Bismut, Shen and Wei for this construction.
* [FreeExtension](HolFol/FreeExtension.lean) and [BaseChange](HolFol/BaseChange.lean) construct the base
  change of an L∞ algebroid. The brackets are first extended to `𝓐' ⊗ 𝓦`, with the tensor product over
  `k`, and then descend to `𝓦'`. [AdaptedBaseChange](HolFol/AdaptedBaseChange.lean) treats adapted
  resolutions, and [Dolbeault](HolFol/Dolbeault.lean) the Dolbeault realization. For this,
  [Concentrated](HolFol/Concentrated.lean) regards a commutative algebra and a module as a dg algebra and
  a dg module in degree zero. [LocalComparison](HolFol/LocalComparison.lean) combines these results with
  Theorem 6.8 over `𝓐'`.
* [Example](HolFol/Example.lean) applies the theorems to the module of vector fields `(x, y) ∂ₓ`
  on the plane, which is not projective, with its Koszul resolution. The dg algebra is the polynomial ring
  in degree zero. The file contains the explicit brackets of the paper. It also shows that the space of
  structures has infinitely many vertices, and that there are two structures for which no comparison is
  strict. The last statement depends on the polynomial coefficients; it is false over the holomorphic
  functions. Two further examples are outside the library; `lake env lean examples/DolbeaultExample.lean`
  checks the first one. Both use polynomials with one more variable for `z̄`, not smooth functions. In
  [DolbeaultExample](examples/DolbeaultExample.lean) there are forms of positive degree and the differential
  of the dg algebra is not zero. [LocalExample](examples/LocalExample.lean) applies the Lean form of
  Corollary 6.14 to such a model with the open set `f ≠ 0`; for `f = z̄` the restriction to it is not
  surjective.
* [Tensor](HolFol/Tensor.lean), [Extension](HolFol/Extension.lean) and [Forms](HolFol/Forms.lean)
  contain the scalar extension of L∞ algebroids and the polynomial forms. For the extension from the
  boundary, [Filling](HolFol/Filling.lean) applies the two lifting theorems over `Ω(Δⁿ) ⊗ A` to the
  quotient of `Ω(Δⁿ) ⊗ 𝓦` by the elements of `Ω(Δⁿ) ⊗ ker p` that vanish on all faces, and for
  comparisons to the same quotient of `Ω(Δⁿ) ⊗ 𝓦'`. [Contractible](HolFol/Contractible.lean) concludes.
* [Composition](HolFol/Composition.lean) and [MappingSpace](HolFol/MappingSpace.lean) construct the
  simplicial category of L∞ algebroids. [InjectiveAnchor](HolFol/InjectiveAnchor.lean) considers a target
  `ℓ` in which an element with zero anchor is zero. An L∞ morphism to `ℓ` is determined by its
  compatibility with the anchors, so there is at most one from each L∞ algebroid. Therefore every L∞
  morphism between two resolutions of `ℓ` is a morphism over `ℓ`, and the space of all morphisms is the
  space of comparisons. [Derivations](HolFol/Derivations.lean) and [Resolutions](HolFol/Resolutions.lean)
  apply this to modules of derivations.
* [Cotensor](HolFol/Cotensor.lean) constructs the elements of `𝓑 ⊗ 𝓦` with constant image in a given
  target as an L∞ algebroid over `𝓐`, and [ConnectiveCover](HolFol/ConnectiveCover.lean) the connective
  cover of an L∞ algebroid over a commutative algebra. In
  [PolynomialMappings](HolFol/PolynomialMappings.lean) the restriction of the maps
  `GSym (Ω(Δⁿ) ⊗ X) → Ω(Δⁿ) ⊗ Y` to the inputs of the form `1 ⊗ x` identifies the L∞ morphisms over the
  forms with the L∞ morphisms over `A` from `X` to these algebroids.
* [Points](HolFol/Points.lean) defines the values of elements and morphisms at the vertices of a
  simplex, [FormHomotopy](HolFol/FormHomotopy.lean) the contraction of the polynomial forms to a
  vertex, and [Pullback](HolFol/Pullback.lean) the pullback of an L∞ algebroid along a strict
  morphism. From them [MappingPath](HolFol/MappingPath.lean) constructs the mapping path object of
  an L∞ morphism. Its elements are the pairs of an element of `X` and a path in `Y` that starts at
  the image of this element. [HomotopyInverse](HolFol/HomotopyInverse.lean) lifts morphisms along
  the end point of these paths.
* [ConstantCotensor](HolFol/ConstantCotensor.lean) treats the targets with an injective anchor, and
  [DiscreteMapping](HolFol/DiscreteMapping.lean) the targets in degree `-1`.
* [CochainCdga](HolFol/CochainCdga.lean) constructs the Chevalley–Eilenberg algebra and the pullback
  of cochains. [Cylinder](HolFol/Cylinder.lean) defines cylinders of dg algebras and pointed
  homotopies, and [CochainCylinder](HolFol/CochainCylinder.lean) shows that the families of cochains
  over the interval are a cylinder. [Contraction](HolFol/Contraction.lean) contracts cochains with an
  element of the module. [UnpointedCylinder](HolFol/UnpointedCylinder.lean) uses this to change a
  homomorphism on the cochains of a [central extension](HolFol/CentralExtension.lean) by a closed
  element, which gives the cylinder that is not pointed.
* [LinearFunctionals](HolFol/LinearFunctionals.lean) proves that the functions and the linear
  functionals generate the Chevalley–Eilenberg algebra of a module with finitely generated
  projective homogeneous parts in negative degrees. So a homomorphism is determined by its values on
  them, and in [Dictionary](HolFol/Dictionary.lean) these values give the Taylor coefficients of an
  L∞ morphism. [CochainFamilies](HolFol/CochainFamilies.lean) and
  [PolynomialDictionary](HolFol/PolynomialDictionary.lean) do the same with parameters,
  [CochainTensor](HolFol/CochainTensor.lean) compares the families of cochains with the tensor
  product, and [PointedCylinders](HolFol/PointedCylinders.lean) states the theorem on homotopy
  inverses for the cylinders of the paper. [FamilyEvaluation](HolFol/FamilyEvaluation.lean) contains
  the evaluation of a family of L∞ morphisms.
* [HornForms](HolFol/HornForms.lean) proves that polynomial forms on the faces of a horn that agree
  on the common faces extend to the simplex, and that the forms on the simplex that vanish on the
  horn are an acyclic complex. So an L∞ morphism over the forms on the horn lifts to one over the
  forms on the simplex, which gives the Kan property in [KanMapping](HolFol/KanMapping.lean).
* [ProjectiveReplacement](HolFol/ProjectiveReplacement.lean) constructs a free replacement of an L∞
  algebroid in negative degrees, and [HomotopyLifting](HolFol/HomotopyLifting.lean) lifts homotopies
  along weak equivalences. From them [HomotopyCategory](HolFol/HomotopyCategory.lean) and
  [Localization](HolFol/Localization.lean) derive the description of the localization.
  [StrictMorphisms](HolFol/StrictMorphisms.lean) writes an L∞ morphism as a strict morphism after a
  trivial fibration, and [StrictLocalization](HolFol/StrictLocalization.lean) uses this to compare
  the localizations of the two categories.
* [SymmetricBrackets](HolFol/SymmetricBrackets.lean) proves that a map of graded-symmetric coalgebras is
  determined by its part with values in the letters, and describes L∞ algebroids and their morphisms by
  symmetric brackets, an anchor and maps of coalgebras.
  [OppositeDifferential](HolFol/OppositeDifferential.lean) changes the sign of the unary bracket over a dg
  algebra, which also changes the sign of the differential of the algebra.
  [SignedTransport](HolFol/SignedTransport.lean) treats the case of an algebra without differential and
  compares the two conventions for the sign of the unary bracket.

The paper proves Theorem 6.8 with the simplicial sets of Maurer–Cartan elements of filtered L∞ algebras
and a theorem of Dolgushev and Rogers. The Lean proof does not use that theorem: it extends each map from
the boundary directly.

## Results that are not included

The package contains an algebraic form of all four items of Theorem 1.2: Theorem 2.8, Theorem 6.5,
Theorem 6.8 and Corollary 6.14. It treats modules of sections over an abstract dg algebra. It does not
prove that the Dolbeault data of a singular holomorphic foliation satisfy the hypotheses. To apply the
theorems to a foliation on a compact complex manifold `X` one needs:

* that the smooth sections of the foliation have a finite resolution by smooth vector bundles, which is a
  result of Bismut, Shen and Wei, and that its global sections are an exact complex of projective modules
  over the smooth functions, by partitions of unity and the theorem of Serre and Swan. The Lean form of
  Theorem 2.8 starts from this complex of modules;
* that the sections of the Dolbeault realization over `X` are `A ⊗ L₀`, and that `A` is projective, hence
  flat, over the smooth functions. In Lean the first of these is part of the definition of an adapted
  resolution;
* that these sections are a dg Lie–Rinehart algebra over `A`, which is Proposition 3.5 for the sheaf, and
  that the restriction to an open set commutes with the brackets and the anchors. In the theorems about `𝓛`
  both are hypotheses. Lean constructs the structure only on `𝓐' ⊗ F`, that is, for the sections over a
  Stein open set; the sections over `X` are not of this form in general;
* the properties of the Lie derivative of forms along holomorphic vector fields, which are the fields of
  `DGLieAlgebroid.FormAction`;
* that the modules of sections over an open set are the base changes of those over `X`, and that the
  sections of the Dolbeault realization over a Stein open set `U` are `𝓐' ⊗ F` for the sections `F` of the
  foliation on `U`. The paper works with sheaves;
* that the augmented complex of the global resolution stays exact for the sections over `U`. This follows
  from the flatness of the smooth functions on `U`, see above. In Lemma 6.10 the paper proves with cutoff
  functions that the complex is exact on stalks;
* that over a Stein open set the sections of a finite holomorphic resolution of the foliation by vector
  bundles of bounded rank are a resolution by projective modules over the holomorphic functions, by
  Theorem B of Cartan. The paper works with the sheaves. The rank is bounded if the
  open set has finitely many components;
* that smooth functions are flat over holomorphic functions, by a theorem of Malgrange. So the anchor of
  the foliation is injective, which is a hypothesis in the Lean form of Remark 6.9, and the sequence
  `0 → 𝓛 → 𝓣 → 𝓝 → 0` of the foliation, the vector fields and the normal module is exact, which is a
  hypothesis in the Lean form of the first part of Proposition 7.2, `isQuasiIso_cone`. The second part,
  `isQuasiIso_cone_comparison`, does not need it. In Corollary 6.14 it is used for the exactness of the
  smooth form of the holomorphic resolution. Exactness on global sections also uses partitions of unity.

That the brackets are continuous and local is not stated, and there are no sheaves: Lemma 6.12, Theorem 6.13
and Corollary 6.14 are proved for the modules of sections over one open set. Apart from the results in the
table, nothing of the paper is formalized. In particular the package omits the ∞-representations of Section
2, the matched pairs of Sections 3 and 4, the obstruction theory of Section 5, the relative deformation
algebra of Lemma 6.4, which also occurs in Remark 6.9, the triangular acyclicity of Lemma 6.6, the
convolution algebra of Lemma 6.7, and the counterexample of Remark 6.3. Example 6.17 is treated over
polynomials, not over holomorphic functions. Of Theorem 6.8 it is proved that the comparisons between two
structures are quasi-isomorphisms, but not that the first components of the simplices of positive dimension
are. Of Proposition 7.2 the package has the quasi-isomorphisms, but not that the cone is a cohesive module
and not the simplicial maps of cones.
