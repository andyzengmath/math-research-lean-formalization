module

public import GlobalResolutions.Resolutions
public import HolFol.PolynomialMappings
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

@[expose] public section

/-!
# Coherent uniqueness of geometric resolutions

This file proves Theorem 5.2 of the paper for the geometric resolutions themselves. Let `A` be a
commutative algebra over a field `k` of characteristic zero, for example the smooth functions on a
manifold, and let `𝔣` be a module of derivations of `A` which is closed under the commutator. A
geometric resolution of `𝔣` is an `L∞`-algebroid over `A` on a graded projective module in negative
degrees whose homogeneous parts are finitely generated, such that the anchor is a quasi-isomorphism
to `𝔣`. There is no bound on the length.

The simplices of the mapping spaces are the `L∞`-morphisms over the polynomial forms on the standard
simplices. Equivalently they are the `L∞`-morphisms over `A` from `X` to the connective cover of the
constant-anchor cotensor of `Y` by these forms (`GlobalResolutions.nonempty_iso_mapPoly`), as in the
paper. The composition is the composition of `L∞`-morphisms over the forms on a simplex, that is,
the substitution of the Taylor coefficients together with the multiplication of the forms. The
package `holFol` contains this simplicial category and the boundary fillers in its mapping spaces.
The homotopy coherent nerve is `CategoryTheory.SimplicialNerve`.

The objects are written on the suspension `𝔤[1]` of the complexes `𝔤` of the paper, in cohomological
grading: the homological degree `i` of `𝔤` is the degree `-(i + 1)` here. The differential takes
`s x` to `-s (∂ x)`, and the brackets are the graded symmetric operations `b_n` of the lemma on the
décalage convention in the paper.
-/

open CategoryTheory CategoryTheory.SimplicialCategory HolFol
open scoped ContDiff Manifold

universe u

namespace GlobalResolutions

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  {𝔣 : Submodule A (Derivation k A A)}

/-! ### Categories of resolutions -/

section Property

variable (P : ObjectProperty (LInfAlgebroidCat (Cdga.ofComm k A)))
  (hP : ∀ X, P X → X.IsResolution 𝔣)

include hP

/-- The mapping spaces between resolutions of `𝔣` extend along monomorphisms. -/
theorem localExtension_resolutions : Coherent.LocalExtension P.FullSubcategory :=
  fun X Y => Boundary.extend <|
    have := (hP _ X.property).projective
    (hP _ Y.property).isContractibleKan_mapSSet (hP _ X.property).gr_eq_bot
      (hP _ X.property).anchor_mem

/-- **Coherent uniqueness of resolutions.** Let `P` be a property of resolutions of `𝔣` which some
resolution has. In the simplicial category of the resolutions with this property, the mapping spaces
are contractible Kan complexes and every morphism has a homotopy inverse. The homotopy-coherent
nerve of this simplicial category is a contractible Kan complex. The homogeneous parts of the
resolutions can be infinitely generated. -/
theorem coherent_resolutions_of_property [Nonempty P.FullSubcategory] :
    (∀ X Y : P.FullSubcategory, ContractibleKan (sHom X Y)) ∧
      (∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), HasInverseEdges f) ∧
      ContractibleKan (SimplicialNerve P.FullSubcategory) :=
  have h := localExtension_resolutions P hP
  ⟨fun X Y => Boundary.kan_and_contraction (Boundary.of_extension (h X Y)),
    fun f => inverse_edges h f, Coherent.nerve_contraction h⟩

end Property

/-! ### Geometric resolutions -/

variable (𝔣) in
/-- The property of being a geometric resolution of `𝔣`: the module of `X` is graded projective, its
homogeneous parts are finitely generated and lie in negative degrees, and the complex
`⋯ → X ^ (-2) → X ^ (-1) → 𝔣 → 0` with the anchor as augmentation is exact. -/
def IsGeometricResolution : ObjectProperty (LInfAlgebroidCat (Cdga.ofComm k A)) :=
  fun X => X.IsResolution 𝔣 ∧ X.IsDegreewiseFinite

variable (𝔣) in
/-- The simplicial category `𝓡_𝔣` of the geometric resolutions of `𝔣`. The simplices of its mapping
spaces are the `L∞`-morphisms over the polynomial forms on the standard simplices. -/
abbrev GeometricResolution : Type (u + 1) := (IsGeometricResolution 𝔣).FullSubcategory

/-- Let `𝔣` be closed under the commutator, and let `⋯ → E 1 → E 0 → 𝔣 → 0` be an exact complex of
`A`-modules whose terms `E i` are finitely generated and projective. Then `𝔣` has a geometric
resolution. Its underlying complex can be chosen as the given one, see
`HolFol.LInfAlgebroidCat.exists_isResolution_ofComplex`. -/
theorem nonempty_geometricResolution {E : ℕ → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module A (E i)] [∀ i, Module.Finite A (E i)] [∀ i, Module.Projective A (E i)]
    {d : ∀ i, E (i + 1) →ₗ[A] E i} {ε : E 0 →ₗ[A] Derivation k A A}
    (hε : LinearMap.range ε = 𝔣) (closed : ∀ X ∈ 𝔣, ∀ Y ∈ 𝔣, ⁅X, Y⁆ ∈ 𝔣)
    (exact₀ : Function.Exact (d 0) ε) (exact : ∀ i, Function.Exact (d (i + 1)) (d i)) :
    Nonempty (GeometricResolution 𝔣) := by
  let _ (i) : Module k (E i) := Module.compHom (E i) (algebraMap k A)
  have _ (i) : IsScalarTower k A (E i) := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨s, hs, -, h⟩ :=
    LInfAlgebroidCat.exists_isResolution_ofComplex hε closed exact₀ exact
  exact ⟨⟨_, h, LInfAlgebroidCat.isDegreewiseFinite_ofComplex _ s hs⟩⟩

/-- The mapping spaces of `𝓡_𝔣` are those of the paper: the `n`-simplices are the `L∞`-morphisms
over `A` from `X` to the connective cover of `Y ⊠ Ωₙ = (Y ⊗ Ωₙ) ×_{Der A ⊗ Ωₙ} Der A`, where `Ωₙ` is
the algebra of polynomial forms on the `n`-simplex. -/
theorem nonempty_iso_mapPoly (X Y : GeometricResolution 𝔣) :
    Nonempty (sHom X Y ≅ LInfAlgebroidCat.mapPoly X.obj Y.obj Y.property.1.strictAnchor) :=
  ⟨(LInfAlgebroidCat.exists_iso_mapPoly Y.obj Y.property.1.strictAnchor
    X.property.1.gr_eq_bot).choose⟩

/-- **Coherent uniqueness of geometric resolutions** (Theorem 5.2 of the paper). Let `𝔣` have a
geometric resolution. In the simplicial category `𝓡_𝔣` of the geometric resolutions of `𝔣`, the
mapping spaces are contractible Kan complexes and every morphism has a homotopy inverse. The
homotopy-coherent nerve of `𝓡_𝔣` is a contractible Kan complex. The simplices of the mapping spaces
commute with the augmentations: composition with the augmentation of `Y` sends each family of
simplices of the mapping space from `X` to `Y` to the constant family at the augmentation of `X`. -/
theorem coherent_geometric_resolutions [Nonempty (GeometricResolution 𝔣)] :
    (∀ X Y : GeometricResolution 𝔣, ContractibleKan (sHom X Y)) ∧
      (∀ {X Y : GeometricResolution 𝔣} (f : X ⟶ Y), HasInverseEdges f) ∧
      ContractibleKan (SimplicialNerve (GeometricResolution 𝔣)) ∧
      ∀ (X Y : GeometricResolution 𝔣) (K : SSet.{u}) (f : K ⟶ sHom X.obj Y.obj),
        f ≫ eHomWhiskerLeft SSet.{u} X.obj Y.property.1.augmentation =
          SSet.const (homEquiv' X.obj _ X.property.1.augmentation) :=
  have h := coherent_resolutions_of_property (IsGeometricResolution 𝔣) fun _ hX => hX.1
  ⟨h.1, h.2.1, h.2.2, fun X Y _ f => X.property.1.comp_augmentation Y.property.1 f⟩

/-- The case of the paper: `A` is the algebra of the smooth functions on a manifold `M`, and `𝔣` is
a module of derivations of this algebra. On a finite-dimensional Hausdorff manifold without boundary
these derivations are the vector fields on `M`, by `vectorFieldEquiv` in
`GlobalResolutions.VectorFieldDerivations`. For the module `𝔣` of a singular foliation see
`GlobalResolutions.BundleResolutions`. -/
example {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (𝔣 : Submodule C^∞⟮I, M; ℝ⟯ (Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯))
    [Nonempty (GeometricResolution 𝔣)] :
    ContractibleKan (SimplicialNerve (GeometricResolution 𝔣)) :=
  coherent_geometric_resolutions.2.2.1

end GlobalResolutions
