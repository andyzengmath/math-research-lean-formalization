module

public import GlobalResolutions.IntegrationExamples
public import GlobalResolutions.LocalFibrations
public import GlobalResolutions.SimplicialIntegration
import GlobalResolutions.RealLineDerivations

/-!
# Full smooth integration and the fibrations of the connective convention

In the connective convention of Nuiten a morphism of connective `L∞`-algebroids is a fibration if it
is strict and surjective in the positive homological degrees
(`HolFol.LInfAlgebroidCat.IsConnectiveFibration`). There is no condition in the homological degree
`0`. In this file we prove that there is a fibration of this kind whose full smooth integration is
not a local fibration of simplicial sheaves (Proposition 4.6 of the paper).

The example is the morphism `0 → T ℝ` from the zero algebroid to the tangent algebroid of `ℝ`. The
module of the derivations lies in the homological degree `0`. So the morphism is surjective in all
other degrees, and it is not surjective in the homological degree `0`. The full smooth integration
of the zero algebroid consists of the constant simplices of `ℝ`, and the full smooth integration of
`T ℝ` consists of all smooth simplices of `ℝ`. The edge `γ(t) = t` over the point starts at the
image of the vertex `0` of the zero algebroid. The image of an edge of the zero algebroid is
constant, so its two vertices are equal. But the vertices `0` and `1` of `γ` are different.

This argument uses only the vertices of `γ`. So it remains valid after the composition with a map
`j : Int(T ℝ) ⟶ Z` which is injective on the vertices.

**The Kan replacement.** The functor `I` in the proposition is the composition `I = R ∘ Int` of full
smooth integration with the internal Kan replacement `R = Ex^∞` of simplicial sheaves. There is a
natural map `ρ : S ⟶ R(S)`. The proof in the paper uses two properties of `R`. It does not change
the constant simplicial sheaves, because the subdivisions of the simplices are nonempty and
connected, and it does not change the vertices. The functor `R` is not constructed in this file.
Instead, the theorem `not_isLocalFibration_replacement` holds for all functors `R` on the category
of the simplicial sheaves with a natural map `ρ : S ⟶ R(S)` which is an isomorphism for the constant
simplicial sheaves and a monomorphism on the vertices.

## Main definitions

* `smoothVertexEquiv`, `smoothVerticesIso`: the vertices of the smooth simplices of `M` are the
  smooth maps to `M`.
* `sheafIntegrationConstantIso`: the full smooth integration of the zero algebroid is a constant
  simplicial sheaf.

## Main results

* `isConnectiveFibration_zeroToTangent`, `exists_forall_linearPart_zeroToTangent_ne`: the morphism
  `0 → T ℝ` is a fibration in the connective convention, and it is not surjective in the homological
  degree `0`. By `exists_linearPart_zeroToTangent_eq_of_ne` it is surjective in all other degrees.
* `not_hasLocalHornFillers_zeroToTangent_comp`: for each map `j` which is injective on the vertices
  the map `Int(0) ⟶ Int(T ℝ) ⟶ Z` does not have local fillers for the horn `Λ^0[1]`.
* `not_isLocalFibration_zeroToTangent`, `not_isLocalFibration_of_comp_eq`: the map
  `Int(0) ⟶ Int(T ℝ)` of simplicial presheaves is not a local fibration, and the same holds for
  replacements of the two simplicial presheaves.
* `not_isLocalFibration_replacement`: the morphism `R(Int(0)) ⟶ R(Int(T ℝ))` of simplicial sheaves
  is not a local fibration, for functors `R` as above.
* `isSheaf_smoothMaps`: the presheaf of the smooth maps to a manifold is a sheaf.
* `exists_isConnectiveFibration_not_isLocalFibration`: **Proposition 4.6** for full smooth
  integration and for its compositions with the functors `R` as above.
-/

@[expose] public section

open CategoryTheory HolFol Opposite Set
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.TestOpen
open GlobalResolutions.Kernel.CE
open GlobalResolutions.SimplicialPresheaf
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions

universe u

/-! ### The morphism from the zero algebroid to the tangent algebroid -/

section Inclusion

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- The morphism `0 → T M` is a fibration in the connective convention. -/
theorem isConnectiveFibration_zeroToTangent :
    LInfAlgebroidCat.IsConnectiveFibration (zeroToTangent I M) :=
  ⟨isStrict_zeroToTangent, fun _ hi _ hy => exists_linearPart_zeroToTangent_eq hi hy⟩

end Inclusion

/-- The morphism `0 → T ℝ` is not surjective in the homological degree `0`: the derivation `d/dx` is
not in its image. -/
theorem exists_forall_linearPart_zeroToTangent_ne :
    ∃ y ∈ (tangentAlgebroid 𝓘(ℝ, ℝ) ℝ).dg.gr (-1), ∀ x : (zeroAlgebroid 𝓘(ℝ, ℝ) ℝ).carrier,
      LInfHom.linearPart (zeroToTangent 𝓘(ℝ, ℝ) ℝ) x ≠ y := by
  refine ⟨⟨RealLine.ddx, Submodule.mem_top⟩, DGModule.mem_ofDerivations_gr.mpr (.inl rfl),
    fun x h => ?_⟩
  rw [Subsingleton.elim x 0, map_zero] at h
  have h₀ : (0 : Derivation ℝ RealLine.Functions RealLine.Functions) = RealLine.ddx :=
    congrArg Subtype.val h
  have h₁ := (congrArg (fun D => D RealLine.coordinate) h₀).trans RealLine.ddx_coordinate
  exact one_ne_zero (congrArg (fun f : RealLine.Functions => f 0) h₁).symm

/-! ### The failure of path lifting -/

section Edge

/-- **The failure of local path lifting.** Let `j : Int(T ℝ) ⟶ Z` be a map of simplicial presheaves
which is injective on the vertices over the point, for example a map which is injective on the
vertices over each `U`. Then the composition of `Int(0) ⟶ Int(T ℝ)` with `j` does not have local
fillers for the horn `Λ^0[1]`. The horn without a filler lies over the point: it is the vertex `0`
of `Int(0)` together with the image in `Z` of the edge `γ(t) = t` of `Int(T ℝ)`. -/
theorem not_hasLocalHornFillers_zeroToTangent_comp {Z : TestOpenᵒᵖ ⥤ SSet.{0}}
    (j : (integration (tangentAlgebroid 𝓘(ℝ, ℝ) ℝ)).left.toFunctor ⟶ Z)
    (hj : Function.Injective ((j.app (op point)).app (op ⦋0⦌))) :
    ¬ HasLocalHornFillers (integrationZeroToTangent ≫ j) 1 0 := fun h =>
  not_hasLiftingProperty_zeroToTangent_comp (j.app (op point)) hj h.hasLiftingProperty_point

/-- The case `j = id`: the map `Int(0) ⟶ Int(T ℝ)` does not have local fillers for the horn
`Λ^0[1]`. -/
theorem not_hasLocalHornFillers_zeroToTangent :
    ¬ HasLocalHornFillers integrationZeroToTangent 1 0 := by
  have h := not_hasLocalHornFillers_zeroToTangent_comp (𝟙 _) fun _ _ h => h
  rwa [Category.comp_id] at h

/-- The map `Int(0) ⟶ Int(T ℝ)` is not a local fibration. -/
theorem not_isLocalFibration_zeroToTangent : ¬ IsLocalFibration integrationZeroToTangent :=
  fun h => not_hasLocalHornFillers_zeroToTangent (h 0 0)

/-- **Replacements of the two simplicial presheaves.** Let `e : Int(0) ≅ X'` be an isomorphism, let
`j : Int(T ℝ) ⟶ Y'` be a map which is injective on the vertices over the point, and let
`g : X' ⟶ Y'` be a map with `g ∘ e = j ∘ Int(0 → T ℝ)`. Then `g` is not a local fibration. -/
theorem not_isLocalFibration_of_comp_eq {X' Y' : TestOpenᵒᵖ ⥤ SSet.{0}}
    (e : (integration (zeroAlgebroid 𝓘(ℝ, ℝ) ℝ)).left.toFunctor ≅ X')
    (j : (integration (tangentAlgebroid 𝓘(ℝ, ℝ) ℝ)).left.toFunctor ⟶ Y')
    (hj : Function.Injective ((j.app (op point)).app (op ⦋0⦌))) {g : X' ⟶ Y'}
    (h : e.hom ≫ g = integrationZeroToTangent ≫ j) : ¬ IsLocalFibration g := fun hg =>
  not_hasLocalHornFillers_zeroToTangent_comp j hj
    (h ▸ (hasLocalLifts_iso_comp_iff e g).mpr (hg 0 0))

end Edge

/-! ### Simplicial sheaves and the Kan replacement -/

section SmoothMaps

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

variable (I M) in
/-- A vertex over `U` of the smooth simplices of `M` is the same as a smooth map from `U` to `M`. -/
def smoothVertexEquiv (U : TestOpen) :
    SmoothSimplex I M U 0 ≃ C^∞⟮𝓘(ℝ, Fin U.dim → ℝ), U.domain; I, M⟯ where
  toFun σ := ⟨fun x => σ.1 x center, σ.2.contMDiff_center⟩
  invFun y := ⟨fun x _ => y x, .of_vertex 0 y⟩
  left_inv σ := Subtype.ext <| funext fun x => funext fun _ =>
    congrArg (σ.1 x) (Subsingleton.elim _ _)
  right_inv _ := rfl

variable (I M) in
/-- The presheaf of the vertices of the smooth simplices of `M` is isomorphic to the presheaf of the
smooth maps to `M`. -/
def smoothVerticesIso : (smoothSimplices I M).toFunctor.flip.obj (op ⦋0⦌) ≅ smoothMaps I M :=
  NatIso.ofComponents (fun U => (smoothVertexEquiv I M (unop U)).toIso) fun {U _} φ =>
    ConcreteCategory.hom_ext _ _ fun (σ : SmoothSimplex I M (unop U) 0) =>
      ContMDiffMap.ext fun x => pull_smoothSimplices_apply φ.unop σ x center

/-- **The presheaf `U ↦ C^∞(U, M)` is a sheaf.** No condition on the dimension of `M`, on its
topology or on the transition maps of its atlas is needed. -/
theorem isSheaf_smoothMaps : Presheaf.IsSheaf testTopology (smoothMaps I M) :=
  (Presheaf.isSheaf_of_iso_iff (smoothVerticesIso I M)).mp (isSheaf_smoothSimplices 0)

end SmoothMaps

section Constant

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable (I M) in
/-- **The full smooth integration of the zero algebroid is a constant simplicial sheaf.** It is
isomorphic to the constant simplicial sheaf `c(yM)` of the sheaf `yM` with `yM(U) = C^∞(U, M)`. This
is the isomorphism `integrationConstantIso` in the category of the simplicial sheaves. -/
def sheafIntegrationConstantIso : (sheafIntegrationFunctor I M).obj (zeroAlgebroid I M) ≅
    (SimplicialObject.const _).obj ⟨smoothMaps I M, isSheaf_smoothMaps⟩ :=
  SimplicialSheaf.fullyFaithfulSections.preimageIso
    { hom := Hom.toNatTrans (integrationConstantIso (zeroAlgebroid I M)).hom.left
      inv := Hom.toNatTrans (integrationConstantIso (zeroAlgebroid I M)).inv.left
      hom_inv_id := congrArg (fun f => Hom.toNatTrans (CommaMorphism.left f))
        (integrationConstantIso (zeroAlgebroid I M)).hom_inv_id
      inv_hom_id := congrArg (fun f => Hom.toNatTrans (CommaMorphism.left f))
        (integrationConstantIso (zeroAlgebroid I M)).inv_hom_id }

end Constant

section Replacement

/-- A monomorphism of sheaves of sets is injective on the sections over each `U`. -/
private theorem injective_app_of_mono {F G : Sheaf testTopology (Type u)} {f : F ⟶ G} (hf : Mono f)
    (U : TestOpen) : Function.Injective (f.hom.app (op U)) := by
  have : Mono ((sheafToPresheaf testTopology (Type u)).map f) := inferInstance
  exact (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp this (op U))

/-- **The failure after the Kan replacement.** Let `R` be a functor on the category of the
simplicial sheaves with a natural map `ρ : S ⟶ R(S)`. Suppose that `ρ` is an isomorphism for the
constant simplicial sheaves, and that `ρ` is a monomorphism on the sheaves of the vertices. Then the
morphism `R(Int(0)) ⟶ R(Int(T ℝ))` is not a local fibration. The internal Kan replacement
`R = Ex^∞` of the paper does not change the constant simplicial sheaves and the vertices, so it has
these two properties. -/
theorem not_isLocalFibration_replacement (R : SimplicialSheaf.{0} ⥤ SimplicialSheaf.{0})
    (ρ : 𝟭 _ ⟶ R)
    (hρ : ∀ F : SmoothSheaf.{0}, IsIso (ρ.app ((SimplicialObject.const _).obj F)))
    (hρ₀ : ∀ S, Mono ((ρ.app S).app (op ⦋0⦌))) :
    ¬ SimplicialSheaf.IsLocalFibration
      ((sheafIntegrationFunctor 𝓘(ℝ, ℝ) ℝ ⋙ R).map (zeroToTangent 𝓘(ℝ, ℝ) ℝ)) := by
  have h₀ : IsIso (ρ.app ((sheafIntegrationFunctor 𝓘(ℝ, ℝ) ℝ).obj (zeroAlgebroid 𝓘(ℝ, ℝ) ℝ))) :=
    (NatTrans.isIso_app_iff_of_iso ρ (sheafIntegrationConstantIso 𝓘(ℝ, ℝ) ℝ)).mpr (hρ _)
  have h₁ := hρ₀ ((sheafIntegrationFunctor 𝓘(ℝ, ℝ) ℝ).obj (tangentAlgebroid 𝓘(ℝ, ℝ) ℝ))
  rw [SimplicialSheaf.isLocalFibration_iff_sections]
  exact not_isLocalFibration_of_comp_eq
    (SimplicialSheaf.sections.mapIso (@asIso _ _ _ _ (ρ.app _) h₀))
    (SimplicialSheaf.sections.map (ρ.app _)) (injective_app_of_mono h₁ point)
    ((SimplicialSheaf.sections.map_comp _ _).symm.trans <|
      (congrArg SimplicialSheaf.sections.map (ρ.naturality ((sheafIntegrationFunctor 𝓘(ℝ, ℝ) ℝ).map
        (zeroToTangent 𝓘(ℝ, ℝ) ℝ))).symm).trans (SimplicialSheaf.sections.map_comp _ _))

/-- **Proposition 4.6: integration does not preserve the fibrations of the connective convention.**
There are geometric resolutions `X` and `Y` of modules of derivations of `C^∞(ℝ)` and a morphism
`F : X ⟶ Y` with the following properties. The morphism `F` is a fibration in the connective
convention: it is strict and surjective in the positive homological degrees. The morphism
`Int(F) : Int(X) ⟶ Int(Y)` of simplicial sheaves is not a local fibration. Let `R` be a
functor on the category of the simplicial sheaves with a natural map `ρ : S ⟶ R(S)`, which is an
isomorphism for the constant simplicial sheaves and a monomorphism on the vertices. Then `R(Int(F))`
is not a local fibration either.

In the paper `R` is the internal Kan replacement `Ex^∞`, and the proposition is the assertion for
the functor `I = R ∘ Int`. This functor `R` is not constructed here. The proof in the paper uses
only the two properties of `R` in the statement. -/
theorem exists_isConnectiveFibration_not_isLocalFibration :
    ∃ (X Y : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯)) (F : X ⟶ Y),
      IsGeometricResolution ⊥ X ∧ IsGeometricResolution ⊤ Y ∧
        LInfAlgebroidCat.IsConnectiveFibration F ∧
        ¬ SimplicialSheaf.IsLocalFibration ((sheafIntegrationFunctor 𝓘(ℝ, ℝ) ℝ).map F) ∧
          ∀ (R : SimplicialSheaf.{0} ⥤ SimplicialSheaf.{0}) (ρ : 𝟭 _ ⟶ R),
            (∀ S : SmoothSheaf.{0}, IsIso (ρ.app ((SimplicialObject.const _).obj S))) →
              (∀ S, Mono ((ρ.app S).app (op ⦋0⦌))) →
                ¬ SimplicialSheaf.IsLocalFibration
                  ((sheafIntegrationFunctor 𝓘(ℝ, ℝ) ℝ ⋙ R).map F) :=
  ⟨_, _, zeroToTangent 𝓘(ℝ, ℝ) ℝ, isGeometricResolution_zeroAlgebroid,
    isGeometricResolution_tangentAlgebroid, isConnectiveFibration_zeroToTangent,
    fun h => not_isLocalFibration_zeroToTangent
      ((SimplicialSheaf.isLocalFibration_iff_sections _).mp h),
    not_isLocalFibration_replacement⟩

end Replacement

end GlobalResolutions
