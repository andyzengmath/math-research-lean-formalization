module

public import GlobalResolutions.SheafCochains

/-!
# Representations up to homotopy of simplicial presheaves

Let `S` be a presheaf of simplicial sets over `M` on the category of open subsets of the spaces
`ℝ^d`. A representation up to homotopy of `S`, in the sense of sheaves, consists of a graded vector
bundle `V` on `M`, which is bounded and has constant finite rank in each degree, and of a cochain
`r = ∑_{p ≥ 0} r_p` of total degree one. It assigns to each
`p`-simplex `σ` over `U` a smooth map `r_p(σ)` of vector bundles over `U`, from the pull-back of `V`
along the last vertex `U → M` of `σ` to the pull-back of `V` along the first vertex, naturally in
`U`. The Maurer–Cartan equation `δ r + r ⋆ r = 0` holds, `r` is strictly unital, and for each edge
`σ` over `U` the map `r_1(σ)` is a quasi-isomorphism on the fibres over each point of `U`. The
morphisms of degree `m` are the normalized cochains `α` of total degree `m` in the sense of sheaves,
with the differential `D α = δ α + r_B ⋆ α - (-1)^m α ⋆ r_A`. They form a dg category. This is the
dg category `Rep_sm^perf(S)` of the paper (Definition 7.2 and Proposition 7.3). The words "in the
sense of sheaves" refer to the test manifolds `U`. The dg category `Rep_sh^perf(S)` of Section 7.3,
whose complexes of morphisms are sheafified over the open subsets of `M`, is the dg category on
`RepSh S` in the file `SheafifiedRepresentations`.

The values on the simplices over the point define a dg functor from this dg category to the dg
category of the representations of the smooth simplicial set of `S`. We show that it is an
isomorphism of dg categories and that it is compatible with pull-backs. So the homotopy invariance
of representations of smooth simplicial sets implies Theorem 8.3 in the sense of sheaves: a morphism
`f : X → Y` with a homotopy inverse, relative to the constant simplices on the vertices, induces a
quasi-equivalence `f^*` of the dg categories of representations up to homotopy.

The hypotheses are homotopies of simplicial presheaves. Theorem 5.2, see
`GlobalResolutions.coherent_geometric_resolutions`, gives edges in the mapping spaces of
`L∞`-morphisms. Full smooth integration is a simplicial functor (Theorem 5.3, see
`GlobalResolutions.SimplicialIntegration`), so it sends these edges to homotopies over `M`. In this
way Corollaries 8.4 and 8.5 are proved in `GlobalResolutions.IntegrationInvariance`.

## Main definitions

* `SheafRep`: representations up to homotopy of a simplicial presheaf, in the sense of sheaves.
* `SheafRep.D`, `SheafRep.homComplex`: the twisted differential and the complex of morphisms.
* The instance of `DGCategory ℝ (SheafRep S)`: the dg category of representations.
* `SheafRep.toRepFunctor`: the comparison with the representations of the smooth simplicial set.
* `SheafRep.pullback`, `SheafRep.pullbackFunctor`: the pull-back of representations.
* `SheafRep.IsRegular`: the representations such that the cohomology of the fibres, with the
  internal differential, has locally constant dimension.

## Main results

* `SheafRep.isIsomorphism_toRepFunctor`: the comparison is an isomorphism of dg categories.
* `SheafRep.pullbackFunctor_comp_toRepFunctor`: it is compatible with pull-backs.
* `SheafRep.pullbackFunctor_id`, `SheafRep.pullbackFunctor_comp`: the pull-back is functorial.
* `SheafRep.homotopyEquivalences_pullback`, `SheafRep.isQuasiEquivalence_pullback`,
  `SheafRep.isQuasiEquivalence_pullback_regular`: Theorem 8.3 on the complexes of morphisms, on the
  dg categories, and on the full subcategories of the regular representations.
-/

@[expose] public section

open CategoryTheory HomologicalComplex Opposite
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions

open Kernel.Bar (TestOpen)
open Kernel.Bar.TestOpen GradedBundle BundleCochain SimplicialPresheaf

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A representation up to homotopy of the simplicial presheaf `S` over `M`, in the sense of
sheaves. The cochain `r = ∑_p r_p` assigns to each `p`-simplex `σ` over an open subset `U` of some
`ℝ^d` a smooth map `r_p(σ)` of vector bundles over `U`, from the pull-back of `V` along the last
vertex of `σ` to the pull-back of `V` along the first vertex, naturally in `U`. -/
structure SheafRep (S : SimplicialPresheaf.{u} I M) where
  /-- The graded vector bundle `V` on `M`. It is bounded, and its rank in each degree is finite and
  constant. -/
  bundle : GradedBundle.{v} I M
  /-- The cochain `r = ∑_p r_p` with values in the endomorphisms of `V`. -/
  r : Family S bundle bundle
  /-- The maps `r(σ)` are smooth maps of vector bundles, and they are natural in `U`. -/
  mem_cochains : r ∈ cochains S bundle bundle
  /-- The cochain `r` has the total degree one: the values on `p`-simplices have the internal degree
  `1 - p`. -/
  degree : r.HasDegree 1
  /-- The Maurer–Cartan equation `δ r + r ⋆ r = 0`. -/
  maurerCartan : r.differential + r.conv r = 0
  /-- Strict unitality, for each parameter: `r_1(s_0 x) = id`, and `r_p(s_i σ) = 0` for `p ≥ 2`. -/
  unital : ∀ (U : TestOpen) (t : U.domain), (r.atParameter t).IsStrictlyUnital
  /-- For each edge `σ` over `U` and each `t ∈ U` the map `r_1(σ)_t` is a quasi-isomorphism from the
  fibre at the last vertex to the fibre at the first vertex. -/
  quasiIso : ∀ (U : TestOpen) (t : U.domain), (r.atParameter t).IsQuasiIsoOnEdges

namespace SheafRep

variable {S T R : SimplicialPresheaf.{u} I M} {U : TestOpen}

/-- The representation of the simplicial set of the simplices over `U` which belongs to a parameter
`t ∈ U`. -/
def atParameter (A : SheafRep.{u, v} S) (t : U.domain) : Rep.{u, v} (S.atParameter t) where
  bundle := A.bundle
  r := A.r.atParameter t
  smooth := A.r.isSmooth_atParameter t
  degree := A.degree U t
  maurerCartan := congrArg (fun a => Family.atParameter a t) A.maurerCartan
  unital := A.unital U t
  quasiIso := A.quasiIso U t

section Differential

variable (A B : SheafRep.{u, v} S)

/-- The differential `D α = δ α + r_B ⋆ α - (-1)^m α ⋆ r_A` on the families `α` of total degree `m`
of linear maps from the bundle of `A` to the bundle of `B`. -/
def D (m : ℤ) : Family S A.bundle B.bundle →ₗ[ℝ] Family S A.bundle B.bundle where
  toFun α := α.differential + B.r.conv α - koszul m • α.conv A.r
  map_add' α β := Family.ext_parameter fun _ t =>
    map_add (Rep.D (A.atParameter t) (B.atParameter t) m) (α.atParameter t) (β.atParameter t)
  map_smul' c α := Family.ext_parameter fun _ t =>
    map_smul (Rep.D (A.atParameter t) (B.atParameter t) m) c (α.atParameter t)

/-- The formula for the twisted differential. -/
theorem D_apply (m : ℤ) (α : Family S A.bundle B.bundle) :
    D A B m α = α.differential + B.r.conv α - koszul m • α.conv A.r := rfl

/-- For each parameter `t` the differential is that of the representations which belong to `t`. -/
theorem atParameter_D (m : ℤ) (α : Family S A.bundle B.bundle) (t : U.domain) :
    (D A B m α).atParameter t = Rep.D (A.atParameter t) (B.atParameter t) m (α.atParameter t) :=
  rfl

variable {A B} {C : SheafRep.{u, v} S} {m n : ℤ}

/-- The differential preserves the cochains in the sense of sheaves which are normalized, and it
raises the total degree by one. -/
theorem D_mem_morphisms {α : Family S A.bundle B.bundle}
    (hα : α ∈ morphisms S A.bundle B.bundle m) :
    D A B m α ∈ morphisms S A.bundle B.bundle (m + 1) := by
  refine (mem_morphisms_iff_atParameter ?_).mpr fun U t => Rep.D_mem_morphisms
    (A := A.atParameter t) (B := B.atParameter t) ((mem_morphisms_iff_atParameter hα.1).mp hα U t)
  exact sub_mem (add_mem (Family.differential_mem_cochains hα.1)
    (Family.conv_mem_cochains B.mem_cochains hα.1))
      (zsmul_mem (Family.conv_mem_cochains hα.1 A.mem_cochains) _)

/-- The square of `D` is zero. -/
theorem D_D {α : Family S A.bundle B.bundle} (hα : α.HasDegree m) :
    D A B (m + 1) (D A B m α) = 0 :=
  Family.ext_parameter fun U t => Rep.D_D (A := A.atParameter t) (B := B.atParameter t) (hα U t)

/-- The Leibniz rule for `D`. -/
theorem D_conv {β : Family S B.bundle C.bundle} (hβ : β.HasDegree m)
    (α : Family S A.bundle B.bundle) :
    D A C (m + n) (β.conv α) = (D B C m β).conv α + koszul m • β.conv (D A B n α) :=
  Family.ext_parameter fun U t => Rep.D_conv (A := A.atParameter t) (B := B.atParameter t)
    (C := C.atParameter t) (hβ U t) (α.atParameter t)

end Differential

section Complex

variable (A B : SheafRep.{u, v} S) {m n : ℤ}

/-- The complex of the morphisms from `A` to `B`. The morphisms of degree `m` are the normalized
cochains of total degree `m` in the sense of sheaves, and the differential is `D`. -/
def homComplex : CochainComplex (ModuleCat.{max u v} ℝ) ℤ where
  X m := ModuleCat.of ℝ (morphisms S A.bundle B.bundle m)
  d m n := if h : m + 1 = n then ModuleCat.ofHom
    ((D A B m).restrict fun _ hα => h ▸ D_mem_morphisms hα) else 0
  shape _ _ h := dite_eq_right h
  d_comp_d' i j k hij hjk := by
    obtain rfl : i + 1 = j := hij
    obtain rfl : i + 1 + 1 = k := hjk
    rw [dite_eq_left rfl, dite_eq_left rfl]
    exact ModuleCat.hom_ext (LinearMap.ext fun α => Subtype.ext (D_D α.2.2.2))

variable {A B}

/-- The differential of the complex of morphisms is `D`. -/
theorem homComplex_d_apply (h : m + 1 = n) (α : (homComplex A B).X m) :
    ((homComplex A B).d m n α).1 = D A B m α.1 := by
  change ((if h : m + 1 = n then ModuleCat.ofHom
    ((D A B m).restrict fun _ hα => h ▸ D_mem_morphisms hα) else 0 :
      ModuleCat.of ℝ (morphisms S A.bundle B.bundle m) ⟶
        ModuleCat.of ℝ (morphisms S A.bundle B.bundle n)) α).1 = _
  rw [dite_eq_left h]
  rfl

/-- The representations up to homotopy of the simplicial presheaf `S`, in the sense of sheaves, form
a dg category over `ℝ`. The composition is the product of cochains. -/
instance : DGCategory.{max u v} ℝ (SheafRep.{u, v} S) where
  homComplex := homComplex
  comp {A B C m n l} h := LinearMap.mk₂ ℝ
    (fun (β : morphisms S B.bundle C.bundle m) (α : morphisms S A.bundle B.bundle n) =>
      (⟨β.1.conv α.1, h ▸ SimplicialPresheaf.conv_mem_morphisms β.2 α.2⟩ :
        morphisms S A.bundle C.bundle l))
    (fun _ _ _ => Subtype.ext (Family.add_conv _ _ _))
    (fun _ _ _ => Subtype.ext (Family.smul_conv _ _ _))
    (fun _ _ _ => Subtype.ext (Family.conv_add _ _ _))
    (fun _ _ _ => Subtype.ext (Family.conv_smul _ _ _))
  one _ := (⟨Family.one S _, SimplicialPresheaf.one_mem_morphisms⟩ : morphisms S _ _ 0)
  assoc _ _ _ := Subtype.ext (Family.conv_assoc _ _ _)
  one_comp _ := Subtype.ext (Family.one_conv _)
  comp_one _ := Subtype.ext (Family.conv_one _)
  leibniz {A B C m n} β α := by
    refine Subtype.ext ((homComplex_d_apply rfl _).trans ((D_conv β.2.2.2 α.1).trans ?_))
    exact congrArg₂ (fun x y => Family.conv x α.1 + koszul m • β.1.conv y)
      (homComplex_d_apply rfl β).symm (homComplex_d_apply rfl α).symm

end Complex

section Comparison

/-- The representation of the smooth simplicial set of `S` which consists of the values of `r` on
the simplices over the point. -/
abbrev toRep (A : SheafRep.{u, v} S) : Rep.{u, v} S.toSmoothSimplicialSet where
  bundle := A.bundle
  r := A.r.pointValues
  smooth := A.mem_cochains.1.pointValues A.mem_cochains.2
  degree := A.mem_cochains.2.hasDegree_iff.mp A.degree
  maurerCartan := by
    rw [← Family.pointValues_differential, ← Family.pointValues_conv]
    exact congrArg Family.pointValues A.maurerCartan
  unital := ⟨(A.unital point origin).edge, (A.unital point origin).higher⟩
  quasiIso := A.quasiIso point origin

/-- The representation of `S` in the sense of sheaves which belongs to a representation of the
smooth simplicial set of `S`. For a simplex `σ` over `U` and `t ∈ U` its value is `r(t^* σ)`. -/
def ofRep (A : Rep.{u, v} S.toSmoothSimplicialSet) : SheafRep.{u, v} S where
  bundle := A.bundle
  r := Family.ofValues A.r
  mem_cochains := ⟨A.smooth.ofValues, Family.isNatural_ofValues A.r⟩
  degree := (Family.isNatural_ofValues A.r).hasDegree_iff.mpr
    ((Family.pointValues_ofValues A.r).symm ▸ A.degree)
  maurerCartan := Family.ext_parameter fun U t => by
    change BundleCochain.differential ((Family.ofValues A.r).atParameter t) +
      (Family.ofValues A.r).atParameter t ⋆ (Family.ofValues A.r).atParameter t = 0
    rw [(Family.isNatural_ofValues A.r).atParameter_eq, Family.pointValues_ofValues]
    exact (Rep.pullback (S.evalMap t) A).maurerCartan
  unital U t := by
    rw [(Family.isNatural_ofValues A.r).atParameter_eq, Family.pointValues_ofValues]
    exact A.unital.pullback _
  quasiIso U t := by
    rw [(Family.isNatural_ofValues A.r).atParameter_eq, Family.pointValues_ofValues]
    exact A.quasiIso.pullback _

private theorem rep_ext {S' : SmoothSimplicialSet.{u} I M} {A B : Rep.{u, v} S'}
    (h : A.bundle = B.bundle) (h' : HEq A.r B.r) : A = B := by
  obtain ⟨V, r, _, _, _, _, _⟩ := A
  obtain ⟨V', r', _, _, _, _, _⟩ := B
  obtain rfl : V = V' := h
  obtain rfl : r = r' := eq_of_heq h'
  rfl

private theorem sheafRep_ext {A B : SheafRep.{u, v} S} (h : A.bundle = B.bundle)
    (h' : HEq A.r B.r) : A = B := by
  obtain ⟨V, r, _, _, _, _, _⟩ := A
  obtain ⟨V', r', _, _, _, _, _⟩ := B
  obtain rfl : V = V' := h
  obtain rfl : r = r' := eq_of_heq h'
  rfl

/-- The comparison is a bijection on objects: `ofRep` is a right inverse. -/
theorem toRep_ofRep (A : Rep.{u, v} S.toSmoothSimplicialSet) : (ofRep A).toRep = A :=
  rep_ext rfl (heq_of_eq (Family.pointValues_ofValues A.r))

/-- The comparison is a bijection on objects: `ofRep` is a left inverse. -/
theorem ofRep_toRep (A : SheafRep.{u, v} S) : ofRep A.toRep = A :=
  sheafRep_ext rfl (heq_of_eq A.mem_cochains.2.ofValues_pointValues)

variable {A B : SheafRep.{u, v} S}

/-- The values on the simplices over the point are compatible with the twisted differentials. -/
theorem pointValues_D (m : ℤ) (α : Family S A.bundle B.bundle) :
    (D A B m α).pointValues = Rep.D A.toRep B.toRep m α.pointValues := by
  rw [Rep.D_apply, ← Family.pointValues_differential]
  rfl

variable (S) in
/-- The comparison of the representations of `S` in the sense of sheaves with the representations of
the smooth simplicial set of `S`, as a dg functor. It assigns to a cochain its values on the
simplices over the point. -/
def toRepFunctor : DGFunctor ℝ (SheafRep.{u, v} S) (Rep.{u, v} S.toSmoothSimplicialSet) where
  obj := toRep
  map A B :=
    { f := fun m => ModuleCat.ofHom (morphismsEquiv S A.bundle B.bundle m).toLinearMap
      comm' := by
        rintro m _ rfl
        refine ModuleCat.hom_ext (LinearMap.ext fun α => Subtype.ext ?_)
        refine (Rep.homComplex_d_apply rfl _).trans ((pointValues_D m α.1).symm.trans ?_)
        exact congrArg Family.pointValues (homComplex_d_apply rfl α).symm }
  map_one _ := Subtype.ext Family.pointValues_one
  map_comp _ _ _ := rfl

/-- The dg category of the representations of `S` in the sense of sheaves is isomorphic to the dg
category of the representations of the smooth simplicial set of `S`. -/
theorem isIsomorphism_toRepFunctor : (toRepFunctor.{u, v} S).IsIsomorphism where
  bijective_obj := ⟨Function.LeftInverse.injective (g := ofRep) ofRep_toRep,
    Function.RightInverse.surjective (g := ofRep) toRep_ofRep⟩
  isIso_map A B := by
    have (m : ℤ) : IsIso (((toRepFunctor S).map A B).f m) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (morphismsEquiv S A.bundle B.bundle m).bijective
    exact HomologicalComplex.Hom.isIso_of_components _

end Comparison

section Pullback

variable (f : S ⟶ T)

/-- The pull-back `f^* A` of a representation `A` of `T` along a morphism `f : S → T` of simplicial
presheaves over `M`. It has the same graded vector bundle as `A`, and its cochain is `f^* r_A`. -/
abbrev pullback (A : SheafRep.{u, v} T) : SheafRep.{u, v} S where
  bundle := A.bundle
  r := A.r.pullback f
  mem_cochains := Family.pullback_mem_cochains f A.mem_cochains
  degree U t := pullback_mem_grade _ (Hom.atParameter f t).base_map (A.degree U t)
  maurerCartan := Family.ext_parameter fun _ t =>
    (Rep.pullback (Hom.atParameter f t) (A.atParameter t)).maurerCartan
  unital U t := (A.unital U t).pullback (Hom.atParameter f t).base_map
  quasiIso U t := (A.quasiIso U t).pullback (Hom.atParameter f t).base_map

variable {A B : SheafRep.{u, v} T}

/-- The pull-back of families is compatible with the twisted differentials. -/
theorem pullback_D (m : ℤ) (α : Family T A.bundle B.bundle) :
    (D A B m α).pullback f = D (pullback f A) (pullback f B) m (α.pullback f) :=
  Family.ext_parameter fun _ t => Rep.pullback_D (A := A.atParameter t) (B := B.atParameter t)
    (Hom.atParameter f t) m (α.atParameter t)

/-- The pull-back `f^*` as a dg functor from the representations of `T` to the representations of
`S`, in the sense of sheaves. -/
def pullbackFunctor : DGFunctor ℝ (SheafRep.{u, v} T) (SheafRep.{u, v} S) where
  obj := pullback f
  map A B :=
    { f := fun m => ModuleCat.ofHom
        { toFun := fun α : morphisms T A.bundle B.bundle m =>
            (⟨α.1.pullback f, SimplicialPresheaf.pullback_mem_morphisms f α.2⟩ :
              morphisms S A.bundle B.bundle m)
          map_add' := fun _ _ => Subtype.ext (Family.pullback_add f _ _)
          map_smul' := fun _ _ => Subtype.ext (Family.pullback_smul _ f _) }
      comm' := by
        rintro m _ rfl
        refine ModuleCat.hom_ext (LinearMap.ext fun α => Subtype.ext ?_)
        refine (homComplex_d_apply rfl _).trans ((pullback_D f m α.1).symm.trans ?_)
        exact congrArg _ (homComplex_d_apply rfl α).symm }
  map_one _ := Subtype.ext (Family.pullback_one f)
  map_comp _ _ _ := Subtype.ext (Family.pullback_conv f _ _)

/-- The pull-back along the identity is the identity functor. -/
theorem pullbackFunctor_id :
    pullbackFunctor (𝟙 S) = DGFunctor.id ℝ (SheafRep.{u, v} S) :=
  DGFunctor.ext_of_heq (fun _ => rfl) fun _ _ _ _ => HEq.rfl

/-- Two representations on the same graded bundle are equal if their families `r` are equal. -/
private theorem mk_congr {V : GradedBundle.{v} I M} {r r' : Family S V V} (h : r = r')
    (h₁ : r ∈ cochains S V V) (h₂ : r.HasDegree 1) (h₃ : r.differential + r.conv r = 0)
    (h₄ : ∀ (U : TestOpen) (t : U.domain), (r.atParameter t).IsStrictlyUnital)
    (h₅ : ∀ (U : TestOpen) (t : U.domain), (r.atParameter t).IsQuasiIsoOnEdges) :
    (⟨V, r, h₁, h₂, h₃, h₄, h₅⟩ : SheafRep.{u, v} S) =
      ⟨V, r', h ▸ h₁, h ▸ h₂, h ▸ h₃, h ▸ h₄, h ▸ h₅⟩ := by
  subst h
  rfl

/-- The pull-back of representations along a composition. -/
theorem pullback_comp (g : T ⟶ R) (A : SheafRep.{u, v} R) :
    pullback (f ≫ g) A = pullback f (pullback g A) :=
  mk_congr (Family.pullback_comp f g A.r) _ _ _ _ _

/-- The pull-back along a composition is the composition of the pull-backs. -/
theorem pullbackFunctor_comp (g : T ⟶ R) :
    (pullbackFunctor (f ≫ g) : DGFunctor ℝ (SheafRep.{u, v} R) (SheafRep.{u, v} S)) =
      (pullbackFunctor g).comp (pullbackFunctor f) :=
  DGFunctor.ext_of_heq (pullback_comp f g) fun _ _ _ α =>
    heq_of_eq (Subtype.ext (Family.pullback_comp f g α.1))

/-- The comparison is compatible with the pull-back of representations. -/
theorem toRep_pullback (A : SheafRep.{u, v} T) :
    (pullback f A).toRep = Rep.pullback (toSmooth.map f) A.toRep := rfl

/-- The comparison with the representations of smooth simplicial sets is compatible with the dg
functors of pull-back. -/
theorem pullbackFunctor_comp_toRepFunctor :
    (pullbackFunctor.{u, v} f).comp (toRepFunctor S) =
      (toRepFunctor T).comp (Rep.pullbackFunctor (toSmooth.map f)) :=
  DGFunctor.ext_of_heq (fun _ => rfl) fun _ _ _ _ => HEq.rfl

end Pullback

section Invariance

variable {X Y : SimplicialPresheaf.{u} I M} {f : X ⟶ Y} {g : Y ⟶ X}
  (h : RelativeHomotopy (g ≫ f) (𝟙 Y)) (h' : RelativeHomotopy (f ≫ g) (𝟙 X))

include h h' in
/-- Theorem 8.3 in the sense of sheaves, on morphisms. Let `f : X → Y` and `g : Y → X` be morphisms
of simplicial presheaves over `M`, with homotopies from `g ≫ f` and from `f ≫ g` to the identities,
relative to the constant simplices on the vertices. Then for all representations `A` and `B` of `Y`
the pull-back is a chain homotopy equivalence from the complex of the morphisms `A → B` to the
complex of the morphisms `f^* A → f^* B`. -/
theorem homotopyEquivalences_pullback (A B : SheafRep.{u, v} Y) :
    homotopyEquivalences (ModuleCat.{max u v} ℝ) (ComplexShape.up ℤ)
      ((pullbackFunctor f).map A B) :=
  DGFunctor.homotopyEquivalences_of_isomorphisms isIsomorphism_toRepFunctor
    isIsomorphism_toRepFunctor (pullbackFunctor_comp_toRepFunctor f) A B
    (Rep.homotopyEquivalences_pullback (g := toSmooth.map g) h.toPointedHomotopy
      h'.toPointedHomotopy _ _)

include h h' in
/-- Theorem 8.3 in the sense of sheaves. Let `f : X → Y` and `g : Y → X` be morphisms of simplicial
presheaves over `M`, with homotopies from `g ≫ f` and from `f ≫ g` to the identities, relative to
the constant simplices on the vertices. Then the pull-back along `f` is a quasi-equivalence from the
dg category of the representations up to homotopy of `Y` to that of `X`. As in the paper, no filling
condition on `X` and `Y` is needed. The sheaf condition and a compatibility of the two homotopies
are not needed either. -/
theorem isQuasiEquivalence_pullback :
    (pullbackFunctor f : DGFunctor ℝ (SheafRep.{u, v} Y) (SheafRep.{u, v} X)).IsQuasiEquivalence :=
  (Rep.isQuasiEquivalence_pullback (g := toSmooth.map g) h.toPointedHomotopy
    h'.toPointedHomotopy).of_isomorphisms isIsomorphism_toRepFunctor isIsomorphism_toRepFunctor
      (pullbackFunctor_comp_toRepFunctor f)

/-- Let the vertices of `S` be the smooth maps to `M`. A representation of `S` is regular if for
each degree `n` the dimension of the cohomology space `H^n` of the fibre at `y ∈ M`, with the
internal differential `r_0`, is a locally constant function of `y`. -/
def IsRegular {S : SimplicialPresheaf.{u} I M} (hS : S.HasManifoldVertices)
    (A : SheafRep.{u, v} S) : Prop := A.toRep.IsRegular hS.bijective_base

/-- The pull-back of a regular representation is regular. -/
theorem IsRegular.pullback (f : X ⟶ Y) (hX : X.HasManifoldVertices) (hY : Y.HasManifoldVertices)
    {A : SheafRep.{u, v} Y} (hA : A.IsRegular hY) : (pullback f A).IsRegular hX :=
  (congrArg (Rep.IsRegular hX.bijective_base) (toRep_pullback f A)).mpr
    (Rep.IsRegular.pullback (toSmooth.map f) hX.bijective_base hY.bijective_base hA)

include h h' in
/-- Theorem 8.3 in the sense of sheaves, for the regular representations. Let the vertices of `X`
and of `Y` be the smooth maps to `M`. Under the hypotheses of the theorem the pull-back along `f`
restricts to a quasi-equivalence between the full subcategories of the regular representations. The
condition on `X` follows from the condition on `Y`, see
`SimplicialPresheaf.HasManifoldVertices.of_relativeHomotopy`. -/
theorem isQuasiEquivalence_pullback_regular (hX : X.HasManifoldVertices)
    (hY : Y.HasManifoldVertices) :
    ((pullbackFunctor f).restrict (P := IsRegular.{u, v} hY) (Q := IsRegular.{u, v} hX)
      fun _ => IsRegular.pullback f hX hY).IsQuasiEquivalence :=
  (SimplicialPresheaf.isQuasiEquivalence_pullback_regular h h' hX hY).of_isomorphisms
    (isIsomorphism_toRepFunctor.restrict fun _ => Iff.rfl)
    (isIsomorphism_toRepFunctor.restrict fun _ => Iff.rfl)
    (DGFunctor.ext_of_heq (fun _ => rfl) fun _ _ _ _ => HEq.rfl)

end Invariance

end SheafRep

end GlobalResolutions
