module

public import GlobalResolutions.RestrictedRepresentations

/-!
# The Hom-sheafified dg category of representations up to homotopy

Let `S` be a simplicial presheaf with a morphism to the simplicial presheaf of the smooth simplices
of `M`, which assigns to each simplex its base map. In the paper `S` is the full smooth integration
`Int(E)` of an `L∞`-algebroid `E` over `M`. For its base maps see `Kernel.CE.FieldSimplex.baseMap`.
For an open subset `O` of `M` let `S|_O` consist of the simplices whose entire base image, including
the interior of the simplex, lies in `O`. For `S = Int(E)` this is the description of `Int(E|_O)` in
the paper, see `SimplicialPresheaf.restrict`. For two representations up to homotopy `A` and `B` of
`S` we have the presheaf of complexes `O ↦ Hom(A|_O, B|_O)` on `M`, which consists of the morphisms
between the restrictions of `A` and `B` to `S|_O` (`SheafRep.restrictPresheaf`). Section 7.3 of the
paper sheafifies this presheaf in each degree and takes the global sections. These complexes are the
complexes of morphisms of the dg category `Rep_sh^perf(S)`, which has the same objects as the dg
category `Rep_sm^perf(S)` of the representations up to homotopy of `S` (Proposition 7.4).

Here `Rep_sm^perf(S)` is the dg category on `SheafRep S`, and `Rep_sh^perf(S)` is the dg category
on `RepSh S`. The type `RepSh S` is a synonym of `SheafRep S`, so that each of the two types has one
structure of a dg category. A morphism of degree `m` in `Rep_sh^perf(S)` is given by an open cover
`(O_i)` of `M` and by normalized cochains of total degree `m` on the simplicial presheaves
`S|_{O_i}` which agree locally on the intersections `O_i ∩ O_j`. Two such data define the same
morphism if and only if they agree locally. The differential, the composition, the identities and
the pull-backs are those of cochains.

A morphism `f : X → Y` over the smooth simplices of `M` preserves the entire base simplex. So it
restricts to `X|_O → Y|_O` for each open subset `O` of `M`, and the pull-back of representations
is a dg functor from `Rep_sh^perf(Y)` to `Rep_sh^perf(X)`. Assume that `f` has an inverse up to
homotopies which are relative to the constant simplices on the vertices and preserve the base maps.
Then the prism operators and the gauges commute with the restriction to open subsets. They survive
the sheafification and the passage to global sections, because these operations are additive. So the
pull-back along `f` is a quasi-equivalence. This is the second half of Corollary 8.4 for given
homotopies. The homotopies which belong to a weak equivalence of `L∞`-algebroids are constructed in
`GlobalResolutions.IntegrationInvariance`, which contains Corollaries 8.4 and 8.5.

## Main definitions

* `RepSh`: the dg category `Rep_sh^perf(S)`.
* `RepSh.ofSheafRep`: the dg functor from `Rep_sm^perf(S)` to `Rep_sh^perf(S)`.
* `RepSh.AgreeLocally`, `RepSh.glue`: the morphism which is given by local data.
* `RepSh.pullbackFunctor`: the pull-back along a morphism over the smooth simplices of `M`.
* `RepSh.pullbackHomotopy`: the homotopy between the pull-backs along two homotopic morphisms.
* `RepSh.pullbackPullbackIso`: the closed isomorphism from `P` to `f^* (g^* P)`.
* `RepSh.HasProperty`, `RepSh.IsRegular`: the objects of full subcategories.
* `RepSh.Example.projection`: the projection from the product of `S` with a contractible simplicial
  set to `S`.

## Main results

* `RepSh.homComplexIso`: the complexes of morphisms are obtained from the complexes of presheaves
  `O ↦ Hom(A|_O, B|_O)` by Mathlib's sheafification in each degree and by the global sections.
* `RepSh.exists_glue`, `RepSh.glue_eq_glue_iff`: the description of the morphisms by local data.
  Differential, composition, identities and pull-backs are described by `RepSh.d_glue`,
  `RepSh.comp_glue`, `RepSh.one_eq_glue` and `RepSh.pullbackFunctor_map_glue`, and the dg functor
  from `Rep_sm^perf(S)` by `RepSh.ofSheafRep_map_eq_glue` and `RepSh.ofSheafRep_map_eq_iff`.
* `RepSh.pullbackFunctor_id`, `RepSh.pullbackFunctor_comp`: the pull-back is functorial.
* `RepSh.ofSheafRep_comp_pullbackFunctor`: it is compatible with the dg functor from
  `Rep_sm^perf`.
* `RepSh.homotopyEquivalences_pullback`, `RepSh.isQuasiEquivalence_pullback`: homotopy invariance on
  the complexes of morphisms and on the dg categories.
* `RepSh.isQuasiEquivalence_pullback_restrict`, `RepSh.isQuasiEquivalence_pullback_regular`:
  homotopy invariance for full subcategories, in particular for the regular representations.
* `RepSh.Example.isQuasiEquivalence_pullback_projection`, `RepSh.Example.not_isIso_projection`: the
  theorem on homotopy invariance applies to this projection, which in general is not an isomorphism.
-/

@[expose] public section

open CategoryTheory HomologicalComplex Opposite TopologicalSpace
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions

open DGCategory SimplicialPresheaf

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- **The Hom-sheafified dg category `Rep_sh^perf(S)`.** Its objects are the representations up to
homotopy of `S`, as for `Rep_sm^perf(S)`. The complex of the morphisms from `A` to `B` consists of
the global sections of the sheafification, in each degree, of the presheaf of complexes
`O ↦ Hom(A|_O, B|_O)` on `M`, where `A|_O` and `B|_O` are the restrictions to the simplices of `S`
whose entire base image lies in `O`. The dg category is the Hom-sheafification
`DGPresheaf.Sheafified` of the presheaf of dg categories `SheafRep.restrictPresheaf S`. That these
complexes form a dg category is Proposition 7.4 of the paper. The type `RepSh S` is a synonym of
`SheafRep S`, because `SheafRep S` carries the dg category `Rep_sm^perf(S)`. -/
abbrev RepSh (S : Over (smoothSimplices I M)) : Type _ :=
  (SheafRep.restrictPresheaf.{u, v} S).Sheafified

namespace SheafRep

/-- Let the vertices of `S` be the smooth maps to `M`. Then the internal differential `r_0` of a
representation of `S` is a family of endomorphisms of the fibres of its graded bundle. The
representation has the property `C` if the graded bundle with this family has the property `C`. -/
def HasProperty (C : ∀ V : GradedBundle.{v} I M, (∀ y, V.Hom V y y) → Prop)
    {S : SimplicialPresheaf.{u} I M} (hS : S.HasManifoldVertices) (A : SheafRep.{u, v} S) : Prop :=
  A.toRep.HasProperty C hS.bijective_base

/-- The pull-back of a representation with the property `C` has the property `C`. -/
theorem HasProperty.pullback {C : ∀ V : GradedBundle.{v} I M, (∀ y, V.Hom V y y) → Prop}
    {S T : SimplicialPresheaf.{u} I M} (f : S ⟶ T) (hS : S.HasManifoldVertices)
    (hT : T.HasManifoldVertices) {A : SheafRep.{u, v} T} (hA : A.HasProperty C hT) :
    (SheafRep.pullback f A).HasProperty C hS :=
  Rep.HasProperty.pullback (toSmooth.map f) hS.bijective_base hT.bijective_base hA

end SheafRep

namespace RepSh

open SheafRep

section Basic

variable (S : Over (smoothSimplices I M))

/-- The representations of `S` with the sheafified complexes of morphisms form a dg category over
`ℝ` (Proposition 7.4 of the paper). -/
example : DGCategory.{max u v} ℝ (RepSh.{u, v} S) := inferInstance

/-- **The complexes of morphisms of `Rep_sh^perf(S)`.** They are obtained from the complexes of
presheaves `O ↦ Hom(A|_O, B|_O)` by Mathlib's sheafification `presheafToSheaf` in each degree,
followed by the global sections. -/
def homComplexIso (A B : SheafRep.{u, v} S.left) :
    DGCategory.homComplex (C := RepSh.{u, v} S) ℝ A B ≅
      ((presheafToSheaf (Opens.grothendieckTopology M) (ModuleCat.{max u v} ℝ) ⋙
        sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op ⊤)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj ((restrictPresheaf S).hom A B) :=
  (restrictPresheaf.{u, v} S).homComplexIso A B

/-- The dg functor from `Rep_sm^perf(S)` to the dg category over the open subset `M` of the presheaf
of dg categories `O ↦ Hom(A|_O, B|_O)`. It restricts cochains to the simplices whose base image lies
in `M`, and these are all simplices. -/
def topFunctor : DGFunctor ℝ (SheafRep.{u, v} S.left) ((restrictPresheaf.{u, v} S).At ⊤) where
  obj A := A
  map A B := (SheafRep.pullbackFunctor (restrictι S ⊤)).map A B
  map_one := (SheafRep.pullbackFunctor (restrictι S ⊤)).map_one
  map_comp := (SheafRep.pullbackFunctor (restrictι S ⊤)).map_comp

/-- The dg category over the open subset `M` of the presheaf of dg categories is isomorphic to
`Rep_sm^perf(S)`. -/
theorem isIsomorphism_topFunctor : (topFunctor.{u, v} S).IsIsomorphism where
  bijective_obj := Function.bijective_id
  isIso_map A B := by
    have (m : ℤ) : IsIso (((topFunctor S).map A B).f m) := by
      refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun α β h => Subtype.ext ?_, fun α =>
        ⟨⟨α.1.pullback (restrictTopIso S).inv, pullback_mem_morphisms _ α.2⟩, rfl⟩⟩
      exact congrArg (fun γ : morphisms (SimplicialPresheaf.restrict S ⊤) A.bundle B.bundle m =>
        γ.1.pullback (restrictTopIso S).inv) h
    exact HomologicalComplex.Hom.isIso_of_components _

/-- The dg functor from `Rep_sm^perf(S)` to `Rep_sh^perf(S)`. It is the identity on objects, and it
maps a cochain to the family of the germs of its restrictions to open subsets, see
`ofSheafRep_map_eq_glue`. -/
def ofSheafRep : DGFunctor ℝ (SheafRep.{u, v} S.left) (RepSh.{u, v} S) :=
  (topFunctor S).comp (restrictPresheaf S).toSheafified

end Basic

/-! ### Local data for the morphisms -/

section LocalData

variable (S : Over (smoothSimplices I M)) {V W Z : GradedBundle.{v} I M} {O O' : Opens M}

/-- Two cochains `a` on `S|_O` and `b` on `S|_O'` agree locally if every point of `O ∩ O'` has an
open neighbourhood `N ⊆ O ∩ O'` such that the restrictions of `a` and `b` to the simplices of `S|_N`
are equal. -/
def AgreeLocally (a : Family (SimplicialPresheaf.restrict S O) V W)
    (b : Family (SimplicialPresheaf.restrict S O') V W) : Prop :=
  ∀ x ∈ O ⊓ O', ∃ (N : Opens M) (_ : x ∈ N) (h : N ≤ O) (h' : N ≤ O'),
    a.pullback (restrictLE S h) = b.pullback (restrictLE S h')

variable {S} {A B C : SheafRep.{u, v} S.left} {m n l : ℤ}

/-- The product of cochains preserves local agreement. -/
theorem AgreeLocally.conv {b : Family (SimplicialPresheaf.restrict S O) W Z}
    {b' : Family (SimplicialPresheaf.restrict S O') W Z}
    {a : Family (SimplicialPresheaf.restrict S O) V W}
    {a' : Family (SimplicialPresheaf.restrict S O') V W} (hb : AgreeLocally S b b')
    (ha : AgreeLocally S a a') : AgreeLocally S (b.conv a) (b'.conv a') := by
  intro x hx
  obtain ⟨N, hN, h₁, h₁', e₁⟩ := hb x hx
  obtain ⟨N', hN', h₂, h₂', e₂⟩ := ha x hx
  have i : N ⊓ N' ≤ O := inf_le_left.trans h₁
  have i' : N ⊓ N' ≤ O' := inf_le_left.trans h₁'
  have e₁' : b.pullback (restrictLE S i) = b'.pullback (restrictLE S i') :=
    congrArg (fun c => c.pullback (restrictLE S (inf_le_left : N ⊓ N' ≤ N))) e₁
  have e₂' : a.pullback (restrictLE S i) = a'.pullback (restrictLE S i') :=
    congrArg (fun c => c.pullback (restrictLE S (inf_le_right : N ⊓ N' ≤ N'))) e₂
  refine ⟨N ⊓ N', ⟨hN, hN'⟩, i, i', ?_⟩
  rw [Family.pullback_conv, Family.pullback_conv, e₁', e₂']

/-- The twisted differentials of the restricted representations preserve local agreement. -/
theorem AgreeLocally.D {a : Family (SimplicialPresheaf.restrict S O) A.bundle B.bundle}
    {b : Family (SimplicialPresheaf.restrict S O') A.bundle B.bundle} (h : AgreeLocally S a b)
    (m : ℤ) : AgreeLocally S
      (SheafRep.D (SheafRep.pullback (restrictι S O) A) (SheafRep.pullback (restrictι S O) B) m a)
      (SheafRep.D (SheafRep.pullback (restrictι S O') A) (SheafRep.pullback (restrictι S O') B) m
        b) := by
  intro x hx
  obtain ⟨N, hN, h₁, h₁', e⟩ := h x hx
  exact ⟨N, hN, h₁, h₁', (SheafRep.pullback_D (A := SheafRep.pullback (restrictι S O) A)
    (B := SheafRep.pullback (restrictι S O) B) (restrictLE S h₁) m a).trans ((congrArg (SheafRep.D
      (SheafRep.pullback (restrictι S N) A) (SheafRep.pullback (restrictι S N) B) m) e).trans
        (SheafRep.pullback_D (A := SheafRep.pullback (restrictι S O') A)
          (B := SheafRep.pullback (restrictι S O') B) (restrictLE S h₁') m b).symm)⟩

/-- The pull-back along a morphism over the smooth simplices of `M` preserves local agreement. -/
theorem AgreeLocally.pullback {T : Over (smoothSimplices I M)} (f : S ⟶ T)
    {a : Family (SimplicialPresheaf.restrict T O) V W}
    {b : Family (SimplicialPresheaf.restrict T O') V W} (h : AgreeLocally T a b) :
    AgreeLocally S (a.pullback (restrictMap f O)) (b.pullback (restrictMap f O')) := by
  intro x hx
  obtain ⟨N, hN, h₁, h₁', e⟩ := h x hx
  exact ⟨N, hN, h₁, h₁', congrArg (fun c => c.pullback (restrictMap f N)) e⟩

/-- The restrictions of a cochain on `S` agree locally. -/
theorem agreeLocally_restrict (a : Family S.left V W) (O O' : Opens M) :
    AgreeLocally S (a.pullback (restrictι S O)) (a.pullback (restrictι S O')) :=
  fun _ hx => ⟨O ⊓ O', hx, inf_le_left, inf_le_right, rfl⟩

/-- The identity cochains agree locally. -/
theorem agreeLocally_one (O O' : Opens M) :
    AgreeLocally S (Family.one (SimplicialPresheaf.restrict S O) V)
      (Family.one (SimplicialPresheaf.restrict S O') V) :=
  fun _ hx => ⟨O ⊓ O', hx, inf_le_left, inf_le_right,
    (Family.pullback_one _).trans (Family.pullback_one _).symm⟩

/-- For normalized cochains of total degree `m` local agreement is the local agreement of morphisms
of the presheaf of dg categories `SheafRep.restrictPresheaf`. -/
theorem agreeLocally_iff
    {a : morphisms (SimplicialPresheaf.restrict S O) A.bundle B.bundle m}
    {b : morphisms (SimplicialPresheaf.restrict S O') A.bundle B.bundle m} :
    (restrictPresheaf.{u, v} S).AgreeLocally (A := A) (B := B) (m := m) a b ↔
      AgreeLocally S a.1 b.1 :=
  forall₂_congr fun _ _ => exists₂_congr fun _ _ => exists₂_congr fun _ _ => Subtype.ext_iff

/-- **Local data for the morphisms of `Rep_sh^perf(S)`.** Let `(O_i)` be an open cover of `M`, and
let `a_i` be normalized cochains of total degree `m` on `S|_{O_i}`, with values in the linear maps
from the bundle of `A` to the bundle of `B`. If they agree locally on the intersections `O_i ∩ O_j`,
then they define a morphism of degree `m` from `A` to `B` in `Rep_sh^perf(S)`. -/
def glue {ι : Type*} (O : ι → Opens M) (hO : IsOpenCover O)
    (a : ∀ i, morphisms (SimplicialPresheaf.restrict S (O i)) A.bundle B.bundle m)
    (ha : ∀ i j, AgreeLocally S (a i).1 (a j).1) :
    (DGCategory.homComplex (C := RepSh.{u, v} S) ℝ A B).X m :=
  (restrictPresheaf S).glue O hO (A := A) (B := B) (m := m) a
    fun i j => agreeLocally_iff.mpr (ha i j)

/-- Every morphism of `Rep_sh^perf(S)` is given by local data. -/
theorem exists_glue (α : (DGCategory.homComplex (C := RepSh.{u, v} S) ℝ A B).X m) :
    ∃ (O : M → Opens M) (hO : IsOpenCover O)
      (a : ∀ i, morphisms (SimplicialPresheaf.restrict S (O i)) A.bundle B.bundle m)
      (ha : ∀ i j, AgreeLocally S (a i).1 (a j).1), glue O hO a ha = α := by
  obtain ⟨O, hO, a, ha, e⟩ := (restrictPresheaf S).exists_glue α
  exact ⟨O, hO, a, fun i j => agreeLocally_iff.mp (ha i j), e⟩

variable {ι : Type*} {O : ι → Opens M} (hO : IsOpenCover O)

/-- Two families of local data define the same morphism of `Rep_sh^perf(S)` if and only if they
agree locally. -/
theorem glue_eq_glue_iff {ι' : Type*} {O' : ι' → Opens M} (hO' : IsOpenCover O')
    {a : ∀ i, morphisms (SimplicialPresheaf.restrict S (O i)) A.bundle B.bundle m}
    {b : ∀ i, morphisms (SimplicialPresheaf.restrict S (O' i)) A.bundle B.bundle m}
    (ha : ∀ i j, AgreeLocally S (a i).1 (a j).1) (hb : ∀ i j, AgreeLocally S (b i).1 (b j).1) :
    glue O hO a ha = glue O' hO' b hb ↔ ∀ i j, AgreeLocally S (a i).1 (b j).1 :=
  ((restrictPresheaf S).glue_eq_glue_iff hO hO' _ _).trans
    (forall₂_congr fun _ _ => agreeLocally_iff)

private theorem glue_congr
    {a b : ∀ i, morphisms (SimplicialPresheaf.restrict S (O i)) A.bundle B.bundle m}
    (h : ∀ i, a i = b i) (ha : ∀ i j, AgreeLocally S (a i).1 (a j).1)
    (hb : ∀ i j, AgreeLocally S (b i).1 (b j).1) : glue O hO a ha = glue O hO b hb := by
  obtain rfl : a = b := funext h
  rfl

/-- The differential of `Rep_sh^perf(S)` is the twisted differential `D` of the local data. -/
theorem d_glue {a : ∀ i, morphisms (SimplicialPresheaf.restrict S (O i)) A.bundle B.bundle m}
    (ha : ∀ i j, AgreeLocally S (a i).1 (a j).1) :
    (DGCategory.homComplex (C := RepSh.{u, v} S) ℝ A B).d m (m + 1) (glue O hO a ha) =
      glue O hO (fun i => ⟨SheafRep.D (SheafRep.pullback (restrictι S (O i)) A)
        (SheafRep.pullback (restrictι S (O i)) B) m (a i).1, D_mem_morphisms (a i).2⟩)
          fun i j => (ha i j).D m :=
  ((restrictPresheaf S).d_glue hO (A := A) (B := B) (fun i j => agreeLocally_iff.mpr (ha i j))
    (m + 1)).trans (glue_congr hO (fun i => Subtype.ext (homComplex_d_apply
      (A := SheafRep.pullback (restrictι S (O i)) A) (B := SheafRep.pullback (restrictι S (O i)) B)
        rfl (a i))) (fun i j => agreeLocally_iff.mp ((agreeLocally_iff.mpr (ha i j)).d (m + 1))) _)

/-- The composition of `Rep_sh^perf(S)` is the product of cochains for the local data. -/
theorem comp_glue {b : ∀ i, morphisms (SimplicialPresheaf.restrict S (O i)) B.bundle C.bundle m}
    {a : ∀ i, morphisms (SimplicialPresheaf.restrict S (O i)) A.bundle B.bundle n}
    (hb : ∀ i j, AgreeLocally S (b i).1 (b j).1) (ha : ∀ i j, AgreeLocally S (a i).1 (a j).1) :
    DGCategory.comp (C := RepSh.{u, v} S) rfl (glue O hO b hb) (glue O hO a ha) =
      glue O hO (fun i => ⟨(b i).1.conv (a i).1, conv_mem_morphisms (b i).2 (a i).2⟩)
        fun i j => (hb i j).conv (ha i j) :=
  (restrictPresheaf S).comp_glue hO (A := A) (B := B) (E := C)
    (fun i j => agreeLocally_iff.mpr (hb i j)) (fun i j => agreeLocally_iff.mpr (ha i j)) rfl

/-- The identity of `A` in `Rep_sh^perf(S)` is given by the identity cochains. -/
theorem one_eq_glue (A : SheafRep.{u, v} S.left) :
    DGCategory.one ℝ (C := RepSh.{u, v} S) A = glue O hO (fun i =>
      ⟨Family.one (SimplicialPresheaf.restrict S (O i)) A.bundle, one_mem_morphisms⟩)
        fun i j => agreeLocally_one (O i) (O j) :=
  ((restrictPresheaf S).ofTop_one A).symm.trans (((restrictPresheaf S).ofTop_eq_glue hO _).trans
    (glue_congr hO (fun i => Subtype.ext (Family.pullback_one (restrictLE S (le_top : O i ≤ ⊤))))
      (fun i j => agreeLocally_iff.mp ((restrictPresheaf S).agreeLocally_res _ (O i) (O j))) _))

/-- The dg functor from `Rep_sm^perf(S)` maps a cochain to the morphism which is given by its
restrictions to the open subsets of a cover. -/
theorem ofSheafRep_map_eq_glue (a : (DGCategory.homComplex ℝ A B).X m) :
    ((ofSheafRep S).map A B).f m a = glue O hO (fun i =>
      ⟨Family.pullback (restrictι S (O i)) a.1, pullback_mem_morphisms _ a.2⟩)
        fun i j => agreeLocally_restrict a.1 (O i) (O j) :=
  (restrictPresheaf S).ofTop_eq_glue hO _

/-- Two morphisms of `Rep_sm^perf(S)` have the same image in `Rep_sh^perf(S)` if and only if every
point of `M` has an open neighbourhood `N` such that they agree on the simplices of `S|_N`. -/
theorem ofSheafRep_map_eq_iff {a b : (DGCategory.homComplex ℝ A B).X m} :
    ((ofSheafRep S).map A B).f m a = ((ofSheafRep S).map A B).f m b ↔
      ∀ x : M, ∃ N : Opens M, x ∈ N ∧
        Family.pullback (restrictι S N) a.1 = Family.pullback (restrictι S N) b.1 := by
  refine ModulePresheaf.toSheafifiedSections_eq_iff.trans ⟨fun h x => ?_, fun h x _ => ?_⟩
  · obtain ⟨N, hN, _, _, e⟩ := h x ⟨trivial, trivial⟩
    exact ⟨N, hN, congrArg Subtype.val e⟩
  · obtain ⟨N, hN, e⟩ := h x
    exact ⟨N, hN, le_top, le_top, Subtype.ext e⟩

end LocalData

/-! ### The pull-back along morphisms over the smooth simplices of `M` -/

section Pullback

variable {S T R : Over (smoothSimplices I M)} (f : S ⟶ T)

/-- **The pull-back on `Rep_sh^perf`.** A morphism `f : S → T` over the smooth simplices of `M`
preserves the entire base simplex, so it restricts to `S|_O → T|_O` for every open subset `O` of
`M`. The pull-backs along these restrictions commute with the restrictions to smaller open subsets,
and they induce a dg functor from `Rep_sh^perf(T)` to `Rep_sh^perf(S)`. On objects it is the
pull-back of representations. -/
def pullbackFunctor : DGFunctor ℝ (RepSh.{u, v} T) (RepSh.{u, v} S) :=
  (restrictPullback f).sheafified

/-- On objects the dg functor is the pull-back of representations. -/
theorem pullbackFunctor_obj (A : SheafRep.{u, v} T.left) :
    (pullbackFunctor f).obj A = SheafRep.pullback f.left A := rfl

/-- The pull-back of the morphism which is given by local data `(O_i, a_i)` is given by the
pull-backs of the cochains `a_i` along the restrictions `S|_{O_i} → T|_{O_i}` of `f`. -/
theorem pullbackFunctor_map_glue {A B : SheafRep.{u, v} T.left} {m : ℤ} {ι : Type*}
    {O : ι → Opens M} (hO : IsOpenCover O)
    {a : ∀ i, morphisms (SimplicialPresheaf.restrict T (O i)) A.bundle B.bundle m}
    (ha : ∀ i j, AgreeLocally T (a i).1 (a j).1) :
    ((pullbackFunctor f).map A B).f m (glue O hO a ha) = glue O hO
      (fun i => ⟨(a i).1.pullback (restrictMap f (O i)), pullback_mem_morphisms _ (a i).2⟩)
        fun i j => (ha i j).pullback f :=
  (restrictPullback f).sheafified_map_glue hO (A := A) (B := B)
    fun i j => agreeLocally_iff.mpr (ha i j)

variable (S) in
/-- The pull-back along the identity is the identity functor. -/
theorem pullbackFunctor_id : pullbackFunctor (𝟙 S) = DGFunctor.id ℝ (RepSh.{u, v} S) :=
  (congrArg _ (restrictPullback_id S)).trans (DGPresheaf.Hom.sheafified_id _)

/-- The pull-back along a composition is the composition of the pull-backs. -/
theorem pullbackFunctor_comp (g : T ⟶ R) :
    pullbackFunctor.{u, v} (f ≫ g) = (pullbackFunctor g).comp (pullbackFunctor f) :=
  (congrArg _ (restrictPullback_comp f g)).trans (DGPresheaf.Hom.sheafified_comp _ _)

private theorem comp_assoc {C₁ C₂ C₃ C₄ : Type*} [DGCategory.{v} ℝ C₁] [DGCategory.{v} ℝ C₂]
    [DGCategory.{v} ℝ C₃] [DGCategory.{v} ℝ C₄] (F : DGFunctor ℝ C₁ C₂) (G : DGFunctor ℝ C₂ C₃)
    (K : DGFunctor ℝ C₃ C₄) : (F.comp G).comp K = F.comp (G.comp K) := rfl

private theorem topFunctor_comp_functor :
    (topFunctor.{u, v} T).comp ((restrictPullback f).functor ⊤) =
      (SheafRep.pullbackFunctor f.left).comp (topFunctor S) :=
  DGFunctor.ext_of_heq (fun _ => rfl) fun _ _ _ _ => HEq.rfl

/-- The pull-backs on `Rep_sm^perf` and on `Rep_sh^perf` are compatible with the dg functors from
the first to the second dg category. -/
theorem ofSheafRep_comp_pullbackFunctor :
    (ofSheafRep.{u, v} T).comp (pullbackFunctor f) =
      (SheafRep.pullbackFunctor f.left).comp (ofSheafRep S) :=
  (comp_assoc (topFunctor.{u, v} T) _ _).trans <|
    (congrArg (topFunctor.{u, v} T).comp
      (DGPresheaf.toSheafified_comp_sheafified (restrictPullback f))).trans <|
    (comp_assoc (topFunctor.{u, v} T) _ _).symm.trans <|
    (congrArg (fun F : DGFunctor ℝ (SheafRep.{u, v} T.left) ((restrictPresheaf.{u, v} S).At ⊤) =>
      F.comp (restrictPresheaf S).toSheafified) (topFunctor_comp_functor f)).trans <|
    comp_assoc _ (topFunctor.{u, v} S) _

end Pullback

/-! ### Full subcategories -/

section Property

/-- The objects of `Rep_sh^perf(S)` with the property `C`, for a property `C` of graded bundles with
a family of endomorphisms of the fibres, see `SheafRep.HasProperty`. -/
def HasProperty {S : Over (smoothSimplices I M)}
    (C : ∀ V : GradedBundle.{v} I M, (∀ y, V.Hom V y y) → Prop) (hS : S.left.HasManifoldVertices)
    (A : RepSh.{u, v} S) : Prop :=
  SheafRep.HasProperty C hS A

/-- The regular objects of `Rep_sh^perf(S)` are the regular representations, see
`SheafRep.IsRegular`. -/
def IsRegular {S : Over (smoothSimplices I M)} (hS : S.left.HasManifoldVertices)
    (A : RepSh.{u, v} S) : Prop :=
  SheafRep.IsRegular hS A

variable {S T : Over (smoothSimplices I M)} (f : S ⟶ T) (hS : S.left.HasManifoldVertices)
  (hT : T.left.HasManifoldVertices) {A : RepSh.{u, v} T}

/-- The pull-back preserves the property `C`. -/
theorem HasProperty.pullback {C : ∀ V : GradedBundle.{v} I M, (∀ y, V.Hom V y y) → Prop}
    (hA : HasProperty C hT A) : HasProperty C hS ((pullbackFunctor f).obj A) :=
  SheafRep.HasProperty.pullback f.left hS hT hA

/-- The pull-back preserves the regular objects. -/
theorem IsRegular.pullback (hA : IsRegular hT A) : IsRegular hS ((pullbackFunctor f).obj A) :=
  SheafRep.IsRegular.pullback f.left hS hT hA

end Property

/-! ### Homotopy invariance -/

section Invariance

/-- **The homotopy of the pull-backs on `Rep_sh^perf`.** Let `h` be a homotopy from `f` to `g`
relative to the constant simplices on the vertices which preserves the base maps. Then the prism
operators and the gauges commute with the restriction to open subsets of `M`. They induce a homotopy
from `g^*` to `f^*` on `Rep_sh^perf`. -/
def pullbackHomotopy {S T : Over (smoothSimplices I M)} {f g : S ⟶ T}
    (h : RelativeHomotopy f.left g.left) (hb : h.PreservesBase) :
    (pullbackFunctor.{u, v} g).Homotopy (pullbackFunctor f) :=
  (restrictPullbackHomotopy h hb).sheafified

variable {X Y : Over (smoothSimplices I M)} {f : X ⟶ Y} {g : Y ⟶ X}

/-- A relative homotopy from `g ≫ f` to the identity of `Y` which preserves the base maps gives a
homotopy from the identity to the composition `g^* ∘ f^*` of the pull-backs on `Rep_sh^perf`. -/
def homotopyIdComp (h : RelativeHomotopy (g ≫ f).left (𝟙 Y : Y ⟶ Y).left) (hb : h.PreservesBase) :
    (DGFunctor.id ℝ (RepSh.{u, v} Y)).Homotopy
      ((pullbackFunctor f).comp (pullbackFunctor g)) :=
  (restrictPullback f).homotopyIdComp (restrictPullback g) (restrictHomotopyIdComp h hb)

/-- Let `h'` be a relative homotopy from `f ≫ g` to the identity of `X` which preserves the base
maps. Then for each representation `P` of `X` there is a closed isomorphism of degree zero from `P`
to `f^* (g^* P)` in `Rep_sh^perf(X)`. -/
def pullbackPullbackIso (h' : RelativeHomotopy (f ≫ g).left (𝟙 X : X ⟶ X).left)
    (hb' : h'.PreservesBase) (P : RepSh.{u, v} X) :
    DGCategory.ClosedIso ℝ P ((pullbackFunctor f).obj ((pullbackFunctor g).obj P)) :=
  (homotopyIdComp h' hb').iso P

variable (h : RelativeHomotopy (g ≫ f).left (𝟙 Y : Y ⟶ Y).left) (hb : h.PreservesBase)
  (h' : RelativeHomotopy (f ≫ g).left (𝟙 X : X ⟶ X).left) (hb' : h'.PreservesBase)

include h hb h' hb' in
/-- **Homotopy invariance of `Rep_sh^perf` on the complexes of morphisms.** Let `f : X → Y` and
`g : Y → X` be morphisms over the smooth simplices of `M`, with homotopies from `g ≫ f` and from
`f ≫ g` to the identities which are relative to the constant simplices on the vertices and preserve
the base maps. Then for all representations `A` and `B` of `Y` the pull-back is a chain homotopy
equivalence from the complex of the morphisms `A → B` in `Rep_sh^perf(Y)` to the complex of the
morphisms `f^* A → f^* B` in `Rep_sh^perf(X)`. As in the paper, this follows from the corresponding
statement on the complexes of presheaves, see `SheafRep.homotopyEquivalences_restrictPullback`,
because the global sections of the sheafification form an additive functor. -/
theorem homotopyEquivalences_pullback (A B : RepSh.{u, v} Y) :
    homotopyEquivalences (ModuleCat.{max u v} ℝ) (ComplexShape.up ℤ)
      ((pullbackFunctor f).map A B) :=
  (restrictPullback f).homotopyEquivalences_sheafified (restrictPullback g)
    (restrictHomotopyIdComp h hb) (restrictHomotopyIdComp h' hb') A B

include h hb h' hb' in
/-- **Homotopy invariance of `Rep_sh^perf`**, the second half of Corollary 8.4 of the paper for
given homotopies. Let `f : X → Y` and `g : Y → X` be morphisms over the smooth simplices of `M`,
with homotopies from `g ≫ f` and from `f ≫ g` to the identities which are relative to the constant
simplices on the vertices and preserve the base maps. Then the pull-back along `f` is a
quasi-equivalence from `Rep_sh^perf(Y)` to `Rep_sh^perf(X)`. Each representation `P` of `X` is
isomorphic to `f^* (g^* P)` in `Rep_sh^perf(X)` by a closed isomorphism of degree zero, see
`pullbackPullbackIso`. For `Rep_sm^perf` see `SheafRep.isQuasiEquivalence_pullback`. -/
theorem isQuasiEquivalence_pullback : (pullbackFunctor.{u, v} f).IsQuasiEquivalence :=
  (restrictPullback f).isQuasiEquivalence_sheafified (restrictPullback g)
    (restrictHomotopyIdComp h hb) (restrictHomotopyIdComp h' hb')

include h hb h' hb' in
/-- **Homotopy invariance of `Rep_sh^perf` for full subcategories.** Let `f`, `g` and the homotopies
be as in `isQuasiEquivalence_pullback`, and let the vertices of `X` and of `Y` be the smooth maps to
`M`. For each property `C` of graded bundles with a family of endomorphisms of the fibres, the
pull-back along `f` restricts to a quasi-equivalence between the full subcategories of
`Rep_sh^perf(Y)` and `Rep_sh^perf(X)` on the representations whose graded bundle with the internal
differential has the property `C`. The condition on `X` follows from the condition on `Y`, see
`SimplicialPresheaf.HasManifoldVertices.of_relativeHomotopy`. -/
theorem isQuasiEquivalence_pullback_restrict
    (C : ∀ V : GradedBundle.{v} I M, (∀ y, V.Hom V y y) → Prop) (hX : X.left.HasManifoldVertices)
    (hY : Y.left.HasManifoldVertices) :
    ((pullbackFunctor f).restrict (P := HasProperty.{u, v} C hY) (Q := HasProperty.{u, v} C hX)
      fun _ => HasProperty.pullback f hX hY).IsQuasiEquivalence :=
  DGFunctor.isQuasiEquivalence_restrict (pullbackFunctor f) (pullbackFunctor g)
    (homotopyIdComp h hb) (homotopyIdComp h' hb') _ fun _ => HasProperty.pullback g hY hX

include h hb h' hb' in
/-- **Homotopy invariance of `Rep_sh^perf` for the regular representations.** Let `f`, `g` and the
homotopies be as in `isQuasiEquivalence_pullback`, and let the vertices of `X` and of `Y` be the
smooth maps to `M`. Then the pull-back along `f` restricts to a quasi-equivalence between the full
subcategories of `Rep_sh^perf(Y)` and `Rep_sh^perf(X)` on the representations such that the
cohomology of the fibres, with the internal differential, has locally constant dimension. The
condition on `X` follows from the condition on `Y`, see
`SimplicialPresheaf.HasManifoldVertices.of_relativeHomotopy`. -/
theorem isQuasiEquivalence_pullback_regular (hX : X.left.HasManifoldVertices)
    (hY : Y.left.HasManifoldVertices) :
    ((pullbackFunctor f).restrict (P := IsRegular.{u, v} hY) (Q := IsRegular.{u, v} hX)
      fun _ => IsRegular.pullback f hX hY).IsQuasiEquivalence :=
  DGFunctor.isQuasiEquivalence_restrict (pullbackFunctor f) (pullbackFunctor g)
    (homotopyIdComp h hb) (homotopyIdComp h' hb') _ fun _ => IsRegular.pullback g hY hX

end Invariance

/-! ### Examples

The hypotheses of the theorems on homotopy invariance can be satisfied, not only for `f = g = 𝟙`,
but also by maps which are not isomorphisms. For this let `A` be a set with an element `0`, and let
`K` be the simplicial set whose `n`-simplices are the functions `c` of two vertices of the
`n`-simplex with values in `A` and with `c i i = 0`. It has one vertex. For a simplex `τ` of `Δ[1]`
let `c_τ i j = c i j` if `τ i = τ j = 1`, and `c_τ i j = 0` otherwise. The map `(c, τ) ↦ c_τ` is a
homotopy from the constant map `c ↦ 0` to the identity of `K`, and it is constant on the vertex. So
for each `S` the projection from the product `S × K` to `S` and the morphism `σ ↦ (σ, 0)` are
inverse to each other up to homotopies which are relative to the constant simplices on the vertices
and preserve the base maps. -/

/-- The hypotheses of the theorems on homotopy invariance can be satisfied: for `f = g = 𝟙` the
constant homotopies are relative to the constant simplices on the vertices and preserve the base
maps. For maps which are not isomorphisms see `Example.isQuasiEquivalence_pullback_projection`. -/
example (X : Over (smoothSimplices I M)) : (pullbackFunctor.{u, v} (𝟙 X)).IsQuasiEquivalence :=
  isQuasiEquivalence_pullback (f := 𝟙 X) (g := 𝟙 X)
    (RelativeHomotopy.refl (𝟙 X : X ⟶ X).left) (RelativeHomotopy.preservesBase_refl (𝟙 X))
    (RelativeHomotopy.refl (𝟙 X : X ⟶ X).left) (RelativeHomotopy.preservesBase_refl (𝟙 X))

namespace Example

variable (A : Type u) [Zero A]

/-- The simplicial set `K`. Its `n`-simplices are the functions `c` which assign to two vertices `i`
and `j` of the `n`-simplex an element `c i j` of `A`, with `c i i = 0`. -/
def edgeFunctions : SSet.{u} where
  obj n := {c : Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → A // ∀ i, c i i = 0}
  map θ := ↾fun c => ⟨fun i j => c.1 (θ.unop.toOrderHom i) (θ.unop.toOrderHom j), fun _ => c.2 _⟩

variable {A} in
/-- The simplex `c_τ` of `K`, for simplices `c` of `K` and `τ` of `Δ[1]`: one has `c_τ i j = c i j`
if `τ i = τ j = 1`, and `c_τ i j = 0` otherwise. -/
def contract {n : ℕ} (c : (edgeFunctions A) _⦋n⦌) (τ : Δ[1] _⦋n⦌) : (edgeFunctions A) _⦋n⦌ :=
  ⟨fun i j => if (τ i : Fin 2) = 1 ∧ (τ j : Fin 2) = 1 then c.1 i j else 0, fun i =>
    (congrArg (ite _ · _) (c.2 i)).trans (ite_self _)⟩

/-- The product `S × K` as a simplicial presheaf over `M`. A vertex `(x, c)` has the same map to `M`
as the vertex `x` of `S`. -/
def productPresheaf (S : SimplicialPresheaf.{u} I M) : SimplicialPresheaf.{u} I M where
  toFunctor := S.toFunctor ⋙ MonoidalCategory.tensorRight (edgeFunctions A)
  base x := S.base x.1
  contMDiff_base x := S.contMDiff_base x.1
  base_map φ x := S.base_map φ x.1

/-- The projection from `S × K` to `S` as a morphism of simplicial presheaves over `M`. -/
def productFst (S : SimplicialPresheaf.{u} I M) : productPresheaf A S ⟶ S where
  toNatTrans :=
    { app := fun _ => { app := fun _ => ↾fun p => p.1, naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  base_app _ := rfl

variable (S : Over (smoothSimplices I M))

/-- The product `S × K`. The base map of a simplex `(σ, c)` is the base map of `σ`. -/
def product : Over (smoothSimplices I M) := Over.mk (productFst A S.left ≫ S.hom)

/-- The projection from `S × K` to `S`. -/
def projection : product A S ⟶ S := Over.homMk (productFst A S.left) rfl

/-- The morphism `σ ↦ (σ, 0)` from `S` to `S × K`. -/
def zeroSection : S ⟶ product A S :=
  Over.homMk
    { toNatTrans :=
        { app := fun _ =>
            { app := fun _ => ↾fun σ => (σ, ⟨fun _ _ => 0, fun _ => rfl⟩)
              naturality := fun _ _ _ => rfl }
          naturality := fun _ _ _ => rfl }
      base_app := fun _ => rfl } rfl

/-- The homotopy `((σ, c), τ) ↦ (σ, c_τ)` from `(σ, c) ↦ (σ, 0)` to the identity of `S × K`. -/
def contraction : RelativeHomotopy (projection A S ≫ zeroSection A S).left
    (𝟙 (product A S) : product A S ⟶ product A S).left where
  homotopy U :=
    { h :=
        { app := fun n => ↾fun p => (p.1.1, contract (n := n.unop.len) p.1.2 p.2)
          naturality := fun _ _ _ => rfl }
      h₀ := by
        refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun σ => ?_
        refine Prod.ext rfl (Subtype.ext (funext fun i => funext fun j => ?_))
        change (if (0 : Fin 2) = 1 ∧ (0 : Fin 2) = 1 then σ.2.1 i j else 0) = 0
        exact ite_eq_right (by decide)
      h₁ := by
        refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun σ => ?_
        refine Prod.ext rfl (Subtype.ext (funext fun i => funext fun j => ?_))
        change (if (1 : Fin 2) = 1 ∧ (1 : Fin 2) = 1 then σ.2.1 i j else 0) = σ.2.1 i j
        exact ite_eq_left ⟨rfl, rfl⟩
      rel := SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun p => p.1.2.elim }
  natural _ _ _ _ := rfl
  relative {U n} x τ θ := by
    have h (a b : Fin 1) : x.2.1 a b = 0 := Subsingleton.elim a b ▸ x.2.2 a
    exact Prod.ext rfl (Subtype.ext (funext fun i => funext fun j =>
      (congrArg (ite _ · _) (h _ _)).trans (ite_self _)))

/-- The homotopy preserves the base maps. -/
theorem preservesBase_contraction : (contraction A S).PreservesBase := fun _ _ => rfl

/-- The pull-back along the projection from `S × K` to `S` is a quasi-equivalence from
`Rep_sh^perf(S)` to `Rep_sh^perf(S × K)`. -/
theorem isQuasiEquivalence_pullback_projection :
    (pullbackFunctor.{u, v} (projection A S)).IsQuasiEquivalence :=
  isQuasiEquivalence_pullback (g := zeroSection A S) (RelativeHomotopy.refl (𝟙 S : S ⟶ S).left)
    (RelativeHomotopy.preservesBase_refl (𝟙 S)) (contraction A S) (preservesBase_contraction A S)

/-- If the vertices of `S` are the smooth maps to `M`, then so are the vertices of `S × K`, and the
pull-back along the projection restricts to a quasi-equivalence between the full subcategories on
the regular representations. -/
theorem isQuasiEquivalence_pullback_projection_regular (hS : S.left.HasManifoldVertices) :
    ((pullbackFunctor.{u, v} (projection A S)).restrict (P := IsRegular.{u, v} hS)
      (Q := IsRegular.{u, v} (hS.of_relativeHomotopy (contraction A S)))
      fun _ => IsRegular.pullback (projection A S) _ hS).IsQuasiEquivalence :=
  isQuasiEquivalence_pullback_regular (g := zeroSection A S)
    (RelativeHomotopy.refl (𝟙 S : S ⟶ S).left) (RelativeHomotopy.preservesBase_refl (𝟙 S))
    (contraction A S) (preservesBase_contraction A S) _ hS

variable {S} in
/-- The projection from `S × K` to `S` is not an isomorphism if `A` has an element `a ≠ 0` and if
`S` has an edge `σ`: it maps the edges `(σ, 0)` and `(σ, c)` with `c 0 1 = c 1 0 = a` to `σ`. -/
theorem not_isIso_projection [Nontrivial A] {U : Kernel.Bar.TestOpen} (σ : S.left.Simplex U 1) :
    ¬ IsIso (projection A S) := by
  intro _
  have h : Function.Injective (Hom.app (projection A S).left :
      (product A S).left.Simplex U 1 → S.left.Simplex U 1) :=
    Function.LeftInverse.injective (g := Hom.app (inv (projection A S)).left) fun p =>
      congrArg (fun e : product A S ⟶ product A S => Hom.app e.left p)
        (IsIso.hom_inv_id (projection A S))
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have e := @h (σ, ⟨fun _ _ => 0, fun _ => rfl⟩)
    (σ, ⟨fun i j => if i = j then 0 else a, fun _ => ite_eq_left rfl⟩) rfl
  exact ha (congrArg (fun p : (product A S).left.Simplex U 1 => p.2.1 0 1) e).symm

end Example

end RepSh

end GlobalResolutions
