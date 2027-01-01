module

public import GlobalResolutions.SheafifiedSections
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The sheafification of a presheaf of modules by families of germs

Let `X` be a topological space, `k` a commutative ring and `F` a presheaf of `k`-modules on the open
subsets of `X`. For an open subset `U` consider the families `(s_x)_{x ∈ U}` of elements of the
stalks of `F` which are locally given by sections of `F`. They form a sheaf. The morphism from `F`
to this sheaf maps a section to the family of its germs, and every morphism from `F` to a sheaf `G`
factors uniquely through it. So the sheaf of these families is the sheafification of `F`, and the
module `Γ(F)` of the file `SheafifiedSections` is the module of the global sections of the
sheafification `presheafToSheaf` of Mathlib. The isomorphism is natural in `F` and compatible with
the maps from `F(X)`. It also follows that presheaves of `k`-modules on `X` have a sheafification if
the modules live in a universe which contains the universe of `X`.

## Main definitions

* `ModulePresheaf.germPresheaf`, `ModulePresheaf.germSheafFunctor`: the sheaf of the families of
  germs which are locally given by sections, and the corresponding functor.
* `ModulePresheaf.germSheafAdjunction`: this functor is left adjoint to the inclusion of the sheaves
  into the presheaves.

## Main results

* `ModulePresheaf.isSheaf_germPresheaf`: the sheaf condition.
* `ModulePresheaf.germPresheafHomEquiv`: the universal property.
* `ModulePresheaf.hasWeakSheafify`: the existence of the sheafification.
* `ModulePresheaf.sheafifiedSectionsIso`: the natural isomorphism from `Γ(F)` to the global sections
  of `presheafToSheaf` of `F`. By `ModulePresheaf.sheafifiedSectionsIso_toSheafifiedSections` it is
  compatible with the maps from `F(X)`.
* `ModulePresheaf.sheafifiedComplexIso`: the same for complexes of presheaves, which are sheafified
  degreewise.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

namespace GlobalResolutions

universe w u v

namespace ModulePresheaf

variable {X : Type u} [TopologicalSpace X] {k : Type w} [CommRing k]

/-! ### The sheaf of families of germs -/

section GermPresheaf

variable (F : ModulePresheaf.{w, u, v} X k)

/-- The module of the sections over `U` of the sheafification of `F`: the families of elements of
the stalks at the points of `U` which are locally given by sections of `F`. -/
def sectionsOver (U : Opens X) : Submodule k (∀ x : U, F.Stalk x.1) where
  carrier := {s | ∀ x : U, ∃ (V : Opens X) (_ : x.1 ∈ V) (h : V ≤ U) (t : F.obj (op V)),
    ∀ (y : X) (hy : y ∈ V), s ⟨y, h hy⟩ = F.germ hy t}
  add_mem' {s s'} hs hs' x := by
    obtain ⟨V, hV, h, t, ht⟩ := hs x
    obtain ⟨W, hW, h', t', ht'⟩ := hs' x
    refine ⟨V ⊓ W, ⟨hV, hW⟩, inf_le_left.trans h,
      F.res inf_le_left t + F.res inf_le_right t', fun y hy => ?_⟩
    rw [map_add, germ_res, germ_res, Pi.add_apply, ht y hy.1, ht' y hy.2]
  zero_mem' x := ⟨U, x.2, le_rfl, 0, fun y hy => by rw [map_zero]; rfl⟩
  smul_mem' c s hs x := by
    obtain ⟨V, hV, h, t, ht⟩ := hs x
    exact ⟨V, hV, h, c • t, fun y hy => by rw [map_smul, Pi.smul_apply, ht y hy]⟩

/-- The presheaf `U ↦` families of germs over `U` which are locally given by sections of `F`. -/
def germPresheaf : ModulePresheaf.{w, u, max u v} X k where
  obj U := ModuleCat.of k (F.sectionsOver U.unop)
  map {U V} i := ModuleCat.ofHom
    { toFun := fun s => ⟨fun x => s.1 ⟨x.1, i.unop.le x.2⟩, fun x => by
        obtain ⟨W, hW, h, t, ht⟩ := s.2 ⟨x.1, i.unop.le x.2⟩
        refine ⟨W ⊓ V.unop, ⟨hW, x.2⟩, inf_le_right, F.res inf_le_left t, fun y hy => ?_⟩
        rw [germ_res]
        exact ht y hy.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

end GermPresheaf

section Sheaf

variable (F G : ModulePresheaf.{w, u, max u v} X k)

/-- The families of germs which are locally given by sections form a sheaf. -/
theorem isSheaf_germPresheaf :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (germPresheaf.{w, u, max u v} F) := by
  have := ModuleCat.hasLimitsOfSize.{u, u, max u v, w} (R := k)
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (X := TopCat.of X)
    (germPresheaf.{w, u, max u v} F)).mpr ?_
  intro ι U sf hsf
  have hU (x : (iSup U : Opens X)) : ∃ i, x.1 ∈ U i := Opens.mem_iSup.mp x.2
  have hs (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      (sf i).1 ⟨x, hi⟩ = (sf j).1 ⟨x, hj⟩ :=
    congrFun (congrArg Subtype.val (hsf i j)) ⟨x, hi, hj⟩
  refine ⟨⟨fun x => (sf (hU x).choose).1 ⟨x.1, (hU x).choose_spec⟩, fun x => ?_⟩, fun i => ?_,
    fun s h => ?_⟩
  · obtain ⟨V, hV, h, t, ht⟩ := (sf (hU x).choose).2 ⟨x.1, (hU x).choose_spec⟩
    have hV' : V ≤ iSup U := h.trans (le_iSup U _)
    exact ⟨V, hV, hV', t, fun y hy =>
      (hs _ _ y (hU ⟨y, hV' hy⟩).choose_spec (h hy)).trans (ht y hy)⟩
  · exact Subtype.ext (funext fun x => hs _ _ x.1 _ x.2)
  · exact Subtype.ext (funext fun x =>
      congrFun (congrArg Subtype.val (h (hU x).choose)) ⟨x.1, (hU x).choose_spec⟩)

variable {F G}

/-- A morphism of presheaves induces a morphism of the sheaves of families of germs. -/
def germPresheafMap (f : F ⟶ G) :
    germPresheaf.{w, u, max u v} F ⟶ germPresheaf.{w, u, max u v} G where
  app U := ModuleCat.ofHom
    { toFun := fun s => ⟨fun x => stalkMap f x.1 (s.1 x), fun x => by
        obtain ⟨V, hV, h, t, ht⟩ := s.2 x
        exact ⟨V, hV, h, (f.app (op V)).hom t, fun y hy => congrArg (stalkMap f y) (ht y hy)⟩⟩
      map_add' := fun s t => Subtype.ext (funext fun x => map_add _ (s.1 x) (t.1 x))
      map_smul' := fun c s => Subtype.ext (funext fun x => map_smul _ c (s.1 x)) }
  naturality _ _ _ := rfl

variable (F) in
/-- The morphism from `F` to the sheaf of families of germs. It maps a section to the family of its
germs. -/
def toGermPresheaf : F ⟶ germPresheaf.{w, u, max u v} F where
  app U := ModuleCat.ofHom
    { toFun := fun s => ⟨fun x => F.germ (U := U.unop) x.2 s, fun x =>
        ⟨U.unop, x.2, le_rfl, s, fun _ _ => rfl⟩⟩
      map_add' := fun s t => Subtype.ext (funext fun x => map_add _ s t)
      map_smul' := fun c s => Subtype.ext (funext fun x => map_smul _ c s) }
  naturality U V i := by
    ext s
    exact Subtype.ext (funext fun x => F.germ_res i.unop.le x.2 s)

/-- A morphism from the sheaf of families of germs to a sheaf `G` is determined by its composite
with `F ⟶ germPresheaf F`. -/
theorem germPresheaf_hom_ext (hG : Presheaf.IsSheaf (Opens.grothendieckTopology X) G)
    {f g : germPresheaf.{w, u, max u v} F ⟶ G}
    (h : F.toGermPresheaf ≫ f = F.toGermPresheaf ≫ g) : f = g := by
  have := ModuleCat.hasLimitsOfSize.{u, u, max u v, w} (R := k)
  ext U s
  choose V hV hVU t ht using s.2
  refine TopCat.Sheaf.eq_of_locally_eq' (X := TopCat.of X) ⟨G, hG⟩ V U.unop
    (fun x => homOfLE (hVU x)) (fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hV _⟩) _ _ fun x => ?_
  have e : (germPresheaf F).res (hVU x) s = (F.toGermPresheaf.app (op (V x))).hom (t x) :=
    Subtype.ext (funext fun y => ht x y.1 y.2)
  have h₁ := (app_res f (hVU x) s).symm.trans (congrArg (f.app (op (V x))).hom e)
  have h₂ := (app_res g (hVU x) s).symm.trans (congrArg (g.app (op (V x))).hom e)
  exact h₁.trans ((congrArg (fun q => (q.app (op (V x))).hom (t x)) h).trans h₂.symm)

/-- Two sections of a sheaf with the same germs are equal. -/
theorem eq_of_germ_eq (hG : Presheaf.IsSheaf (Opens.grothendieckTopology X) G) {U : Opens X}
    {s t : G.obj (op U)} (h : ∀ (x : X) (hx : x ∈ U), G.germ hx s = G.germ hx t) : s = t := by
  have := ModuleCat.hasLimitsOfSize.{u, u, max u v, w} (R := k)
  choose V hV hVU hVU' e using fun x : U => (G.germ_eq_germ_iff x.2 x.2 s t).mp (h x.1 x.2)
  exact TopCat.Sheaf.eq_of_locally_eq' (X := TopCat.of X) ⟨G, hG⟩ V U
    (fun x => homOfLE (hVU x)) (fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hV _⟩) _ _ e

/-- If `G` is a sheaf, then `G` is isomorphic to the sheaf of families of germs which are locally
given by sections. -/
theorem isIso_toGermPresheaf (hG : Presheaf.IsSheaf (Opens.grothendieckTopology X) G) :
    IsIso G.toGermPresheaf := by
  have := ModuleCat.hasLimitsOfSize.{u, u, max u v, w} (R := k)
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun U =>
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun s t h => ?_, fun s => ?_⟩
  · exact eq_of_germ_eq hG fun x hx => congrFun (congrArg Subtype.val h) ⟨x, hx⟩
  · choose V hV hVU t ht using s.2
    obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' (X := TopCat.of X) ⟨G, hG⟩ V U.unop
      (fun x => homOfLE (hVU x)) (fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hV _⟩) t
      fun x y => eq_of_germ_eq hG fun z hz => by
        refine (G.germ_res (inf_le_left : V x ⊓ V y ≤ V x) hz (t x)).trans
          (((ht x z hz.1).symm.trans (ht y z hz.2)).trans
            (G.germ_res (inf_le_right : V x ⊓ V y ≤ V y) hz (t y)).symm)
    refine ⟨g, Subtype.ext (funext fun x => ?_)⟩
    exact (G.germ_res (hVU x) (hV x) g).symm.trans
      ((congrArg (G.germ (hV x)) (hg x)).trans (ht x x.1 (hV x)).symm)

variable (X k) in
/-- The functor which maps a presheaf of modules to the sheaf of the families of germs which are
locally given by sections. -/
@[simps] def germSheafFunctor : ModulePresheaf.{w, u, max u v} X k ⥤
    Sheaf (Opens.grothendieckTopology X) (ModuleCat.{max u v} k) where
  obj F := ⟨germPresheaf.{w, u, max u v} F, isSheaf_germPresheaf F⟩
  map f := ⟨germPresheafMap f⟩
  map_id F := by
    ext U s
    exact Subtype.ext (funext fun x => LinearMap.congr_fun (stalkMap_id x.1) (s.1 x))
  map_comp f g := by
    ext U s
    exact Subtype.ext (funext fun x => LinearMap.congr_fun (stalkMap_comp f g x.1) (s.1 x))

/-- The morphism from `F` to the sheaf of families of germs is natural in `F`. -/
theorem toGermPresheaf_naturality (f : F ⟶ G) :
    f ≫ G.toGermPresheaf = F.toGermPresheaf ≫ germPresheafMap f := rfl

/-- The morphism from the sheaf of families of germs of `F` to a sheaf `G` through which a given
morphism from `F` to `G` factors. -/
def germPresheafLift (hG : Presheaf.IsSheaf (Opens.grothendieckTopology X) G) (f : F ⟶ G) :
    germPresheaf.{w, u, max u v} F ⟶ G :=
  have := isIso_toGermPresheaf hG
  germPresheafMap f ≫ inv G.toGermPresheaf

@[simp] theorem toGermPresheaf_comp_lift
    (hG : Presheaf.IsSheaf (Opens.grothendieckTopology X) G) (f : F ⟶ G) :
    F.toGermPresheaf ≫ germPresheafLift hG f = f := by
  have := isIso_toGermPresheaf hG
  rw [germPresheafLift, ← Category.assoc, ← toGermPresheaf_naturality, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

/-- The universal property of the sheaf of families of germs: the morphisms from it to a sheaf `G`
correspond to the morphisms from `F` to `G`. -/
@[simps] def germPresheafHomEquiv (hG : Presheaf.IsSheaf (Opens.grothendieckTopology X) G) :
    (germPresheaf.{w, u, max u v} F ⟶ G) ≃ (F ⟶ G) where
  toFun g := F.toGermPresheaf ≫ g
  invFun f := germPresheafLift hG f
  left_inv _ := germPresheaf_hom_ext hG (toGermPresheaf_comp_lift hG _)
  right_inv f := toGermPresheaf_comp_lift hG f

variable (X k) in
/-- The sheaf of the families of germs which are locally given by sections is the sheafification:
the functor `germSheafFunctor` is left adjoint to the inclusion of the sheaves into the presheaves.
The unit of the adjunction maps a section to the family of its germs. -/
def germSheafAdjunction : germSheafFunctor.{w, u, v} X k ⊣
    sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{max u v} k) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F G =>
        (ObjectProperty.fullyFaithfulι _).homEquiv.trans (germPresheafHomEquiv G.property)
      homEquiv_naturality_left_symm := fun {F' F G} f g => by
        refine ObjectProperty.hom_ext _ (germPresheaf_hom_ext G.property ?_)
        refine (toGermPresheaf_comp_lift G.property (f ≫ g)).trans ?_
        refine (congrArg (f ≫ ·) (toGermPresheaf_comp_lift G.property g)).symm.trans ?_
        rfl
      homEquiv_naturality_right := fun f g => rfl }

@[simp] theorem germSheafAdjunction_unit_app (F : ModulePresheaf.{w, u, max u v} X k) :
    (germSheafAdjunction.{w, u, v} X k).unit.app F = F.toGermPresheaf := rfl

/-- Every presheaf of `k`-modules on `X` has a sheafification, if the modules live in a universe
which contains the universe of `X`. -/
instance hasWeakSheafify :
    HasWeakSheafify (Opens.grothendieckTopology X) (ModuleCat.{max u v} k) :=
  ⟨_, ⟨germSheafAdjunction.{w, u, v} X k⟩⟩

variable (X k) in
/-- The sheaf of the families of germs which are locally given by sections is the sheafification in
the sense of Mathlib, naturally in `F`. -/
def germSheafIso : germSheafFunctor.{w, u, v} X k ≅
    presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{max u v} k) :=
  (germSheafAdjunction.{w, u, v} X k).leftAdjointUniq (sheafificationAdjunction _ _)

/-- The isomorphism `germSheafIso` is compatible with the morphisms from `F` to both sheaves. -/
theorem toGermPresheaf_comp_germSheafIso (F : ModulePresheaf.{w, u, max u v} X k) :
    F.toGermPresheaf ≫ ((germSheafIso.{w, u, v} X k).hom.app F).hom =
      toSheafify (Opens.grothendieckTopology X) F :=
  Adjunction.unit_leftAdjointUniq_hom_app (germSheafAdjunction.{w, u, v} X k)
    (sheafificationAdjunction _ _) F

/-- The elements of `Γ(F)` are the sections over `X` of the sheaf of families of germs. -/
@[simps] def sheafifiedSectionsEquiv (F : ModulePresheaf.{w, u, v} X k) :
    F.sheafifiedSections ≃ₗ[k] F.sectionsOver ⊤ where
  toFun s := ⟨fun x => s.1 x.1, fun x => by
    obtain ⟨U, hx, t, ht⟩ := s.2 x.1
    exact ⟨U, hx, le_top, t, ht⟩⟩
  invFun s := ⟨fun x => s.1 ⟨x, trivial⟩, fun x => by
    obtain ⟨U, hx, _, t, ht⟩ := s.2 ⟨x, trivial⟩
    exact ⟨U, hx, t, ht⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (X k) in
/-- **The module `Γ(F)` is the module of the global sections of the sheafification of `F`.** The
functor `F ↦ Γ(F)` is naturally isomorphic to the functor which maps `F` to the sections over `X` of
Mathlib's sheafification `presheafToSheaf` of `F`. -/
def sheafifiedSectionsIso : sheafifiedSectionsFunctor.{w, u, max u v} X k ≅
    presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{max u v} k) ⋙
      sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op ⊤) :=
  (NatIso.ofComponents (F := sheafifiedSectionsFunctor.{w, u, max u v} X k)
      (G := germSheafFunctor.{w, u, v} X k ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op ⊤))
      (fun F => (sheafifiedSectionsEquiv F).toModuleIso) fun _ => rfl) ≪≫
    Functor.isoWhiskerRight (germSheafIso.{w, u, v} X k)
      (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op ⊤))

/-- The isomorphism `sheafifiedSectionsIso` maps the image of a section `s ∈ F(X)` in `Γ(F)` to the
image of `s` in the sheafification of `F`. -/
theorem sheafifiedSectionsIso_toSheafifiedSections (F : ModulePresheaf.{w, u, max u v} X k)
    (s : F.obj (op ⊤)) :
    ((sheafifiedSectionsIso.{w, u, v} X k).hom.app F).hom (F.toSheafifiedSections s) =
      ((toSheafify (Opens.grothendieckTopology X) F).app (op ⊤)).hom s :=
  congrArg (fun f => (f.app (op ⊤)).hom s) (toGermPresheaf_comp_germSheafIso F)

instance : (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{max u v} k) ⋙
    sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op ⊤)).Additive :=
  Functor.additive_of_iso (sheafifiedSectionsIso.{w, u, v} X k)

variable (X k) in
/-- Let `K` be a complex of presheaves of modules. The complex `Γ(K)` is naturally isomorphic to the
complex of the global sections of the sheafification of `K`, where the sheafification and the global
sections are taken in each degree. -/
def sheafifiedComplexIso {ι : Type*} (c : ComplexShape ι) :
    (sheafifiedSectionsFunctor.{w, u, max u v} X k).mapHomologicalComplex c ≅
      (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{max u v} k) ⋙
        sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op ⊤)).mapHomologicalComplex c :=
  NatIso.mapHomologicalComplex (sheafifiedSectionsIso.{w, u, v} X k) c

end Sheaf

end ModulePresheaf

end GlobalResolutions
