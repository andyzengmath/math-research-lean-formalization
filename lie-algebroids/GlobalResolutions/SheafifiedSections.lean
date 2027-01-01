module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Topology.Sets.OpenCover

/-!
# Global sections of the sheafification of a presheaf of modules

Let `X` be a topological space, `k` a commutative ring and `F` a presheaf of `k`-modules on the open
subsets of `X`. We describe the module `Γ(F)` of the global sections of the sheafification of `F`
by germs: its elements are the families `(s_x)` of elements of the stalks of `F` which are locally
given by sections of `F`. Equivalently, an element of `Γ(F)` is given by an open cover `(O_i)` of
`X` and by sections `a_i ∈ F(O_i)` which agree locally on the intersections `O_i ∩ O_j`, and two
such data define the same element iff they agree locally.

Morphisms of presheaves and bilinear maps `F × G → H` of presheaves induce linear maps
`Γ(F) → Γ(G)` and bilinear maps `Γ(F) × Γ(G) → Γ(H)`. An identity between compositions of such maps
which holds for the sections over all open subsets holds for the induced maps, because finitely many
elements of stalks at a point are represented by sections over a common neighbourhood.

The file `ModuleSheafification` shows that `Γ(F)` is the module of the global sections of the
sheafification of `F` in the sense of Mathlib, naturally in `F`.

## Main definitions

* `ModulePresheaf`: presheaves of `k`-modules on `X`, with the restrictions `ModulePresheaf.res`,
  the stalks `ModulePresheaf.Stalk` and the germs `ModulePresheaf.germ`.
* `ModulePresheaf.sheafifiedSections`: the module `Γ(F)`.
* `ModulePresheaf.toSheafifiedSections`: the map `F(X) → Γ(F)`.
* `ModulePresheaf.sheafifiedMap`, `ModulePresheaf.sheafifiedSectionsFunctor`: the functoriality of
  `Γ(F)`.
* `ModulePresheaf.Bilinear`, `ModulePresheaf.Bilinear.sheafified`: bilinear maps of presheaves and
  the induced bilinear maps. A section over `X` can be inserted as the left or the right argument,
  see `ModulePresheaf.Bilinear.left` and `ModulePresheaf.Bilinear.right`.
* `ModulePresheaf.AgreeLocally`, `ModulePresheaf.glue`: local data for elements of `Γ(F)`.

## Main results

* `ModulePresheaf.Bilinear.sheafified_assoc`, `ModulePresheaf.Bilinear.sheafified_left_unit`,
  `ModulePresheaf.Bilinear.sheafified_right_unit`, `ModulePresheaf.Bilinear.sheafified_leibniz`,
  `ModulePresheaf.Bilinear.sheafifiedMap_sheafified`: associativity, units, the Leibniz rule and the
  compatibility with morphisms pass to the induced maps.
* `ModulePresheaf.exists_glue`, `ModulePresheaf.glue_eq_glue_iff`: the description of `Γ(F)` by
  local data. The induced maps are described by `ModulePresheaf.sheafifiedMap_glue` and
  `ModulePresheaf.Bilinear.sheafified_glue`.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

namespace GlobalResolutions

universe w u v

/-- A presheaf of `k`-modules on the open subsets of a topological space `X`. -/
abbrev ModulePresheaf (X : Type u) [TopologicalSpace X] (k : Type w) [CommRing k] :=
  (Opens X)ᵒᵖ ⥤ ModuleCat.{v} k

namespace ModulePresheaf

variable {X : Type u} [TopologicalSpace X] {k : Type w} [CommRing k]

/-! ### Restrictions, stalks and germs -/

section Stalk

variable (F : ModulePresheaf.{w, u, v} X k)

/-- The restriction of sections to a smaller open subset. -/
def res {U V : Opens X} (h : V ≤ U) : F.obj (op U) →ₗ[k] F.obj (op V) :=
  (F.map (homOfLE h).op).hom

@[simp] theorem res_self {U : Opens X} (h : U ≤ U) (s : F.obj (op U)) : F.res h s = s :=
  congrArg (fun f => f.hom s) (F.map_id (op U))

@[simp] theorem res_res {U V W : Opens X} (h : V ≤ U) (h' : W ≤ V) (s : F.obj (op U)) :
    F.res h' (F.res h s) = F.res (h'.trans h) s :=
  (congrArg (fun f => f.hom s) (F.map_comp (homOfLE h).op (homOfLE h').op)).symm

instance (x : X) : DirectedSystem (ι := (OpenNhdsOf x)ᵒᵈ)
    (fun U => F.obj (op (OrderDual.ofDual U).toOpens))
    (fun U V h => F.res (U := (OrderDual.ofDual U).toOpens) (V := (OrderDual.ofDual V).toOpens) h)
    where
  map_self _ s := F.res_self _ s
  map_map _ _ _ _ _ s := F.res_res _ _ s

/-- The stalk of `F` at `x`: the direct limit of the modules of sections over the open
neighbourhoods of `x`. -/
def Stalk (x : X) : Type (max u v) :=
  DirectLimit (ι := (OpenNhdsOf x)ᵒᵈ) (fun U => F.obj (op (OrderDual.ofDual U).toOpens))
    (fun U V h => F.res (U := (OrderDual.ofDual U).toOpens) (V := (OrderDual.ofDual V).toOpens) h)

instance (x : X) : AddCommGroup (F.Stalk x) :=
  inferInstanceAs (AddCommGroup (DirectLimit (ι := (OpenNhdsOf x)ᵒᵈ) _ _))

instance (x : X) : Module k (F.Stalk x) :=
  inferInstanceAs (Module k (DirectLimit (ι := (OpenNhdsOf x)ᵒᵈ) _ _))

variable {x : X} {U V : Opens X}

/-- The germ at `x` of a section over an open neighbourhood of `x`. -/
def germ (hx : x ∈ U) : F.obj (op U) →ₗ[k] F.Stalk x :=
  DirectLimit.Module.of k (OpenNhdsOf x)ᵒᵈ (fun U => F.obj (op (OrderDual.ofDual U).toOpens))
    (fun U V h => F.res (U := (OrderDual.ofDual U).toOpens) (V := (OrderDual.ofDual V).toOpens) h)
    (OrderDual.toDual ⟨U, hx⟩)

/-- The germ of a section depends only on the restriction to a smaller neighbourhood. -/
@[simp] theorem germ_res (h : V ≤ U) (hx : x ∈ V) (s : F.obj (op U)) :
    F.germ hx (F.res h s) = F.germ (h hx) s :=
  DirectLimit.Module.of_f (R := k) (ι := (OpenNhdsOf x)ᵒᵈ)
    (G := fun U => F.obj (op (OrderDual.ofDual U).toOpens))
    (f := fun U V h => F.res (U := (OrderDual.ofDual U).toOpens)
      (V := (OrderDual.ofDual V).toOpens) h)
    (i := OrderDual.toDual ⟨U, h hx⟩) (j := OrderDual.toDual ⟨V, hx⟩) (hij := h) (x := s)

/-- Every element of the stalk at `x` is the germ of a section over a neighbourhood of `x`. -/
theorem exists_germ (s : F.Stalk x) :
    ∃ (U : Opens X) (hx : x ∈ U) (t : F.obj (op U)), F.germ hx t = s := by
  obtain ⟨⟨⟨U, hx⟩, t⟩, h⟩ := Quotient.exists_rep s
  exact ⟨U, hx, t, h⟩

/-- Two sections have the same germ at `x` iff they agree on a neighbourhood of `x`. -/
theorem germ_eq_germ_iff (hU : x ∈ U) (hV : x ∈ V) (s : F.obj (op U)) (t : F.obj (op V)) :
    F.germ hU s = F.germ hV t ↔
      ∃ (W : Opens X) (_ : x ∈ W) (h : W ≤ U) (h' : W ≤ V), F.res h s = F.res h' t := by
  refine ⟨fun h => ?_, fun ⟨W, hx, h, h', e⟩ => ?_⟩
  · obtain ⟨⟨W, hx⟩, h, h', e⟩ := Quotient.exact h
    exact ⟨W, hx, h, h', e⟩
  · rw [← F.germ_res h hx, e, F.germ_res h' hx]

/-- Two elements of stalks at `x`, possibly of different presheaves, are the germs of sections
over the same neighbourhood of `x`. -/
theorem exists_germ₂ (G : ModulePresheaf.{w, u, v} X k) (s : F.Stalk x) (t : G.Stalk x) :
    ∃ (U : Opens X) (hx : x ∈ U) (a : F.obj (op U)) (b : G.obj (op U)),
      F.germ hx a = s ∧ G.germ hx b = t := by
  obtain ⟨U, hU, a, rfl⟩ := F.exists_germ s
  obtain ⟨V, hV, b, rfl⟩ := G.exists_germ t
  exact ⟨U ⊓ V, ⟨hU, hV⟩, F.res inf_le_left a, G.res inf_le_right b, F.germ_res _ _ a,
    G.germ_res _ _ b⟩

/-- Three elements of stalks at `x` are the germs of sections over the same neighbourhood
of `x`. -/
theorem exists_germ₃ (G H : ModulePresheaf.{w, u, v} X k) (s : F.Stalk x) (t : G.Stalk x)
    (r : H.Stalk x) :
    ∃ (U : Opens X) (hx : x ∈ U) (a : F.obj (op U)) (b : G.obj (op U)) (c : H.obj (op U)),
      F.germ hx a = s ∧ G.germ hx b = t ∧ H.germ hx c = r := by
  obtain ⟨U, hU, a, b, rfl, rfl⟩ := F.exists_germ₂ G s t
  obtain ⟨V, hV, c, rfl⟩ := H.exists_germ r
  exact ⟨U ⊓ V, ⟨hU, hV⟩, F.res inf_le_left a, G.res inf_le_left b, H.res inf_le_right c,
    F.germ_res _ _ a, G.germ_res _ _ b, H.germ_res _ _ c⟩

/-- A linear map on the stalk at `x` is determined by its values at germs. -/
theorem stalk_hom_ext {P : Type*} [AddCommGroup P] [Module k P] {f g : F.Stalk x →ₗ[k] P}
    (h : ∀ (U : Opens X) (hx : x ∈ U) (s : F.obj (op U)), f (F.germ hx s) = g (F.germ hx s)) :
    f = g := by
  ext s
  obtain ⟨U, hx, t, rfl⟩ := F.exists_germ s
  exact h U hx t

variable (x) in
/-- Linear maps on the modules of sections over the neighbourhoods of `x` which are compatible
with the restrictions give a linear map on the stalk. -/
def stalkLift {P : Type*} [AddCommGroup P] [Module k P]
    (g : ∀ U : Opens X, x ∈ U → F.obj (op U) →ₗ[k] P)
    (hg : ∀ (U V : Opens X) (h : V ≤ U) (hx : x ∈ V) (s : F.obj (op U)),
      g V hx (F.res h s) = g U (h hx) s) : F.Stalk x →ₗ[k] P :=
  DirectLimit.Module.lift k (OpenNhdsOf x)ᵒᵈ (fun U => F.obj (op (OrderDual.ofDual U).toOpens))
    (fun U V h => F.res (U := (OrderDual.ofDual U).toOpens) (V := (OrderDual.ofDual V).toOpens) h)
    (fun U => g (OrderDual.ofDual U).toOpens (OrderDual.ofDual U).mem)
    (fun _ V h s => hg _ _ h (OrderDual.ofDual V).mem s)

@[simp] theorem stalkLift_germ {P : Type*} [AddCommGroup P] [Module k P]
    (g : ∀ U : Opens X, x ∈ U → F.obj (op U) →ₗ[k] P)
    (hg : ∀ (U V : Opens X) (h : V ≤ U) (hx : x ∈ V) (s : F.obj (op U)),
      g V hx (F.res h s) = g U (h hx) s) (hx : x ∈ U) (s : F.obj (op U)) :
    F.stalkLift x g hg (F.germ hx s) = g U hx s := rfl

end Stalk

/-! ### The global sections of the sheafification -/

section Sections

variable (F : ModulePresheaf.{w, u, v} X k)

/-- The module `Γ(F)` of the global sections of the sheafification of `F`. Its elements are the
families `(s_x)` of elements of the stalks which are locally given by sections of `F`: every point
has an open neighbourhood `U` and a section `t ∈ F(U)` such that `s_y` is the germ of `t` at `y` for
all `y ∈ U`. -/
def sheafifiedSections : Submodule k (∀ x : X, F.Stalk x) where
  carrier := {s | ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (t : F.obj (op U)),
    ∀ (y : X) (hy : y ∈ U), s y = F.germ hy t}
  add_mem' {s s'} hs hs' x := by
    obtain ⟨U, hU, t, ht⟩ := hs x
    obtain ⟨V, hV, t', ht'⟩ := hs' x
    refine ⟨U ⊓ V, ⟨hU, hV⟩, F.res inf_le_left t + F.res inf_le_right t', fun y hy => ?_⟩
    rw [map_add, germ_res, germ_res, Pi.add_apply, ht y hy.1, ht' y hy.2]
  zero_mem' x := ⟨⊤, trivial, 0, fun y hy => by rw [map_zero]; rfl⟩
  smul_mem' c s hs x := by
    obtain ⟨U, hU, t, ht⟩ := hs x
    exact ⟨U, hU, c • t, fun y hy => by rw [map_smul, Pi.smul_apply, ht y hy]⟩

variable {F}

theorem mem_sheafifiedSections_iff {s : ∀ x : X, F.Stalk x} :
    s ∈ F.sheafifiedSections ↔ ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (t : F.obj (op U)),
      ∀ (y : X) (hy : y ∈ U), s y = F.germ hy t := Iff.rfl

/-- Two elements of `Γ(F)` are equal if they have the same values in all stalks. -/
@[ext] theorem sheafifiedSections_ext {s t : F.sheafifiedSections}
    (h : ∀ x, s.1 x = t.1 x) : s = t := Subtype.ext (funext h)

variable (F)

/-- The linear map from the sections of `F` over `X` to the global sections of the sheafification.
It maps a section to the family of its germs. -/
def toSheafifiedSections : F.obj (op ⊤) →ₗ[k] F.sheafifiedSections where
  toFun s := ⟨fun x => F.germ (Opens.mem_top x) s, fun _ => ⟨⊤, trivial, s, fun _ _ => rfl⟩⟩
  map_add' s t := Subtype.ext (funext fun _ => map_add _ s t)
  map_smul' c s := Subtype.ext (funext fun _ => map_smul _ c s)

@[simp] theorem toSheafifiedSections_apply (s : F.obj (op ⊤)) (x : X) :
    (F.toSheafifiedSections s).1 x = F.germ (Opens.mem_top x) s := rfl

end Sections

/-! ### Morphisms of presheaves -/

section Morphisms

variable {F G H : ModulePresheaf.{w, u, v} X k}

/-- A morphism of presheaves commutes with the restrictions. -/
theorem app_res (f : F ⟶ G) {U V : Opens X} (h : V ≤ U) (s : F.obj (op U)) :
    (f.app (op V)).hom (F.res h s) = G.res h ((f.app (op U)).hom s) :=
  congrArg (fun g => g.hom s) (f.naturality (homOfLE h).op)

/-- The linear map on the stalks at `x` which is given by a morphism of presheaves. -/
def stalkMap (f : F ⟶ G) (x : X) : F.Stalk x →ₗ[k] G.Stalk x :=
  F.stalkLift x (fun U hx => (G.germ hx).comp (f.app (op U)).hom) fun U V h hx s => by
    simp only [LinearMap.comp_apply, app_res, germ_res]

@[simp] theorem stalkMap_germ (f : F ⟶ G) {U : Opens X} {x : X} (hx : x ∈ U)
    (s : F.obj (op U)) : stalkMap f x (F.germ hx s) = G.germ hx ((f.app (op U)).hom s) := rfl

/-- The linear map `Γ(F) → Γ(G)` which is given by a morphism `F ⟶ G` of presheaves. -/
def sheafifiedMap (f : F ⟶ G) : F.sheafifiedSections →ₗ[k] G.sheafifiedSections where
  toFun s := ⟨fun x => stalkMap f x (s.1 x), fun x => by
    obtain ⟨U, hx, t, ht⟩ := s.2 x
    exact ⟨U, hx, (f.app (op U)).hom t, fun y hy => congrArg (stalkMap f y) (ht y hy)⟩⟩
  map_add' s t := Subtype.ext (funext fun x => map_add _ (s.1 x) (t.1 x))
  map_smul' c s := Subtype.ext (funext fun x => map_smul _ c (s.1 x))

@[simp] theorem sheafifiedMap_apply (f : F ⟶ G) (s : F.sheafifiedSections) (x : X) :
    (sheafifiedMap f s).1 x = stalkMap f x (s.1 x) := rfl

theorem stalkMap_id (x : X) : stalkMap (𝟙 F) x = LinearMap.id :=
  F.stalk_hom_ext fun _ _ _ => rfl

theorem stalkMap_comp (f : F ⟶ G) (g : G ⟶ H) (x : X) :
    stalkMap (f ≫ g) x = (stalkMap g x).comp (stalkMap f x) :=
  F.stalk_hom_ext fun _ _ _ => rfl

theorem stalkMap_add (f g : F ⟶ G) (x : X) : stalkMap (f + g) x = stalkMap f x + stalkMap g x :=
  F.stalk_hom_ext fun _ hx _ => map_add (G.germ hx) _ _

theorem sheafifiedMap_id : sheafifiedMap (𝟙 F) = LinearMap.id :=
  LinearMap.ext fun s => Subtype.ext (funext fun x => LinearMap.congr_fun (stalkMap_id x) (s.1 x))

theorem sheafifiedMap_comp (f : F ⟶ G) (g : G ⟶ H) :
    sheafifiedMap (f ≫ g) = (sheafifiedMap g).comp (sheafifiedMap f) :=
  LinearMap.ext fun s => Subtype.ext
    (funext fun x => LinearMap.congr_fun (stalkMap_comp f g x) (s.1 x))

theorem sheafifiedMap_add (f g : F ⟶ G) :
    sheafifiedMap (f + g) = sheafifiedMap f + sheafifiedMap g :=
  LinearMap.ext fun s => Subtype.ext
    (funext fun x => LinearMap.congr_fun (stalkMap_add f g x) (s.1 x))

theorem sheafifiedMap_sub (f g : F ⟶ G) :
    sheafifiedMap (f - g) = sheafifiedMap f - sheafifiedMap g :=
  eq_sub_of_add_eq (a := sheafifiedMap (f - g)) (b := sheafifiedMap f) (c := sheafifiedMap g)
    (by rw [← sheafifiedMap_add, sub_add_cancel])

/-- The map `F(X) → Γ(F)` is natural. -/
theorem sheafifiedMap_toSheafifiedSections (f : F ⟶ G) (s : F.obj (op ⊤)) :
    sheafifiedMap f (F.toSheafifiedSections s) =
      G.toSheafifiedSections ((f.app (op ⊤)).hom s) := rfl

variable (X k) in
/-- The functor which maps a presheaf of `k`-modules to the module of the global sections of its
sheafification. -/
@[simps] def sheafifiedSectionsFunctor :
    ModulePresheaf.{w, u, v} X k ⥤ ModuleCat.{max u v} k where
  obj F := ModuleCat.of k F.sheafifiedSections
  map f := ModuleCat.ofHom (sheafifiedMap f)
  map_id _ := congrArg ModuleCat.ofHom sheafifiedMap_id
  map_comp f g := congrArg ModuleCat.ofHom (sheafifiedMap_comp f g)

instance : (sheafifiedSectionsFunctor.{w, u, v} X k).Additive where
  map_add {_ _ f g} := congrArg ModuleCat.ofHom (sheafifiedMap_add f g)

end Morphisms

/-! ### Bilinear maps -/

/-- A bilinear map `F × G → H` of presheaves of modules: bilinear maps `F(U) × G(U) → H(U)` for all
open subsets `U`, which commute with the restrictions. -/
structure Bilinear (F G H : ModulePresheaf.{w, u, v} X k) where
  /-- The bilinear map on the sections over `U`. -/
  app (U : Opens X) : F.obj (op U) →ₗ[k] G.obj (op U) →ₗ[k] H.obj (op U)
  /-- The bilinear maps commute with the restrictions. -/
  res_app {U V : Opens X} (h : V ≤ U) (s : F.obj (op U)) (t : G.obj (op U)) :
    H.res h (app U s t) = app V (F.res h s) (G.res h t)

namespace Bilinear

variable {F G H : ModulePresheaf.{w, u, v} X k} (b : Bilinear F G H)

/-- The bilinear map on the stalks at `x`. -/
def stalk (x : X) : F.Stalk x →ₗ[k] G.Stalk x →ₗ[k] H.Stalk x :=
  F.stalkLift x
    (fun U hU => LinearMap.flip (G.stalkLift x
      (fun V hV => LinearMap.flip (((b.app (U ⊓ V)).compl₁₂ (F.res inf_le_left)
        (G.res inf_le_right)).compr₂ (H.germ ⟨hU, hV⟩)))
      fun V W h hW t => by
        ext s
        simp only [LinearMap.flip_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
        rw [← H.germ_res (inf_le_inf_left U h) ⟨hU, hW⟩, b.res_app]
        simp only [res_res]))
    fun U V h hV s => by
      refine G.stalk_hom_ext fun W hW t => ?_
      simp only [LinearMap.flip_apply, stalkLift_germ, LinearMap.compr₂_apply,
        LinearMap.compl₁₂_apply]
      rw [← H.germ_res (inf_le_inf_right W h) ⟨hV, hW⟩, b.res_app]
      simp only [res_res]

/-- On germs of sections over the same neighbourhood the bilinear map is given by the bilinear map
on the sections over this neighbourhood. -/
@[simp] theorem stalk_germ {U : Opens X} {x : X} (hx : x ∈ U) (s : F.obj (op U))
    (t : G.obj (op U)) : b.stalk x (F.germ hx s) (G.germ hx t) = H.germ hx (b.app U s t) := by
  rw [← H.germ_res (inf_le_left : U ⊓ U ≤ U) ⟨hx, hx⟩, b.res_app]
  rfl

/-- The bilinear map `Γ(F) × Γ(G) → Γ(H)` which is given by a bilinear map of presheaves. -/
def sheafified : F.sheafifiedSections →ₗ[k] G.sheafifiedSections →ₗ[k] H.sheafifiedSections :=
  LinearMap.mk₂ k
    (fun s t => ⟨fun x => b.stalk x (s.1 x) (t.1 x), fun x => by
      obtain ⟨U, hU, a, ha⟩ := s.2 x
      obtain ⟨V, hV, c, hc⟩ := t.2 x
      refine ⟨U ⊓ V, ⟨hU, hV⟩, b.app _ (F.res inf_le_left a) (G.res inf_le_right c),
        fun y hy => ?_⟩
      beta_reduce
      rw [ha y hy.1, hc y hy.2, ← F.germ_res inf_le_left hy, ← G.germ_res inf_le_right hy,
        stalk_germ]⟩)
    (fun s s' t => Subtype.ext (funext fun x => LinearMap.map_add₂ _ (s.1 x) (s'.1 x) (t.1 x)))
    (fun c s t => Subtype.ext (funext fun x => LinearMap.map_smul₂ _ c (s.1 x) (t.1 x)))
    (fun s t t' => Subtype.ext (funext fun x => map_add _ (t.1 x) (t'.1 x)))
    (fun c s t => Subtype.ext (funext fun x => map_smul _ c (t.1 x)))

@[simp] theorem sheafified_apply (s : F.sheafifiedSections) (t : G.sheafifiedSections) (x : X) :
    (b.sheafified s t).1 x = b.stalk x (s.1 x) (t.1 x) := rfl

/-- The induced map is compatible with the maps from the sections over `X`. -/
theorem sheafified_toSheafifiedSections (s : F.obj (op ⊤)) (t : G.obj (op ⊤)) :
    b.sheafified (F.toSheafifiedSections s) (G.toSheafifiedSections t) =
      H.toSheafifiedSections (b.app ⊤ s t) :=
  Subtype.ext (funext fun x => b.stalk_germ (Opens.mem_top x) s t)

/-- The morphism of presheaves `t ↦ b(e, t)` for a section `e` of `F` over `X`. -/
def left (e : F.obj (op ⊤)) : G ⟶ H where
  app U := ModuleCat.ofHom (b.app U.unop (F.res le_top e))
  naturality U V i := by
    ext t
    refine (congrArg (fun e' => b.app V.unop e' (G.res i.unop.le t))
      (F.res_res le_top i.unop.le e)).symm.trans ?_
    exact (b.res_app i.unop.le (F.res le_top e) t).symm

/-- The morphism of presheaves `s ↦ b(s, e)` for a section `e` of `G` over `X`. -/
def right (e : G.obj (op ⊤)) : F ⟶ H where
  app U := ModuleCat.ofHom ((b.app U.unop).flip (G.res le_top e))
  naturality U V i := by
    ext s
    refine (congrArg (fun e' => b.app V.unop (F.res i.unop.le s) e')
      (G.res_res le_top i.unop.le e)).symm.trans ?_
    exact (b.res_app i.unop.le s (G.res le_top e)).symm

theorem sheafifiedMap_left (e : F.obj (op ⊤)) (t : G.sheafifiedSections) :
    sheafifiedMap (b.left e) t = b.sheafified (F.toSheafifiedSections e) t := by
  ext x
  obtain ⟨U, hx, t', ht⟩ := G.exists_germ (t.1 x)
  rw [sheafified_apply, sheafifiedMap_apply, ← ht, toSheafifiedSections_apply,
    ← F.germ_res (le_top : U ≤ ⊤) hx, stalk_germ]
  rfl

theorem sheafifiedMap_right (e : G.obj (op ⊤)) (s : F.sheafifiedSections) :
    sheafifiedMap (b.right e) s = b.sheafified s (G.toSheafifiedSections e) := by
  ext x
  obtain ⟨U, hx, s', hs⟩ := F.exists_germ (s.1 x)
  rw [sheafified_apply, sheafifiedMap_apply, ← hs, toSheafifiedSections_apply,
    ← G.germ_res (le_top : U ≤ ⊤) hx, stalk_germ]
  rfl

end Bilinear

/-! ### Identities between compositions of bilinear maps -/

section Identities

variable {F F' G G' H H' P Q : ModulePresheaf.{w, u, v} X k}

/-- If `b₂(b₁(s, t), r) = b₄(s, b₃(t, r))` holds for the sections over all open subsets, then it
holds for the induced maps on the global sections of the sheafifications. -/
theorem Bilinear.sheafified_assoc {b₁ : Bilinear F G P} {b₂ : Bilinear P H H'}
    {b₃ : Bilinear G H Q} {b₄ : Bilinear F Q H'}
    (h : ∀ (U : Opens X) (s : F.obj (op U)) (t : G.obj (op U)) (r : H.obj (op U)),
      b₂.app U (b₁.app U s t) r = b₄.app U s (b₃.app U t r))
    (s : F.sheafifiedSections) (t : G.sheafifiedSections) (r : H.sheafifiedSections) :
    b₂.sheafified (b₁.sheafified s t) r = b₄.sheafified s (b₃.sheafified t r) := by
  ext x
  obtain ⟨U, hx, s', t', r', hs, ht, hr⟩ := F.exists_germ₃ G H (s.1 x) (t.1 x) (r.1 x)
  simp only [Bilinear.sheafified_apply, ← hs, ← ht, ← hr, Bilinear.stalk_germ, h]

/-- If `b(e, t) = t` holds for the restrictions of a section `e` over `X` and for the sections `t`
over all open subsets, then it holds for the induced map. -/
theorem Bilinear.sheafified_left_unit {b : Bilinear F G G} {e : F.obj (op ⊤)}
    (h : ∀ (U : Opens X) (t : G.obj (op U)), b.app U (F.res le_top e) t = t)
    (t : G.sheafifiedSections) : b.sheafified (F.toSheafifiedSections e) t = t := by
  have h' : b.left e = 𝟙 G := by
    ext U t
    exact h U.unop t
  rw [← b.sheafifiedMap_left, h', sheafifiedMap_id, LinearMap.id_apply]

/-- If `b(s, e) = s` holds for the restrictions of a section `e` over `X` and for the sections `s`
over all open subsets, then it holds for the induced map. -/
theorem Bilinear.sheafified_right_unit {b : Bilinear F G F} {e : G.obj (op ⊤)}
    (h : ∀ (U : Opens X) (s : F.obj (op U)), b.app U s (G.res le_top e) = s)
    (s : F.sheafifiedSections) : b.sheafified s (G.toSheafifiedSections e) = s := by
  have h' : b.right e = 𝟙 F := by
    ext U s
    exact h U.unop s
  rw [← b.sheafifiedMap_right, h', sheafifiedMap_id, LinearMap.id_apply]

/-- If the Leibniz rule `d(b(s, t)) = b₁(d₁ s, t) + c b₂(s, d₂ t)` holds for the sections over all
open subsets, then it holds for the induced maps. -/
theorem Bilinear.sheafified_leibniz {b : Bilinear F G H} {b₁ : Bilinear F' G H'}
    {b₂ : Bilinear F G' H'} {d : H ⟶ H'} {d₁ : F ⟶ F'} {d₂ : G ⟶ G'} {c : ℤ}
    (h : ∀ (U : Opens X) (s : F.obj (op U)) (t : G.obj (op U)),
      (d.app (op U)).hom (b.app U s t) = b₁.app U ((d₁.app (op U)).hom s) t +
        c • b₂.app U s ((d₂.app (op U)).hom t))
    (s : F.sheafifiedSections) (t : G.sheafifiedSections) :
    sheafifiedMap d (b.sheafified s t) = b₁.sheafified (sheafifiedMap d₁ s) t +
      c • b₂.sheafified s (sheafifiedMap d₂ t) := by
  ext x
  obtain ⟨U, hx, s', t', hs, ht⟩ := F.exists_germ₂ G (s.1 x) (t.1 x)
  change stalkMap d x (b.stalk x (s.1 x) (t.1 x)) = b₁.stalk x (stalkMap d₁ x (s.1 x)) (t.1 x) +
    c • b₂.stalk x (s.1 x) (stalkMap d₂ x (t.1 x))
  simp only [← hs, ← ht, Bilinear.stalk_germ, stalkMap_germ, h, map_add, map_zsmul]

/-- If morphisms of presheaves are compatible with bilinear maps, then so are the induced maps. -/
theorem Bilinear.sheafifiedMap_sheafified {b : Bilinear F G H} {b' : Bilinear F' G' H'}
    {f : F ⟶ F'} {g : G ⟶ G'} {e : H ⟶ H'}
    (h : ∀ (U : Opens X) (s : F.obj (op U)) (t : G.obj (op U)),
      (e.app (op U)).hom (b.app U s t) =
        b'.app U ((f.app (op U)).hom s) ((g.app (op U)).hom t))
    (s : F.sheafifiedSections) (t : G.sheafifiedSections) :
    sheafifiedMap e (b.sheafified s t) =
      b'.sheafified (sheafifiedMap f s) (sheafifiedMap g t) := by
  ext x
  obtain ⟨U, hx, s', t', hs, ht⟩ := F.exists_germ₂ G (s.1 x) (t.1 x)
  simp only [Bilinear.sheafified_apply, sheafifiedMap_apply, ← hs, ← ht, Bilinear.stalk_germ,
    stalkMap_germ, h]

end Identities

/-! ### Gluing -/

section Glue

variable (F : ModulePresheaf.{w, u, v} X k)

/-- Two sections `a ∈ F(U)` and `b ∈ F(V)` agree locally if every point of `U ∩ V` has an open
neighbourhood `W ⊆ U ∩ V` such that the restrictions of `a` and `b` to `W` are equal. -/
def AgreeLocally {U V : Opens X} (a : F.obj (op U)) (b : F.obj (op V)) : Prop :=
  ∀ x ∈ U ⊓ V, ∃ (W : Opens X) (_ : x ∈ W) (h : W ≤ U) (h' : W ≤ V), F.res h a = F.res h' b

variable {F}

/-- Two sections agree locally iff they have the same germs at all points of the intersection. -/
theorem agreeLocally_iff {U V : Opens X} {a : F.obj (op U)} {b : F.obj (op V)} :
    F.AgreeLocally a b ↔ ∀ (x : X) (hU : x ∈ U) (hV : x ∈ V), F.germ hU a = F.germ hV b :=
  ⟨fun h x hU hV => (F.germ_eq_germ_iff hU hV a b).mpr (h x ⟨hU, hV⟩),
    fun h x hx => (F.germ_eq_germ_iff hx.1 hx.2 a b).mp (h x hx.1 hx.2)⟩

variable (F) in
/-- Let `(O_i)` be an open cover of `X`. Sections `a_i ∈ F(O_i)` which agree locally on the
intersections `O_i ∩ O_j` define an element of `Γ(F)`. -/
def glue {ι : Type*} (O : ι → Opens X) (hO : IsOpenCover O) (a : ∀ i, F.obj (op (O i)))
    (ha : ∀ i j, F.AgreeLocally (a i) (a j)) : F.sheafifiedSections :=
  ⟨fun x => F.germ (hO.exists_mem x).choose_spec (a (hO.exists_mem x).choose), fun x =>
    ⟨O (hO.exists_mem x).choose, (hO.exists_mem x).choose_spec, a _, fun y hy =>
      agreeLocally_iff.mp (ha _ _) y (hO.exists_mem y).choose_spec hy⟩⟩

/-- The value of a glued element at a point of `O_i` is the germ of `a_i`. -/
theorem glue_apply {ι : Type*} {O : ι → Opens X} (hO : IsOpenCover O)
    {a : ∀ i, F.obj (op (O i))} (ha : ∀ i j, F.AgreeLocally (a i) (a j)) {x : X} {i : ι}
    (hx : x ∈ O i) : (F.glue O hO a ha).1 x = F.germ hx (a i) :=
  agreeLocally_iff.mp (ha _ _) x (hO.exists_mem x).choose_spec hx

/-- Every element of `Γ(F)` is given by an open cover `(O_i)` and by sections `a_i ∈ F(O_i)` which
agree locally on the intersections. The points of `X` suffice as the indices of the cover. -/
theorem exists_glue (s : F.sheafifiedSections) :
    ∃ (O : X → Opens X) (hO : IsOpenCover O) (a : ∀ i, F.obj (op (O i)))
      (ha : ∀ i j, F.AgreeLocally (a i) (a j)), F.glue O hO a ha = s := by
  choose O hx a ha using s.2
  have hO : IsOpenCover O := eq_top_iff.mpr fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩
  have hc (i j : X) : F.AgreeLocally (a i) (a j) :=
    agreeLocally_iff.mpr fun x hi hj => (ha i x hi).symm.trans (ha j x hj)
  exact ⟨O, hO, a, hc, sheafifiedSections_ext fun x =>
    (glue_apply hO hc (hx x)).trans (ha x x (hx x)).symm⟩

/-- Two families of local sections define the same element of `Γ(F)` iff they agree locally. -/
theorem glue_eq_glue_iff {ι ι' : Type*} {O : ι → Opens X} {O' : ι' → Opens X}
    (hO : IsOpenCover O) (hO' : IsOpenCover O') {a : ∀ i, F.obj (op (O i))}
    {a' : ∀ i, F.obj (op (O' i))} (ha : ∀ i j, F.AgreeLocally (a i) (a j))
    (ha' : ∀ i j, F.AgreeLocally (a' i) (a' j)) :
    F.glue O hO a ha = F.glue O' hO' a' ha' ↔ ∀ i j, F.AgreeLocally (a i) (a' j) := by
  refine ⟨fun h i j => agreeLocally_iff.mpr fun x hi hj => ?_, fun h =>
    sheafifiedSections_ext fun x => ?_⟩
  · rw [← glue_apply hO ha hi, ← glue_apply hO' ha' hj, h]
  · obtain ⟨i, hi⟩ := hO.exists_mem x
    obtain ⟨j, hj⟩ := hO'.exists_mem x
    rw [glue_apply hO ha hi, glue_apply hO' ha' hj]
    exact agreeLocally_iff.mp (h i j) x hi hj

/-- Two sections of `F` over `X` have the same image in `Γ(F)` iff they agree locally. -/
theorem toSheafifiedSections_eq_iff {a b : F.obj (op ⊤)} :
    F.toSheafifiedSections a = F.toSheafifiedSections b ↔ F.AgreeLocally a b := by
  refine ⟨fun h => agreeLocally_iff.mpr fun x _ _ => congrArg (fun s => s.1 x) h, fun h =>
    sheafifiedSections_ext fun x => agreeLocally_iff.mp h x _ _⟩

variable {G H : ModulePresheaf.{w, u, v} X k}

/-- A morphism of presheaves preserves the local agreement of sections. -/
theorem AgreeLocally.map {U V : Opens X} {a : F.obj (op U)} {b : F.obj (op V)}
    (h : F.AgreeLocally a b) (f : F ⟶ G) :
    G.AgreeLocally ((f.app (op U)).hom a) ((f.app (op V)).hom b) :=
  agreeLocally_iff.mpr fun x hU hV =>
    (congrArg (stalkMap f x) (agreeLocally_iff.mp h x hU hV) :
      stalkMap f x (F.germ hU a) = stalkMap f x (F.germ hV b))

/-- A bilinear map of presheaves preserves the local agreement of sections. -/
theorem AgreeLocally.bilinear {U V : Opens X} {a : F.obj (op U)} {a' : F.obj (op V)}
    {c : G.obj (op U)} {c' : G.obj (op V)} (h : F.AgreeLocally a a') (h' : G.AgreeLocally c c')
    (b : Bilinear F G H) : H.AgreeLocally (b.app U a c) (b.app V a' c') :=
  agreeLocally_iff.mpr fun x hU hV => by
    rw [← b.stalk_germ, ← b.stalk_germ, agreeLocally_iff.mp h x hU hV,
      agreeLocally_iff.mp h' x hU hV]

section Operations

variable {ι : Type*} {O : ι → Opens X} (hO : IsOpenCover O) {a : ∀ i, F.obj (op (O i))}
  (ha : ∀ i j, F.AgreeLocally (a i) (a j))

/-- The map `Γ(F) → Γ(G)` which is given by a morphism of presheaves, in terms of local data. -/
theorem sheafifiedMap_glue (f : F ⟶ G) : sheafifiedMap f (F.glue O hO a ha) =
    G.glue O hO (fun i => (f.app (op (O i))).hom (a i)) fun i j => (ha i j).map f := by
  ext x
  obtain ⟨i, hi⟩ := hO.exists_mem x
  rw [sheafifiedMap_apply, glue_apply hO _ hi, glue_apply hO _ hi, stalkMap_germ]

/-- The bilinear map `Γ(F) × Γ(G) → Γ(H)` which is given by a bilinear map of presheaves, in terms
of local data for the same open cover. -/
theorem Bilinear.sheafified_glue (b : Bilinear F G H) {c : ∀ i, G.obj (op (O i))}
    (hc : ∀ i j, G.AgreeLocally (c i) (c j)) :
    b.sheafified (F.glue O hO a ha) (G.glue O hO c hc) =
      H.glue O hO (fun i => b.app (O i) (a i) (c i)) fun i j => (ha i j).bilinear (hc i j) b := by
  ext x
  obtain ⟨i, hi⟩ := hO.exists_mem x
  rw [Bilinear.sheafified_apply, glue_apply hO _ hi, glue_apply hO _ hi, glue_apply hO _ hi,
    Bilinear.stalk_germ]

/-- The element of `Γ(F)` which belongs to a section `s` of `F` over `X` is given by the
restrictions of `s` to the open subsets of a cover. -/
theorem toSheafifiedSections_eq_glue (s : F.obj (op ⊤)) : F.toSheafifiedSections s =
    F.glue O hO (fun _ => F.res le_top s) fun _ _ => agreeLocally_iff.mpr fun _ hi hj =>
      (F.germ_res le_top hi s).trans (F.germ_res le_top hj s).symm := by
  ext x
  obtain ⟨i, hi⟩ := hO.exists_mem x
  rw [glue_apply hO _ hi, germ_res, toSheafifiedSections_apply]

end Operations

end Glue

end ModulePresheaf

end GlobalResolutions
