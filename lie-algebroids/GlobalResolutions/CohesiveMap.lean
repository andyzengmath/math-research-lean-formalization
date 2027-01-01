module

public import GlobalResolutions.BalancedPush
public import GlobalResolutions.CohesiveModule
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Extension of scalars for cohesive modules

Let `φ : 𝓑 → 𝓑'` be a homomorphism of commutative dg algebras with homomorphisms `f` and `f'` from
`A` to their parts of degree zero, and suppose that `φ` is the identity on functions, that is,
`φ ∘ f = f'`. For example, a morphism between two `L∞`-algebroids over the same manifold induces
such a homomorphism between their Chevalley–Eilenberg algebras.

For a graded module `V` over `A` the map `GradedProjective.push V φ hφ : V ⊗_A B → V ⊗_A B'` sends
`x ⊗ b` to `x ⊗ φ b`. The extension of scalars along `φ` consists of

* the cohesive module `φ_* E` for a cohesive module `E = (V, D)` (`CohesiveModule.map`). It has the
  same graded module `V`, and its superconnection `D'` is determined by `D' (push z) = push (D z)`
  (`CohesiveModule.map_D_push`, `CohesiveModule.eq_map_connection`);
* the right linear map `φ_* F` for a right linear map `F` (`GradedProjective.Hom.map`), which is
  determined by `(φ_* F) (push z) = push (F z)` (`GradedProjective.Hom.map_push`,
  `GradedProjective.Hom.eq_map`).

It is compatible with the differentials of the Hom complexes (`CohesiveModule.map_dHom`), with the
composition (`GradedProjective.Hom.map_comp`) and with the identities. So `φ_*` is a dg functor from
the cohesive modules over `𝓑` to the cohesive modules over `𝓑'`. The chain map on Hom complexes is
`CohesiveModule.mapHom`.

The extension of scalars is functorial in `φ`. The cohesive modules `ψ_* φ_* E` and `(ψ ∘ φ)_* E`
have the same graded module by definition, and their superconnections agree by
`CohesiveModule.map_map_connection`. Hence the complexes of the morphisms between modules of this
kind have the same elements, and `CohesiveModule.homComplexCongr` is the isomorphism of complexes
which is the identity on elements. Up to this isomorphism `(ψ ∘ φ)_*` is the composition of `φ_*`
and `ψ_*` (`CohesiveModule.mapHom_comp`). In particular `(ψ ∘ φ)_*` is a quasi-isomorphism on a Hom
complex if and only if this composition is one (`CohesiveModule.quasiIso_mapHom_comp_iff`).
-/

@[expose] public section

noncomputable section

open CategoryTheory HolFol GlobalResolutions.Kernel.Balanced

namespace GlobalResolutions

universe u v v₁ v₂ v₃ w

variable {A : Type u} [CommRing A] [Algebra ℝ A] {B : Type v₁} [Ring B] [Algebra ℝ B]
  {B' : Type v₂} [Ring B'] [Algebra ℝ B'] {B'' : Type v₃} [Ring B''] [Algebra ℝ B'']
  {𝓑 : Cdga ℝ B} {𝓑' : Cdga ℝ B'} {𝓑'' : Cdga ℝ B''} {f : 𝓑.Functions A} {f' : 𝓑'.Functions A}
  {f'' : 𝓑''.Functions A}

/-! ### The map on elements -/

namespace GradedProjective

section Push

variable (V : GradedProjective.{u, w} A) (φ : CdgaHom 𝓑 𝓑') (hφ : φ.IsOver f f')
  (ψ : CdgaHom 𝓑' 𝓑'') (hψ : ψ.IsOver f' f'')

/-- The map `V ⊗_A B → V ⊗_A B'` with `x ⊗ b ↦ x ⊗ φ b`. -/
abbrev push : V.Tensor f →ₗ[ℝ] V.Tensor f' :=
  Kernel.Balanced.push φ.scalarMap hφ.scalarMap V.right

theorem push_tmul (x : V) (b : B) :
    V.push φ hφ (V.tmul f x b) = V.tmul f' x (φ.toAlgHom b) := rfl

theorem push_tmul_one (x : V) : V.push φ hφ (V.tmul f x 1) = V.tmul f' x 1 :=
  push_gen_one φ.scalarMap hφ.scalarMap V.right x

/-- The map `push` is linear along `φ`. -/
theorem push_act (z : V.Tensor f) (b : B) :
    V.push φ hφ ((V.tensor f).act z b) =
      (V.tensor f').act (V.push φ hφ z) (φ.toAlgHom b) :=
  Kernel.Balanced.push_act φ.scalarMap hφ.scalarMap V.right z b

theorem push_mem {i : ℤ} {z : V.Tensor f} (hz : z ∈ (V.tensor f).grade.part i) :
    V.push φ hφ z ∈ (V.tensor f').grade.part i :=
  Kernel.Balanced.push_mem φ.scalarMap hφ.scalarMap V.right hz

theorem push_id (h : (CdgaHom.id 𝓑).IsOver f f) (z : V.Tensor f) :
    V.push (CdgaHom.id 𝓑) h z = z :=
  push_eq_self V.right h.scalarMap (fun _ => rfl) z

theorem push_push (h : (ψ.comp φ).IsOver f f'') (z : V.Tensor f) :
    V.push ψ hψ (V.push φ hφ z) = V.push (ψ.comp φ) h z :=
  Kernel.Balanced.push_push φ.scalarMap hφ.scalarMap V.right ψ.scalarMap hψ.scalarMap h.scalarMap z

variable {V φ} in
/-- If `φ` maps the subspace `S` of `B` to `S'`, then `push` maps `V ⊗ S` to `V ⊗ S'`. -/
theorem push_mem_tensorSpan {S : Submodule ℝ B} {S' : Submodule ℝ B'}
    (h : ∀ b ∈ S, φ.toAlgHom b ∈ S') {z : V.Tensor f} (hz : z ∈ V.tensorSpan f S) :
    V.push φ hφ z ∈ V.tensorSpan f' S' := by
  have h' : V.tensorSpan f S ≤ (V.tensorSpan f' S').comap (V.push φ hφ) :=
    tensorSpan_le.2 fun x b hb => tmul_mem_tensorSpan x (h b hb)
  exact h' hz

end Push

/-! ### Right linear maps -/

namespace Hom

variable {V W X : GradedProjective.{u, w} A} (φ : CdgaHom 𝓑 𝓑') (hφ : φ.IsOver f f')
  (ψ : CdgaHom 𝓑' 𝓑'') (hψ : ψ.IsOver f' f'') {m n p : ℤ}

/-- The extension of scalars of right linear maps. The image `F'` of `F` is determined by
`F' (push z) = push (F z)`. -/
def map : Hom V W f m →ₗ[ℝ] Hom V W f' m where
  toFun F := ⟨pushMap φ.scalarMap hφ.scalarMap F.2, pushMap_morphism _ _ _⟩
  map_add' F G := Subtype.ext (pushMap_add _ _ F.2 G.2)
  map_smul' c F := Subtype.ext (pushMap_smul _ _ F.2 c)

theorem map_push (F : Hom V W f m) (z : V.Tensor f) :
    (map φ hφ F).1 (V.push φ hφ z) = W.push φ hφ (F.1 z) :=
  pushMap_push φ.scalarMap hφ.scalarMap F.2 z

theorem map_tmul_one (F : Hom V W f m) (x : V) :
    (map φ hφ F).1 (V.tmul f' x 1) = W.push φ hφ (F.1 (V.tmul f x 1)) :=
  pushMap_gen_one φ.scalarMap hφ.scalarMap F.2 x

theorem map_tmul (F : Hom V W f m) (x : V) (b : B') :
    (map φ hφ F).1 (V.tmul f' x b) =
      (W.tensor f').act (W.push φ hφ (F.1 (V.tmul f x 1))) b := rfl

/-- The map `map φ hφ F` is the only right linear map `F'` with `F' (push z) = push (F z)`. -/
theorem eq_map (F : Hom V W f m) (F' : Hom V W f' m)
    (h : ∀ x, F'.1 (V.tmul f' x 1) = W.push φ hφ (F.1 (V.tmul f x 1))) : F' = map φ hφ F :=
  ext_tmul_one fun x => by rw [h, map_tmul_one]

/-- The extension of scalars sends the identity to the identity. -/
theorem map_id : map φ hφ (Hom.id V f) = Hom.id V f' :=
  Subtype.ext (pushMap_id φ.scalarMap hφ.scalarMap)

/-- The extension of scalars is compatible with the composition of right linear maps. -/
theorem map_comp (G : Hom W X f n) (F : Hom V W f m) (h : n + m = p) :
    map φ hφ (comp G F h) = comp (map φ hφ G) (map φ hφ F) h :=
  Subtype.ext (pushMap_comp φ.scalarMap hφ.scalarMap F.2 G.2)

theorem map_sub (F G : Hom V W f m) : map φ hφ (F - G) = map φ hφ F - map φ hφ G :=
  _root_.map_sub (map φ hφ) F G

/-- The extension of scalars along the identity is the identity. -/
theorem map_along_id (h : (CdgaHom.id 𝓑).IsOver f f) (F : Hom V W f m) :
    map (CdgaHom.id 𝓑) h F = F :=
  Subtype.ext (pushMap_eq_self F.2 h.scalarMap fun _ => rfl)

/-- The extension of scalars along a composition. -/
theorem map_map (h : (ψ.comp φ).IsOver f f'') (F : Hom V W f m) :
    map ψ hψ (map φ hφ F) = map (ψ.comp φ) h F :=
  Subtype.ext (pushMap_pushMap φ.scalarMap hφ.scalarMap F.2 ψ.scalarMap hψ.scalarMap h.scalarMap)

end Hom

end GradedProjective

/-! ### Cohesive modules -/

namespace CohesiveModule

open GradedProjective

section Object

variable (E : CohesiveModule.{u, v₁, w} f) (φ : CdgaHom 𝓑 𝓑') (hφ : φ.IsOver f f')
  (ψ : CdgaHom 𝓑' 𝓑'') (hψ : ψ.IsOver f' f'')

/-- The extension of scalars `φ_* E` of a cohesive module `E = (V, D)` along a homomorphism
`φ : 𝓑 → 𝓑'` which is the identity on functions. The graded module is `V`, and the superconnection
`D'` on `V ⊗_A B'` is determined by `D' (push z) = push (D z)`. -/
@[reducible]
def map : CohesiveModule.{u, v₂, w} f' where
  toGradedProjective := E.toGradedProjective
  connection := pushConnection E.connection φ.scalarMap_commutes hφ.scalarMap

theorem map_toGradedProjective : (E.map φ hφ).toGradedProjective = E.toGradedProjective := rfl

theorem map_D_push (z : E.Tensor f) :
    (E.map φ hφ).D (E.push φ hφ z) = E.push φ hφ (E.D z) :=
  pushConnection_push E.connection φ.scalarMap_commutes hφ.scalarMap z

theorem map_D_tmul_one (x : E.carrier) :
    (E.map φ hφ).D (E.tmul f' x 1) = E.push φ hφ (E.D (E.tmul f x 1)) :=
  pushConnection_gen_one E.connection φ.scalarMap_commutes hφ.scalarMap x

theorem map_D_tmul {i : ℤ} {x : E.carrier} (hx : x ∈ E.grade.part i) (b : B') :
    (E.map φ hφ).D (E.tmul f' x b) =
      (E.tensor f').act (E.push φ hφ (E.D (E.tmul f x 1))) b + koszul i • E.tmul f' x (𝓑'.d b) := by
  rw [← map_D_tmul_one]
  exact (E.map φ hφ).D_tmul hx b

variable {E φ hφ} in
/-- The superconnection of `φ_* E` is the only superconnection `D'` with
`D' (x ⊗ 1) = push (D (x ⊗ 1))`. -/
theorem eq_map_connection {D' : Connection (E.tensor f') 𝓑'.differential}
    (h : ∀ x : E.carrier, D'.toLinearMap (E.tmul f' x 1) = E.push φ hφ (E.D (E.tmul f x 1))) :
    D' = (E.map φ hφ).connection :=
  eq_pushConnection E.connection φ.scalarMap_commutes hφ.scalarMap h

theorem map_id_connection (h : (CdgaHom.id 𝓑).IsOver f f) :
    (E.map (CdgaHom.id 𝓑) h).connection = E.connection :=
  pushConnection_eq_self E.connection (CdgaHom.id 𝓑).scalarMap_commutes h.scalarMap fun _ => rfl

/-- The extension of scalars along the identity. -/
theorem map_id (h : (CdgaHom.id 𝓑).IsOver f f) : E.map (CdgaHom.id 𝓑) h = E :=
  congrArg (CohesiveModule.mk E.toGradedProjective) (E.map_id_connection h)

theorem map_map_connection (h : (ψ.comp φ).IsOver f f'') :
    ((E.map φ hφ).map ψ hψ).connection = (E.map (ψ.comp φ) h).connection :=
  pushConnection_pushConnection E.connection φ.scalarMap_commutes hφ.scalarMap
    ψ.scalarMap_commutes hψ.scalarMap (ψ.comp φ).scalarMap_commutes h.scalarMap

/-- The extension of scalars along a composition. -/
theorem map_map (h : (ψ.comp φ).IsOver f f'') : (E.map φ hφ).map ψ hψ = E.map (ψ.comp φ) h :=
  congrArg (CohesiveModule.mk E.toGradedProjective) (E.map_map_connection φ hφ ψ hψ h)

end Object

/-- The extension of scalars of morphisms commutes with the differentials. -/
theorem map_dHom (φ : CdgaHom 𝓑 𝓑') (hφ : φ.IsOver f f') {E E' : CohesiveModule.{u, v₁, w} f}
    {m n : ℤ} (h : m + 1 = n) (F : E.Hom E' m) :
    Hom.map φ hφ (E.dHom E' h F) = (E.map φ hφ).dHom (E'.map φ hφ) h (Hom.map φ hφ F) := by
  subst h
  exact Subtype.ext (pushMap_homD hφ.scalarMap F.2 φ.scalarMap_commutes E.connection
    E'.connection)

/-! ### Hom complexes -/

/-- Two chain maps on a Hom complex agree if they agree on all morphisms. -/
theorem homComplex_hom_ext {E E' : CohesiveModule.{u, v₁, w} f}
    {K : CochainComplex (ModuleCat.{max w v₁} ℝ) ℤ} {α β : E.homComplex E' ⟶ K}
    (h : ∀ (m : ℤ) (F : E.Hom E' m), α.f m F = β.f m F) : α = β :=
  HomologicalComplex.hom_ext _ _ fun m => ModuleCat.hom_ext (LinearMap.ext (h m))

section Congr

variable {V W : GradedProjective.{u, w} A} {D₁ D₂ : Connection (V.tensor f) 𝓑.differential}
  {D₁' D₂' : Connection (W.tensor f) 𝓑.differential}

/-- If `D₁ = D₂` and `D₁' = D₂'`, then the identity maps are an isomorphism from the complex of the
morphisms from `(V, D₁)` to `(W, D₁')` to the complex of the morphisms from `(V, D₂)` to
`(W, D₂')`. -/
def homComplexCongr (h : D₁ = D₂) (h' : D₁' = D₂') :
    (CohesiveModule.mk V D₁).homComplex (CohesiveModule.mk W D₁') ≅
      (CohesiveModule.mk V D₂).homComplex (CohesiveModule.mk W D₂') :=
  HomologicalComplex.Hom.isoOfComponents (fun m => Iso.refl (ModuleCat.of ℝ (V.Hom W f m)))
    fun m n _ => by
      cases h
      cases h'
      exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem homComplexCongr_apply (h : D₁ = D₂) (h' : D₁' = D₂') {m : ℤ} (F : V.Hom W f m) :
    (homComplexCongr h h').hom.f m F = F := rfl

end Congr

section Functoriality

variable {C C' C'' : Type v} [Ring C] [Algebra ℝ C] [Ring C'] [Algebra ℝ C'] [Ring C'']
  [Algebra ℝ C''] {𝓒 : Cdga ℝ C} {𝓒' : Cdga ℝ C'} {𝓒'' : Cdga ℝ C''} {g : 𝓒.Functions A}
  {g' : 𝓒'.Functions A} {g'' : 𝓒''.Functions A} (φ : CdgaHom 𝓒 𝓒') (hφ : φ.IsOver g g')
  (ψ : CdgaHom 𝓒' 𝓒'') (hψ : ψ.IsOver g' g'') (E E' : CohesiveModule.{u, v, w} g)

/-- The extension of scalars `φ_*` from the complex of the morphisms from `E` to `E'` to the complex
of the morphisms from `φ_* E` to `φ_* E'`. The two dg algebras are in the same universe, so that
both complexes consist of real vector spaces in one universe. -/
def mapHom : E.homComplex E' ⟶ (E.map φ hφ).homComplex (E'.map φ hφ) where
  f m := ModuleCat.ofHom (Hom.map φ hφ)
  comm' m n h := by
    change m + 1 = n at h
    rw [homComplex_d h, homComplex_d h]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro F
    exact (map_dHom φ hφ h F).symm

theorem mapHom_apply {m : ℤ} (F : E.Hom E' m) :
    (mapHom φ hφ E E').f m F = Hom.map φ hφ F := rfl

/-- The extension of scalars along the identity is the identity on Hom complexes, up to the
identification of `id_* E` with `E`. -/
theorem mapHom_id (h : (CdgaHom.id 𝓒).IsOver g g) :
    mapHom (CdgaHom.id 𝓒) h E E' ≫
        (homComplexCongr (E.map_id_connection h) (E'.map_id_connection h)).hom =
      𝟙 (E.homComplex E') :=
  homComplex_hom_ext fun _ F => Hom.map_along_id h F

/-- The map `(ψ ∘ φ)_*` on Hom complexes is the composition of `φ_*` and `ψ_*`, up to the
identification of `ψ_* φ_* E` with `(ψ ∘ φ)_* E`. -/
theorem mapHom_comp (h : (ψ.comp φ).IsOver g g'') :
    mapHom φ hφ E E' ≫ mapHom ψ hψ (E.map φ hφ) (E'.map φ hφ) ≫
        (homComplexCongr (E.map_map_connection φ hφ ψ hψ h)
          (E'.map_map_connection φ hφ ψ hψ h)).hom =
      mapHom (ψ.comp φ) h E E' :=
  homComplex_hom_ext fun _ F => Hom.map_map φ hφ ψ hψ h F

/-- The extension of scalars along the identity is a quasi-isomorphism on Hom complexes. -/
theorem quasiIso_mapHom_id (h : (CdgaHom.id 𝓒).IsOver g g) :
    QuasiIso (mapHom (CdgaHom.id 𝓒) h E E') := by
  rw [← quasiIso_iff_comp_right _
    (homComplexCongr (E.map_id_connection h) (E'.map_id_connection h)).hom, mapHom_id]
  infer_instance

/-- The map `(ψ ∘ φ)_*` is a quasi-isomorphism on the morphisms from `E` to `E'` if and only if the
composition of `φ_*` and `ψ_*` is a quasi-isomorphism. -/
theorem quasiIso_mapHom_comp_iff (h : (ψ.comp φ).IsOver g g'') :
    QuasiIso (mapHom (ψ.comp φ) h E E') ↔
      QuasiIso (mapHom φ hφ E E' ≫ mapHom ψ hψ (E.map φ hφ) (E'.map φ hφ)) := by
  rw [← mapHom_comp φ hφ ψ hψ E E' h, ← Category.assoc, quasiIso_iff_comp_right]

/-- Suppose that `ψ_*` is a quasi-isomorphism on the morphisms from `φ_* E` to `φ_* E'`. Then
`(ψ ∘ φ)_*` is a quasi-isomorphism on the morphisms from `E` to `E'` if and only if `φ_*` is one. -/
theorem quasiIso_mapHom_comp_iff_left (h : (ψ.comp φ).IsOver g g'')
    (hq : QuasiIso (mapHom ψ hψ (E.map φ hφ) (E'.map φ hφ))) :
    QuasiIso (mapHom (ψ.comp φ) h E E') ↔ QuasiIso (mapHom φ hφ E E') := by
  rw [quasiIso_mapHom_comp_iff φ hφ ψ hψ, quasiIso_iff_comp_right]

end Functoriality

end CohesiveModule

end GlobalResolutions
