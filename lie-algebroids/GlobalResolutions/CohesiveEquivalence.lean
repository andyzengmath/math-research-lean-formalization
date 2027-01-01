module

public import GlobalResolutions.CohesiveHomotopy
import GlobalResolutions.QuasiIsoCriteria

/-!
# Homotopy equivalences of dg algebras and cohesive modules

Let `𝓑` be a commutative dg algebra with functions `f : A → B`. The cohesive modules over `𝓑` are
the objects of a dg category (`GlobalResolutions.CohesiveModule`), and a homomorphism `φ : 𝓑 → 𝓑'`
which is the identity on functions induces a dg functor, the extension of scalars `φ_*`. The functor
`φ_*` is a quasi-equivalence if

* it is a quasi-isomorphism on the complex of the morphisms between any two objects, and
* each cohesive module over `𝓑'` is isomorphic to `φ_* E` for a cohesive module `E` over `𝓑`, by a
  closed isomorphism of degree zero.

By the second condition the functor is essentially surjective on the categories of the closed
morphisms of degree zero, and therefore also on the homotopy categories. The usual definition of a
quasi-equivalence requires only that the functor is essentially surjective on the homotopy
categories. So the notion here is stronger, and it implies the usual one. We define it
(`CohesiveModule.IsQuasiEquivalence`) for the full dg subcategories of the objects in a class `S` of
cohesive modules over `𝓑` and a class `S'` of cohesive modules over `𝓑'` with `φ_* S ⊆ S'`.

Let `𝓑` and `𝓑'` be connected, and let `α : 𝓑 → 𝓑'` and `β : 𝓑' → 𝓑` be homomorphisms which are the
identity on functions. Suppose that `β` is a homotopy inverse of `α`: `β ∘ α` and the identity of
`𝓑` are related by a chain of pointed homotopies, and `α ∘ β` and the identity of `𝓑'` are related
by a chain of pointed homotopies. Then `α_*` is a quasi-equivalence
(`CohesiveModule.isQuasiEquivalence_of_homotopyInverse`,
`CohesiveModule.isQuasiEquivalence_univ_of_homotopyInverse`). The proof has two parts.

* On the Hom complexes we consider the extensions of scalars along `α`, `β` and again `α`. By
  homotopy invariance the compositions of the first two and of the last two of these maps are
  quasi-isomorphisms. Hence all three maps are quasi-isomorphisms, by the two-out-of-six property
  (`CohesiveModule.quasiIso_mapHom_of_homotopyInverse`).
* For each cohesive module `E'` over `𝓑'` there is a closed isomorphism of degree zero from
  `α_* β_* E'` to `E'` which is the identity modulo elements of positive degree
  (`CohesiveModule.exists_closedIso_map_map`).

The extension of scalars preserves the graded module (`CohesiveModule.map_toGradedProjective`) and
the internal differential (`CohesiveModule.map_internal`). Therefore the theorem holds for the full
dg subcategories of the objects whose graded module with the internal differential satisfies a given
condition `R`. For example, let `A` be the algebra of the smooth functions on a manifold. An object
is regular if the cohomology of its internal differential on the fibres of the graded vector bundle
has locally constant rank. This is a condition on the graded module and the internal differential,
so `α_*` is a quasi-equivalence from the regular objects over `𝓑` to the regular objects over `𝓑'`.

We consider only pointed homotopies (`HolFol.CdgaHom.PointedHomotopic`). The last paragraph of
`GlobalResolutions.CohesiveHomotopy` describes the difference to the jointly smooth homotopies of
the paper.
-/

@[expose] public section

noncomputable section

open CategoryTheory HolFol GlobalResolutions.Kernel.Balanced

namespace GlobalResolutions.CohesiveModule

open GradedProjective

universe u v w

variable {A : Type u} [CommRing A] [Algebra ℝ A] {B B' : Type v} [Ring B] [Algebra ℝ B] [Ring B']
  [Algebra ℝ B'] {𝓑 : Cdga ℝ B} {𝓑' : Cdga ℝ B'} {f : 𝓑.Functions A} {f' : 𝓑'.Functions A}

/-- Let `φ : 𝓑 → 𝓑'` be a homomorphism which is the identity on functions, and let `S` and `S'` be
classes of cohesive modules over `𝓑` and `𝓑'`. The extension of scalars `φ_*` is a quasi-equivalence
from the full dg subcategory of the objects in `S` to the full dg subcategory of the objects in `S'`
if it sends the objects in `S` to objects in `S'`, if it is a quasi-isomorphism on the complex of
the morphisms between any two objects in `S`, and if each object in `S'` is isomorphic to the image
of an object in `S` by a closed isomorphism of degree zero. The usual definition requires only that
each object in `S'` is isomorphic to the image of an object in `S` in the homotopy category. So the
notion here is stronger, and it implies the usual one. -/
structure IsQuasiEquivalence (φ : CdgaHom 𝓑 𝓑') (hφ : φ.IsOver f f')
    (S : CohesiveModule.{u, v, w} f → Prop) (S' : CohesiveModule.{u, v, w} f' → Prop) : Prop where
  /-- The functor `φ_*` sends the objects in `S` to objects in `S'`. -/
  map_mem : ∀ E, S E → S' (E.map φ hφ)
  /-- The functor `φ_*` is a quasi-isomorphism on the Hom complexes. -/
  quasiIso_mapHom : ∀ E₁ E₂, S E₁ → S E₂ → QuasiIso (mapHom φ hφ E₁ E₂)
  /-- Each object in `S'` is isomorphic to the image of an object in `S`. -/
  exists_closedIso : ∀ E', S' E' → ∃ E, S E ∧ Nonempty (ClosedIso (E.map φ hφ) E')

section HomotopyInverse

variable {α : CdgaHom 𝓑 𝓑'} {β : CdgaHom 𝓑' 𝓑}

/-- Let `𝓑` and `𝓑'` be connected. Suppose that `β ∘ α` and the identity of `𝓑` are related by a
chain of pointed homotopies, and that `α ∘ β` and the identity of `𝓑'` are related by a chain of
pointed homotopies. Then the extension of scalars `α_*` is a quasi-isomorphism on the complex of the
morphisms from `E₁` to `E₂` for all cohesive modules `E₁` and `E₂` over `𝓑`. -/
theorem quasiIso_mapHom_of_homotopyInverse (hf : f.IsConnected) (hf' : f'.IsConnected)
    (hα : α.IsOver f f') (hβ : β.IsOver f' f)
    (h : Relation.EqvGen (CdgaHom.PointedHomotopic.{v} f f) (β.comp α) (CdgaHom.id 𝓑))
    (h' : Relation.EqvGen (CdgaHom.PointedHomotopic.{v} f' f') (α.comp β) (CdgaHom.id 𝓑'))
    (E₁ E₂ : CohesiveModule.{u, v, w} f) : QuasiIso (mapHom α hα E₁ E₂) := by
  have h1 : QuasiIso (mapHom (β.comp α) (hβ.comp hα) E₁ E₂) :=
    (quasiIso_mapHom_iff_of_eqvGen hf h _ (CdgaHom.isOver_id f) E₁ E₂).2
      (quasiIso_mapHom_id E₁ E₂ _)
  have h2 : QuasiIso (mapHom (α.comp β) (hα.comp hβ) (E₁.map α hα) (E₂.map α hα)) :=
    (quasiIso_mapHom_iff_of_eqvGen hf' h' _ (CdgaHom.isOver_id f') _ _).2
      (quasiIso_mapHom_id (E₁.map α hα) (E₂.map α hα) _)
  rw [quasiIso_mapHom_comp_iff α hα β hβ] at h1
  rw [quasiIso_mapHom_comp_iff β hβ α hα] at h2
  exact (quasiIso_of_two_out_of_six h1 h2).1

/-- Let `𝓑'` be connected, and suppose that `α ∘ β` and the identity of `𝓑'` are related by a chain
of pointed homotopies. Then for each cohesive module `E'` over `𝓑'` there is a closed isomorphism
`U` of degree zero from `α_* β_* E'` to `E'`. Both modules have the same graded module `V`, and `U`
is the identity modulo `V ⊗ B'^{>0}`. -/
theorem exists_closedIso_map_map (hf' : f'.IsConnected) (hα : α.IsOver f f') (hβ : β.IsOver f' f)
    (h' : Relation.EqvGen (CdgaHom.PointedHomotopic.{v} f' f') (α.comp β) (CdgaHom.id 𝓑'))
    (E' : CohesiveModule.{u, v, w} f') :
    ∃ U : ClosedIso ((E'.map β hβ).map α hα) E', ∀ x : E'.carrier,
      U.hom.1 (E'.tmul f' x 1) - E'.tmul f' x 1 ∈ E'.tensorSpan f' 𝓑'.positive := by
  obtain ⟨U, hU⟩ := exists_closedIso_of_eqvGen hf' h' (hα.comp hβ)
    (CdgaHom.isOver_id f') E'
  exact ⟨ClosedIso.congr (E'.map_map_connection β hβ α hα (hα.comp hβ)).symm
    (E'.map_id_connection (CdgaHom.isOver_id f')) U, hU⟩

/-- **Homotopy invariance of the dg category of cohesive modules.** Let `𝓑` and `𝓑'` be connected
commutative dg algebras with the functions `A`, and let `α : 𝓑 → 𝓑'` and `β : 𝓑' → 𝓑` be
homomorphisms which are the identity on functions. Suppose that `β ∘ α` and the identity of `𝓑` are
related by a chain of pointed homotopies, and that `α ∘ β` and the identity of `𝓑'` are related by a
chain of pointed homotopies. Let `R` be a condition on graded finitely generated projective
`A`-modules with an `A`-linear endomorphism. Then the extension of scalars `α_*` is a
quasi-equivalence from the dg category of the cohesive modules over `𝓑` whose graded module with the
internal differential satisfies `R` to the dg category of the cohesive modules over `𝓑'` with the
same property. The assumptions are symmetric in `α` and `β`, so `β_*` is a quasi-equivalence as
well. -/
theorem isQuasiEquivalence_of_homotopyInverse (hf : f.IsConnected) (hf' : f'.IsConnected)
    (hα : α.IsOver f f') (hβ : β.IsOver f' f)
    (h : Relation.EqvGen (CdgaHom.PointedHomotopic.{v} f f) (β.comp α) (CdgaHom.id 𝓑))
    (h' : Relation.EqvGen (CdgaHom.PointedHomotopic.{v} f' f') (α.comp β) (CdgaHom.id 𝓑'))
    (R : ∀ V : GradedProjective.{u, w} A, (V →ₗ[A] V) → Prop) :
    IsQuasiEquivalence α hα (fun E => R E.toGradedProjective (E.internal hf))
      (fun E' => R E'.toGradedProjective (E'.internal hf')) where
  map_mem E hE := by rwa [E.map_internal hf hf' α hα]
  quasiIso_mapHom E₁ E₂ _ _ := quasiIso_mapHom_of_homotopyInverse hf hf' hα hβ h h' E₁ E₂
  exists_closedIso E' hE' := by
    refine ⟨E'.map β hβ, by rwa [E'.map_internal hf' hf β hβ], ?_⟩
    obtain ⟨U, _⟩ := exists_closedIso_map_map hf' hα hβ h' E'
    exact ⟨U⟩

/-- Under the same assumptions the extension of scalars `α_*` is a quasi-equivalence from the dg
category of all cohesive modules over `𝓑` to the dg category of all cohesive modules over `𝓑'`. -/
theorem isQuasiEquivalence_univ_of_homotopyInverse (hf : f.IsConnected) (hf' : f'.IsConnected)
    (hα : α.IsOver f f') (hβ : β.IsOver f' f)
    (h : Relation.EqvGen (CdgaHom.PointedHomotopic.{v} f f) (β.comp α) (CdgaHom.id 𝓑))
    (h' : Relation.EqvGen (CdgaHom.PointedHomotopic.{v} f' f') (α.comp β) (CdgaHom.id 𝓑')) :
    IsQuasiEquivalence α hα (fun _ : CohesiveModule.{u, v, w} f => True) (fun _ => True) :=
  isQuasiEquivalence_of_homotopyInverse hf hf' hα hβ h h' fun _ _ => True

end HomotopyInverse

end GlobalResolutions.CohesiveModule
