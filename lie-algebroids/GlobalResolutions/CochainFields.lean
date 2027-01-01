module

public import GlobalResolutions.CochainSimplicialPresheaf
public import GlobalResolutions.FieldSimplicialPresheaf

/-!
# The simplices of a free graded commutative dg algebra in terms of fields

Let `G 0`, `G 1`, … be finitely generated projective modules over the smooth functions on a manifold
`N`, for example the modules of the sections of vector bundles. Let `Q` be a differential on the
free graded commutative algebra `Split A (duals A G)` on the dual modules, where `A = C^∞(N)` and
the dual of `G i` has the degree `i + 1`. There are two descriptions of the maps of dg manifolds
from `U × T[1]Δ^n` to the dg manifold with this algebra of functions:

* a base map `σ : U × Δ^n → N` together with a homomorphism from this dg algebra to the forms along
  the simplex, see `CochainSimplex`;
* a base map `σ` together with fields, which are differential forms of degree `i + 1` along the
  simplex with values in the pull-back of `G i` along `σ`, and which satisfy the equations that
  belong to `Q`, see `FieldSimplex`.

The homomorphism is determined by its values on the generators. Let `l` be an element of the dual of
`G i`. The value on the generator `unsigned A G i l` is the form which one obtains from the field of
degree `i + 1` by the evaluation of `l`. For the normalized generator `symbol A (duals A G) i l`
there is the additional sign `normSign i`. See `FieldSimplex.toSplit_unsigned` and
`FieldSimplex.toSplit_symbol` in `GlobalResolutions.FieldSimplexValues`. In this file we show that
this correspondence is an isomorphism of simplicial presheaves over the smooth simplices of `N`.

## Main definitions

* `SimplicialPresheaf.isoOfEquiv`: an isomorphism of simplicial presheaves over a manifold from
  bijections of the simplices.
* `Kernel.CE.CochainSimplex.overIso`: isomorphic dg algebras over the smooth functions have
  isomorphic simplicial presheaves.
* `Kernel.CE.splitCdga Q`, `Kernel.CE.splitFunctions Q`: the algebra `Split A E` with the
  differential `Q` as a dg algebra over `A`.
* `Kernel.CE.CochainSimplex.equivFieldSimplex`: the correspondence of the simplices.
* `Kernel.CE.CochainSimplex.fieldPresheafIso`, `Kernel.CE.CochainSimplex.fieldOverIso`: the
  isomorphism of the simplicial presheaves, and the isomorphism over the smooth simplices of `N`.
-/

@[expose] public section

open CategoryTheory HolFol Opposite Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open GlobalResolutions.Kernel.Bar.TestOpen
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions

universe u v w

/-! ### Isomorphisms of simplicial presheaves -/

namespace SimplicialPresheaf

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S T : SimplicialPresheaf.{w} I M}

/-- **Isomorphisms of simplicial presheaves over `M`.** A family of bijections between the simplices
of `S` and `T` is an isomorphism if it commutes with the operators, with the pull-back along smooth
maps of the parameters, and with the maps to `M` which belong to the vertices. -/
def isoOfEquiv (e : ∀ (U : TestOpen) (n : ℕ), S.Simplex U n ≃ T.Simplex U n)
    (map : ∀ (U : TestOpen) {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : S.Simplex U n),
      e U m ((S.toFunctor.obj (op U)).map θ.op σ) =
        (T.toFunctor.obj (op U)).map θ.op (e U n σ))
    (pull : ∀ {U V : TestOpen} (h : V ⟶ U) (n : ℕ) (σ : S.Simplex U n),
      e V n (pull h σ) = SimplicialPresheaf.pull h (e U n σ))
    (base : ∀ (U : TestOpen) (v : S.Simplex U 0), T.base (e U 0 v) = S.base v) : S ≅ T where
  hom :=
    { toNatTrans :=
        { app := fun U =>
            { app := fun n => ↾(e (unop U) (unop n).len)
              naturality := fun _ _ θ =>
                ConcreteCategory.hom_ext _ _ fun σ => map (unop U) θ.unop σ }
          naturality := fun _ _ h => SSet.hom_ext fun n =>
            ConcreteCategory.hom_ext _ _ fun σ => pull h.unop (unop n).len σ }
      base_app := fun v => base _ v }
  inv :=
    { toNatTrans :=
        { app := fun U =>
            { app := fun n => ↾(e (unop U) (unop n).len).symm
              naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun σ =>
                (e _ _).symm_apply_eq.mpr <| .symm <| (map (unop U) θ.unop _).trans <|
                  congrArg _ ((e _ _).apply_symm_apply σ) }
          naturality := fun _ _ h => SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun σ =>
            (e _ _).symm_apply_eq.mpr <| .symm <| (pull h.unop (unop n).len _).trans <|
              congrArg _ ((e _ _).apply_symm_apply σ) }
      base_app := fun {U} v => (base U _).symm.trans (congrArg _ ((e U 0).apply_symm_apply v)) }
  hom_inv_id := Hom.ext <| NatTrans.ext <| funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun σ => (e _ _).symm_apply_apply σ
  inv_hom_id := Hom.ext <| NatTrans.ext <| funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun σ => (e _ _).apply_symm_apply σ

end SimplicialPresheaf

namespace Kernel.CE

/-! ### Isomorphic dg algebras -/

section Iso

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {N : Type u} [TopologicalSpace N] [ChartedSpace H N]
  {C D : Type u} [Ring C] [Algebra ℝ C] [Ring D] [Algebra ℝ D] {𝓒 : Cdga ℝ C} {𝓓 : Cdga ℝ D}
  {f : 𝓒.Functions C^∞⟮I, N; ℝ⟯} {g : 𝓓.Functions C^∞⟮I, N; ℝ⟯}

/-- Isomorphic dg algebras over the smooth functions on `N` have isomorphic simplicial presheaves
over the smooth simplices of `N`. -/
def CochainSimplex.overIso (φ : CdgaHom 𝓓 𝓒) (ψ : CdgaHom 𝓒 𝓓) (hφ : φ.IsOver g f)
    (hψ : ψ.IsOver f g) (h : φ.comp ψ = .id 𝓒) (h' : ψ.comp φ = .id 𝓓) : over f ≅ over g where
  hom := overMap φ hφ
  inv := overMap ψ hψ
  hom_inv_id := (overMap_comp φ hφ ψ hψ).symm.trans ((overMap_congr h _ _).trans (overMap_id f))
  inv_hom_id := (overMap_comp ψ hψ φ hφ).symm.trans ((overMap_congr h' _ _).trans (overMap_id g))

end Iso

/-! ### The split algebra as a dg algebra over the functions -/

section Split

variable {A : Type*} [CommRing A] [Algebra ℝ A] {E : ℕ → Type*} [∀ i, AddCommGroup (E i)]
  [∀ i, Module A (E i)] (Q : Differential (grading A E))

/-- The free graded commutative algebra `Split A E` with the differential `Q`, as a commutative dg
algebra of the package `HolFol`. -/
def splitCdga : Cdga ℝ (Split A E) := Q.cdga (gradedComm A E)

/-- The functions in the dg algebra `splitCdga Q` are the elements of `A`. -/
def splitFunctions : (splitCdga Q).Functions A where
  toAlgHom := IsScalarTower.toAlgHom ℝ A (Split A E)
  map_mem := coeff_mem A E

theorem splitFunctions_apply (a : A) :
    (splitFunctions Q).toAlgHom a = algebraMap A (Split A E) a := rfl

end Split

section Simplices

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners ℝ F H} {P : Set X} {R : Set Y}
  {p q : ℕ}

/-- The simplices of the dg algebra `splitCdga Q` in the sense of `CochainSimplex` are the simplices
`SplitSimplex I N E Q P p`. -/
def CochainSimplex.equivSplitSimplex {E : ℕ → Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, Module C^∞⟮I, N; ℝ⟯ (E i)] (Q : Differential (grading C^∞⟮I, N; ℝ⟯ E)) (P : Set X)
    (p : ℕ) : CochainSimplex (splitFunctions Q) P p ≃ SplitSimplex I N E Q P p where
  toFun a := ⟨a.base, a.joint, a.map.scalarMap, scalarMap_ext a.map_functions, a.map.map_d⟩
  invFun a := ⟨a.base, a.joint, .ofScalarMap a.map a.commutes,
    fun b => congrArg (fun Φ => Φ.hom b) a.coeff⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
  [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)] [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]
  (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)))

/-- Let `Q` be a differential on the free graded commutative algebra on the duals of finitely
generated projective modules. The simplices of this dg algebra are the simplices which are described
by a base map and fields with values in the modules. -/
def CochainSimplex.equivFieldSimplex (P : Set X) (p : ℕ) :
    CochainSimplex (splitFunctions Q) P p ≃ FieldSimplex I N G Q P p :=
  (equivSplitSimplex Q P p).trans (FieldSimplex.equiv Q P p).symm

variable {Q} (a : CochainSimplex (splitFunctions Q) P p)

/-- The homomorphism which belongs to the fields of a simplex `a` is the homomorphism of `a`. -/
theorem CochainSimplex.toSplit_equivFieldSimplex :
    (equivFieldSimplex Q P p a).toSplit = equivSplitSimplex Q P p a :=
  (FieldSimplex.equiv Q P p).apply_symm_apply _

/-- The correspondence does not change the base map. -/
theorem CochainSimplex.base_equivFieldSimplex : (equivFieldSimplex Q P p a).base = a.base :=
  FieldSimplex.equiv_symm_base _

/-- The correspondence commutes with the change of the parameters. -/
theorem CochainSimplex.equivFieldSimplex_change {h : Y → X} (hh : SmoothParameter h R P) :
    equivFieldSimplex Q R p (a.change hh) = (equivFieldSimplex Q P p a).change hh := by
  refine (FieldSimplex.equiv Q R p).symm_apply_eq.mpr ?_
  rw [FieldSimplex.equiv_apply, FieldSimplex.toSplit_change, toSplit_equivFieldSimplex]
  rfl

/-- The correspondence commutes with the pull-back along maps of simplices. -/
theorem CochainSimplex.equivFieldSimplex_pullback (τ : SimplexMap p q) :
    equivFieldSimplex Q P q (a.pullback τ) = (equivFieldSimplex Q P p a).pullback τ := by
  refine (FieldSimplex.equiv Q P q).symm_apply_eq.mpr ?_
  rw [FieldSimplex.equiv_apply, FieldSimplex.toSplit_pullback, toSplit_equivFieldSimplex]
  rfl

end Simplices

section Presheaves

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {N : Type u} [TopologicalSpace N] [ChartedSpace H N]

/-- **The two descriptions of the simplices for a differential `Q`.** Let `Q` be a differential on
the free graded commutative algebra on the duals of finitely generated projective modules `G i`. The
simplicial presheaf of this dg algebra is isomorphic to the simplicial presheaf of the base maps
with fields. -/
def CochainSimplex.fieldPresheafIso {G : ℕ → Type v} [∀ i, AddCommGroup (G i)]
    [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)] [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G))) :
    simplicialPresheaf (splitFunctions Q) ≅ FieldSimplex.simplicialPresheaf I N G Q :=
  SimplicialPresheaf.isoOfEquiv (fun U n => equivFieldSimplex Q U.domain n)
    (fun U _ _ θ σ => (equivFieldSimplex_pullback (simplexEquiv _ U _ σ) _).trans
      (FieldSimplex.simplex_apply I N G Q θ U _).symm)
    (fun h n σ => (equivFieldSimplex_change (simplexEquiv _ _ n σ) h.smooth).trans
      (FieldSimplex.parameter_apply I N G Q n h _).symm)
    fun U v => funext fun x => congrArg (fun b => b x center)
      (base_equivFieldSimplex (simplexEquiv _ U 0 v))

/-- **The two descriptions over the smooth simplices of `N`.** The isomorphism
`CochainSimplex.fieldPresheafIso` does not change the base maps of the simplices. -/
def CochainSimplex.fieldOverIso {G : ℕ → Type u} [∀ i, AddCommGroup (G i)]
    [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)] [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G))) :
    over (splitFunctions Q) ≅ .mk (FieldSimplex.baseMap I N G Q) :=
  Over.isoMk (fieldPresheafIso Q) <| SimplicialPresheaf.Hom.ext <| NatTrans.ext <|
    funext fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun σ =>
      Subtype.ext (base_equivFieldSimplex (Q := Q) σ)

end Presheaves

end Kernel.CE

end GlobalResolutions
