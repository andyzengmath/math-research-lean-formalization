module

public import GlobalResolutions.MCFunctionPullback
public import GlobalResolutions.SmoothFormCdga
public import HolFol.Cylinder

/-!
# Simplices of a dg algebra over the smooth functions

Let `N` be a manifold and let `𝓒` be a commutative dg algebra together with a homomorphism
`f : C^∞(N) → 𝓒` to the elements of degree zero. The main example is the Chevalley–Eilenberg algebra
`CE(E)` of an `L∞`-algebroid `E` over `N`. One can think of `𝓒` as the algebra of functions on a
dg manifold `𝓔` with a projection to `N`; for `CE(E)` this is the dg manifold `E[1]`.

Let `P` be a subset of a normed space, for example an open subset `U` of some `ℝ^d`. A `p`-simplex
of `𝓒` over `P` is a map from `P × T[1]Δ^p` to this dg manifold, where the differential of the
source acts only along the simplex. In terms of functions it consists of

* a base map `σ : P × Δ^p → N`, which is smooth up to the faces, and
* a homomorphism of dg algebras `Φ : 𝓒 → Ω(Δ^p; C^∞(P))` to the forms along the simplex with smooth
  dependence on `P`, whose restriction to the functions on `N` is the pull-back along `σ`.

The simplex `Δ^p` is realized as the set `ordered p`, and `Ω(Δ^p; C^∞(P))` is the dg algebra
`ScalarFamily.cdga P p`, see `GlobalResolutions.SmoothFormCdga`.

For `𝓒 = CE(E)` these are the simplices of the full smooth integration of `E`,
`Int(E)_p(U) = Map_NQ(U × T[1]Δ^p, E[1])`. No bundle and no projective module is used here: the
definition makes sense for each dg algebra over the smooth functions.

The simplices can be restricted and pulled back along maps of the parameters and of the simplices. A
homomorphism of dg algebras `𝓓 → 𝓒` which is the identity on the functions on `N` is a map of dg
manifolds over `N` in the other direction, and it acts on the simplices by composition.

## Main definitions

* `CochainSimplex f P p`: the `p`-simplices of `𝓒` over `P`.
* `CochainSimplex.change`, `CochainSimplex.restrict`: the change of the parameters along a smooth
  map, and the restriction to a smaller set of parameters.
* `CochainSimplex.pullback`: the pull-back along a map of simplices.
* `CochainSimplex.comp`: the action of a homomorphism `𝓓 → 𝓒` which is the identity on functions.

## Main results

* `CochainSimplex.map_functions_iff`: the compatibility of `Φ` and `σ` in terms of the values at the
  points of `P × Δ^p`.
* `CochainSimplex.change_comp`, `CochainSimplex.pullback_comp`, `CochainSimplex.change_pullback`:
  the functoriality in the parameters and in the simplex.
* `CochainSimplex.comp_id`, `CochainSimplex.comp_comp`, `CochainSimplex.comp_change`,
  `CochainSimplex.comp_pullback`: the functoriality in the dg algebra, and the compatibility of this
  action with the other operations.
-/

@[expose] public section

open HolFol Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners ℝ F H}
  {C D D' : Type*} [Ring C] [Algebra ℝ C] [Ring D] [Algebra ℝ D] [Ring D'] [Algebra ℝ D']
  {𝓒 : Cdga ℝ C} {𝓓 : Cdga ℝ D} {𝓓' : Cdga ℝ D'}
  {P S T : Set X} {R : Set Y} {V : Set Z} {p q r : ℕ}

/-- **A `p`-simplex of a dg algebra over the smooth functions.** Let `f` be a homomorphism from the
smooth functions on `N` to the elements of degree zero of a commutative dg algebra `𝓒`. A
`p`-simplex of `𝓒` with parameters in `P` is a base map `σ : P × Δ^p → N` together with a
homomorphism of dg algebras from `𝓒` to the differential forms along `Δ^p` with smooth dependence on
`P` which extends the pull-back of functions along `σ`.

If `𝓒` is the Chevalley–Eilenberg algebra of an `L∞`-algebroid `E` over `N`, this is a simplex of
the full smooth integration of `E`, a map `P × T[1]Δ^p → E[1]` of dg manifolds. -/
structure CochainSimplex (f : 𝓒.Functions C^∞⟮I, N; ℝ⟯) (P : Set X) (p : ℕ) where
  /-- The base map `σ : P × Δ^p → N`. -/
  base : P → ordered p → N
  /-- The base map is smooth up to the faces of the simplex, jointly in both variables. -/
  joint : Joint I base
  /-- The homomorphism of dg algebras to the forms along the simplex. The differential of the forms
  acts only in the directions of the simplex. -/
  map : CdgaHom 𝓒 (ScalarFamily.cdga P p)
  /-- On the functions on `N` the homomorphism is the pull-back along the base map. -/
  map_functions : ∀ a, map.toAlgHom (f.toAlgHom a) = (functions joint).hom a

namespace CochainSimplex

variable {f : 𝓒.Functions C^∞⟮I, N; ℝ⟯} {g : 𝓓.Functions C^∞⟮I, N; ℝ⟯}
  {g' : 𝓓'.Functions C^∞⟮I, N; ℝ⟯}

/-- A simplex is determined by its base map and its homomorphism. -/
@[ext] theorem ext {a b : CochainSimplex f P p} (hb : a.base = b.base) (hm : a.map = b.map) :
    a = b := by
  cases a
  cases b
  congr

/-- A homomorphism to the forms along the simplex restricts to the pull-back of functions along `σ`
if and only if its value on a function `a` is `a (σ x t)` at each point `(x, t)`. -/
theorem map_functions_iff {σ : P → ordered p → N} (h : Joint I σ)
    (Φ : CdgaHom 𝓒 (ScalarFamily.cdga P p)) :
    (∀ a, Φ.toAlgHom (f.toAlgHom a) = (functions h).hom a) ↔
      ∀ a (x : P) (t : ordered p),
        (ScalarFamily.point x t).hom (Φ.toAlgHom (f.toAlgHom a)) = a (σ x t) := by
  constructor
  · intro hΦ a x t
    rw [hΦ, point_functions]
  · intro hΦ a
    exact ScalarFamily.ext_zero (Φ.map_mem (f.map_mem a)) (pullFunction_mem h a) fun x t =>
      (hΦ a x t).trans (point_functions h a x t).symm

/-- The value of the homomorphism of a simplex on a function `a` is `a (σ x t)` at each point
`(x, t)`. -/
theorem point_map_functions (a : CochainSimplex f P p) (b : C^∞⟮I, N; ℝ⟯) (x : P)
    (t : ordered p) :
    (ScalarFamily.point x t).hom (a.map.toAlgHom (f.toAlgHom b)) = b (a.base x t) :=
  (map_functions_iff a.joint a.map).mp a.map_functions b x t

variable (a : CochainSimplex f P p)

/-! ### Change of the parameters -/

section Change

variable {h : Y → X} (hh : SmoothParameter h R P)

/-- The change of the parameters of a simplex along a smooth map `h : R → P`. -/
def change : CochainSimplex f R p where
  base y := a.base ⟨h y, hh.maps y.property⟩
  joint := a.joint.change hh
  map := (ScalarFamily.changeHom hh p).comp a.map
  map_functions b := (congrArg (ScalarFamily.change hh p).hom (a.map_functions b)).trans
    (congrArg (fun Φ => Φ.hom b) (functions_change a.joint hh)).symm

/-- The change of the parameters depends only on the values of the map on the set `R`. -/
theorem change_congr {h' : Y → X} (hh' : SmoothParameter h' R P) (he : EqOn h h' R) :
    a.change hh = a.change hh' :=
  ext (funext fun y => congrArg a.base (Subtype.ext (he y.property)))
    (congrArg (fun φ => φ.comp a.map) (ScalarFamily.changeHom_congr hh hh' he p))

/-- The change of the parameters along the identity does nothing. -/
theorem change_id : a.change (.id P) = a := rfl

/-- The change of the parameters along a composition. -/
theorem change_comp {k : Z → Y} (hk : SmoothParameter k V R) :
    a.change (hh.comp hk) = (a.change hh).change hk := rfl

/-- The restriction of a simplex to a smaller set of parameters. -/
def restrict (h : S ⊆ P) : CochainSimplex f S p := a.change (.restrict h)

theorem restrict_trans (h : S ⊆ P) (k : T ⊆ S) :
    a.restrict (k.trans h) = (a.restrict h).restrict k := rfl

end Change

/-! ### Maps of simplices -/

section Pullback

/-- The pull-back of a simplex along the affine map `Δ^q → Δ^p` which belongs to a monotone map `τ`
of the vertices. -/
def pullback (τ : SimplexMap p q) : CochainSimplex f P q where
  base x s := a.base x ⟨τ.map s, τ.mapsTo_ordered s.property⟩
  joint := a.joint.simplex τ
  map := (ScalarFamily.pullbackHom τ P).comp a.map
  map_functions b := (congrArg (ScalarFamily.pullback τ P).hom (a.map_functions b)).trans
    (congrArg (fun Φ => Φ.hom b) (functions_pullback a.joint τ)).symm

/-- The pull-back along the identity of the simplex does nothing. -/
theorem pullback_top : a.pullback (Face.top p) = a :=
  ext (funext fun x => funext fun t => congrArg (a.base x) (Subtype.ext (SimplexMap.map_top t.val)))
    (congrArg (fun φ => φ.comp a.map) (ScalarFamily.pullbackHom_top P p))

/-- The pull-back along a composition of maps of simplices. -/
theorem pullback_comp (τ : SimplexMap p q) (κ : SimplexMap q r) :
    a.pullback (τ.comp κ) = (a.pullback τ).pullback κ :=
  ext (funext fun x => funext fun t => congrArg (a.base x) (Subtype.ext (τ.map_comp κ t)))
    (congrArg (fun φ => φ.comp a.map) (ScalarFamily.pullbackHom_comp τ κ P))

/-- The change of the parameters commutes with the pull-back along maps of simplices. -/
theorem change_pullback {h : Y → X} (hh : SmoothParameter h R P) (τ : SimplexMap p q) :
    (a.pullback τ).change hh = (a.change hh).pullback τ :=
  ext rfl (congrArg (fun φ => φ.comp a.map) (ScalarFamily.changeHom_comp_pullbackHom hh τ))

theorem restrict_pullback (h : S ⊆ P) (τ : SimplexMap p q) :
    (a.pullback τ).restrict h = (a.restrict h).pullback τ :=
  a.change_pullback (.restrict h) τ

end Pullback

/-! ### The action of homomorphisms of dg algebras -/

section Comp

variable (φ : CdgaHom 𝓓 𝓒) (hφ : φ.IsOver g f)

/-- **The action of a homomorphism of dg algebras on the simplices.** A homomorphism `φ : 𝓓 → 𝓒`
which is the identity on the functions on `N` sends a simplex of `𝓒` with the homomorphism `Φ` to
the simplex of `𝓓` with the homomorphism `Φ ∘ φ` and with the same base map. -/
def comp : CochainSimplex g P p where
  base := a.base
  joint := a.joint
  map := a.map.comp φ
  map_functions b := (congrArg a.map.toAlgHom (hφ b)).trans (a.map_functions b)

@[simp] theorem comp_base : (a.comp φ hφ).base = a.base := rfl

@[simp] theorem comp_map : (a.comp φ hφ).map = a.map.comp φ := rfl

/-- The identity acts as the identity. -/
theorem comp_id : a.comp (.id 𝓒) (CdgaHom.isOver_id f) = a := rfl

/-- The action of a composition of homomorphisms. -/
theorem comp_comp (ψ : CdgaHom 𝓓' 𝓓) (hψ : ψ.IsOver g' g) :
    a.comp (φ.comp ψ) (hφ.comp hψ) = (a.comp φ hφ).comp ψ hψ := rfl

/-- The action commutes with the change of the parameters. -/
theorem comp_change {h : Y → X} (hh : SmoothParameter h R P) :
    (a.comp φ hφ).change hh = (a.change hh).comp φ hφ := rfl

/-- The action commutes with the restriction to a smaller set of parameters. -/
theorem comp_restrict (h : S ⊆ P) : (a.comp φ hφ).restrict h = (a.restrict h).comp φ hφ := rfl

/-- The action commutes with the pull-back along maps of simplices. -/
theorem comp_pullback (τ : SimplexMap p q) :
    (a.comp φ hφ).pullback τ = (a.pullback τ).comp φ hφ := rfl

end Comp

end CochainSimplex

end GlobalResolutions.Kernel.CE
