module

public import GlobalResolutions.CohesiveEquivalence
public import GlobalResolutions.GeometricResolutions
public import HolFol.CochainCylinder
public import HolFol.HomotopyInverse
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Invariance of cohesive modules under weak equivalences

Let `A` be a commutative algebra over the real numbers, for example the smooth functions on a
manifold. Let `X` be an `L∞`-algebroid over `A` in negative degrees of the shifted grading. Its
Chevalley–Eilenberg algebra is a connected commutative dg algebra with the functions `A`. The
cohesive modules over it are called cohesive modules over `X`
(`GlobalResolutions.CohesiveModuleOver`). They are the objects of a dg category.

An `L∞`-morphism `F : X → Y` induces a homomorphism of the Chevalley–Eilenberg algebras, the
pull-back of cochains (`HolFol.cePull`), and the extension of scalars along this homomorphism is a
dg functor `F^*` from the cohesive modules over `Y` to the cohesive modules over `X`.

* `GlobalResolutions.isQuasiEquivalence_cePull`: if the modules of `X` and `Y` are projective and
  the first Taylor coefficient of `F` is a quasi-isomorphism, then `F^*` is a quasi-equivalence
  (`GlobalResolutions.CohesiveModule.IsQuasiEquivalence`): it is a quasi-isomorphism on the Hom
  complexes, and each cohesive module over `X` is isomorphic to some `F^* E` by a closed isomorphism
  of degree zero. The same holds for the full dg subcategories of the objects whose graded module
  with the internal differential satisfies a given condition `R`. For the smooth functions on a
  manifold an example is the condition that the cohomology of the internal differential on the
  fibres has locally constant rank (`GlobalResolutions.isQuasiEquivalence_cePull_isRegular`).
* `GlobalResolutions.isQuasiEquivalence_of_isResolution`: any two geometric resolutions `X` and `Y`
  of a module of derivations have quasi-equivalent categories of cohesive modules. Here the
  homogeneous parts need not be finitely generated (`HolFol.LInfAlgebroidCat.IsResolution`), in
  contrast to `GlobalResolutions.IsGeometricResolution`. There is an `L∞`-morphism from `X` to `Y`,
  and each `L∞`-morphism from `X` to `Y` induces a quasi-equivalence.

This is Theorem 6.4 of the paper for modules over `A`. In the paper `A` is the algebra of the smooth
functions on a manifold, the homogeneous parts of `X` and `Y` are finitely generated, and the
cochains are the multilinear maps over `A`, as here. All letters have negative degree. So a cochain
of degree `n` vanishes on the words with more than `n` letters, and only finitely many symmetric
powers occur in each degree. Here the modules need not be finitely generated, and there is no bound
on the degrees. The degree `-(i + 1)` here is the homological degree `i ≥ 0` in the paper. It is not
proved here that the finitely generated projective modules over the smooth functions are the modules
of sections of vector bundles.

The algebra `A` and the modules of `X` and `Y` belong to the universe `Type`, because
`HolFol.LInfAlgebroidCat` uses one universe for the field, the algebra and the modules, and the
field is `ℝ`.

For the proof let `G` be a homotopy inverse of `F`
(`HolFol.LInfAlgebroidCat.IsWeakEquiv.exists_homotopyInverse`). The homotopies are `L∞`-morphisms
over the polynomial forms on the interval, and they induce pointed homotopies between the pull-backs
of cochains (`HolFol.LInfAlgebroidCat.pointedHomotopic_cePull`). So the pull-back along `G` is a
homotopy inverse of the pull-back along `F`, and the assertion follows from the homotopy invariance
of the cohesive modules (`GlobalResolutions.CohesiveModule.isQuasiEquivalence_of_homotopyInverse`).
-/

@[expose] public section

noncomputable section

open CategoryTheory HolFol HolFol.LInfAlgebroidCat SimplicialCategory
open scoped ContDiff Manifold TensorProduct

universe w

namespace GlobalResolutions

variable {A : Type} [CommRing A] [Algebra ℝ A] {X Y : LInfAlgebroidCat (Cdga.ofComm ℝ A)}

/-- The cohesive modules over an `L∞`-algebroid `X` over `A`: the graded finitely generated
projective `A`-modules with a flat superconnection over the Chevalley–Eilenberg algebra of `X`. -/
abbrev CohesiveModuleOver (X : LInfAlgebroidCat (Cdga.ofComm ℝ A)) : Type (w + 1) :=
  CohesiveModule.{0, 0, w} (ceFunctions X.str)

/-- The pull-backs of cochains along homotopic `L∞`-morphisms are related by a chain of pointed
homotopies. -/
theorem eqvGen_pointedHomotopic_cePull (hX : X.IsConnective) {F G : X ⟶ Y} (h : Homotopic F G) :
    Relation.EqvGen (CdgaHom.PointedHomotopic.{0} (ceFunctions Y.str) (ceFunctions X.str))
      (cePull F) (cePull G) := by
  induction h with
  | rel F G h => exact .rel _ _ (pointedHomotopic_cePull hX h)
  | refl F => exact .refl _
  | symm F G _ h => exact h.symm
  | trans F G H _ _ h h' => exact h.trans _ _ _ h'

/-- **Invariance of cohesive modules under weak equivalences** (Theorem 6.4 of the paper). Let `X`
and `Y` be `L∞`-algebroids in negative degrees over a commutative algebra `A` over the real numbers,
on graded projective modules, and let `F : X → Y` be an `L∞`-morphism whose first Taylor coefficient
is a quasi-isomorphism. Let `R` be a condition on graded finitely generated projective `A`-modules
with an `A`-linear endomorphism. Then the extension of scalars `F^*` along the pull-back of cochains
is a quasi-equivalence from the dg category of the cohesive modules over `Y` whose graded module
with the internal differential satisfies `R` to the dg category of the cohesive modules over `X`
with the same property. -/
theorem isQuasiEquivalence_cePull (hX : X.IsConnective) (hY : Y.IsConnective)
    [Module.Projective A X.carrier] [Module.Projective A Y.carrier] {F : X ⟶ Y}
    (hF : IsWeakEquiv F) (R : ∀ V : GradedProjective.{0, w} A, (V →ₗ[A] V) → Prop) :
    CohesiveModule.IsQuasiEquivalence (cePull F) (cePull_isOver F)
      (fun E : CohesiveModuleOver.{w} Y =>
        R E.toGradedProjective (E.internal (isConnected_ceFunctions Y.str hY)))
      (fun E : CohesiveModuleOver.{w} X =>
        R E.toGradedProjective (E.internal (isConnected_ceFunctions X.str hX))) := by
  obtain ⟨G, -, hGF, hFG⟩ := hF.exists_homotopyInverse hX hY
  have h := eqvGen_pointedHomotopic_cePull hY hGF
  have h' := eqvGen_pointedHomotopic_cePull hX hFG
  have e : cePull (G ≫ F) = (cePull G).comp (cePull F) := cePull_comp F G
  have e' : cePull (F ≫ G) = (cePull F).comp (cePull G) := cePull_comp G F
  rw [e, show cePull (𝟙 Y) = _ from cePull_id Y.str] at h
  rw [e', show cePull (𝟙 X) = _ from cePull_id X.str] at h'
  exact CohesiveModule.isQuasiEquivalence_of_homotopyInverse _ _ (cePull_isOver F)
    (cePull_isOver G) h h' R

/-- Under the same assumptions the extension of scalars `F^*` is a quasi-equivalence from the dg
category of all cohesive modules over `Y` to the dg category of all cohesive modules over `X`. -/
theorem isQuasiEquivalence_univ_cePull (hX : X.IsConnective) (hY : Y.IsConnective)
    [Module.Projective A X.carrier] [Module.Projective A Y.carrier] {F : X ⟶ Y}
    (hF : IsWeakEquiv F) :
    CohesiveModule.IsQuasiEquivalence (cePull F) (cePull_isOver F)
      (fun _ : CohesiveModuleOver.{w} Y => True) (fun _ : CohesiveModuleOver.{w} X => True) :=
  isQuasiEquivalence_cePull hX hY hF fun _ _ => True

/-! ### Regular objects -/

section Regular

/-- Let `p : A → ℝ` be a homomorphism of rings, for example the value of smooth functions at a point
of a manifold, and let `δ` be an `A`-linear endomorphism of degree one with square zero of a graded
module `V`. This is the dimension of the cohomology in degree `i` of the fibre of `(V, δ)` at `p`,
that is, of the complex `ℝ ⊗_A V`, where `A` acts on `ℝ` through `p`. The part of degree `i` of the
fibre is the image of the component of degree `i`, and the cohomology in degree `i` is the image of
the cycles of degree `i` in the quotient by the boundaries. -/
def fibreCohomologyRank (p : A →+* ℝ) (V : GradedProjective.{0, w} A) (δ : V →ₗ[A] V) (i : ℤ) : ℕ :=
  letI := p.toAlgebra
  Module.finrank ℝ ((LinearMap.ker (δ.baseChange ℝ) ⊓
    LinearMap.range ((V.component i).baseChange ℝ)).map (LinearMap.range (δ.baseChange ℝ)).mkQ)

/-- Let each point `x` of a topological space `M` define a homomorphism `ev x : A → ℝ`. A graded
module `V` with a differential `δ` is **regular** if in each degree the dimension of the cohomology
of the fibre at `x` is a locally constant function of `x`. -/
def IsRegular {M : Type*} [TopologicalSpace M] (ev : M → A →+* ℝ) (V : GradedProjective.{0, w} A)
    (δ : V →ₗ[A] V) : Prop :=
  ∀ i, IsLocallyConstant fun x => fibreCohomologyRank (ev x) V δ i

/-- **Invariance of the regular cohesive modules under weak equivalences** (the second part of
Theorem 6.4 of the paper). Let `F : X → Y` be a weak equivalence between `L∞`-algebroids in negative
degrees on graded projective modules. Then `F^*` is a quasi-equivalence from the dg category of the
regular cohesive modules over `Y` to the dg category of the regular cohesive modules over `X`. Here
a cohesive module is regular if the cohomology of its internal differential on the fibres has
locally constant dimension. -/
theorem isQuasiEquivalence_cePull_isRegular (hX : X.IsConnective) (hY : Y.IsConnective)
    [Module.Projective A X.carrier] [Module.Projective A Y.carrier] {F : X ⟶ Y}
    (hF : IsWeakEquiv F) {M : Type*} [TopologicalSpace M] (ev : M → A →+* ℝ) :
    CohesiveModule.IsQuasiEquivalence (cePull F) (cePull_isOver F)
      (fun E : CohesiveModuleOver.{w} Y =>
        IsRegular ev E.toGradedProjective (E.internal (isConnected_ceFunctions Y.str hY)))
      (fun E : CohesiveModuleOver.{w} X =>
        IsRegular ev E.toGradedProjective (E.internal (isConnected_ceFunctions X.str hX))) :=
  isQuasiEquivalence_cePull hX hY hF fun V δ => IsRegular ev V δ

end Regular

/-! ### Geometric resolutions -/

section Resolution

universe u

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  {𝔣 : Submodule A (Derivation k A A)} {X Y : LInfAlgebroidCat (Cdga.ofComm k A)}

/-- Any two `L∞`-morphisms to a geometric resolution of `𝔣` (`HolFol.LInfAlgebroidCat.IsResolution`)
from an `L∞`-algebroid in negative degrees on a graded projective module, whose anchor has values in
`𝔣`, are joined by a homotopy. -/
theorem nonempty_edge_of_isResolution (hX : X.IsConnective) [Module.Projective A X.carrier]
    (h : ∀ x, X.str.anchor x ∈ 𝔣) (hY : Y.IsResolution 𝔣) (F G : X ⟶ Y) :
    Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G)) :=
  Boundary.edge (Boundary.extend (hY.isContractibleKan_mapSSet hX h)) _ _

/-- Every `L∞`-morphism between two geometric resolutions of `𝔣` is a weak equivalence. -/
theorem isWeakEquiv_of_isResolution (hX : X.IsResolution 𝔣) (hY : Y.IsResolution 𝔣) (F : X ⟶ Y) :
    IsWeakEquiv F := by
  have := hX.projective
  have := hY.projective
  obtain ⟨G⟩ := hX.nonempty_hom hY.gr_eq_bot hY.anchor_mem
  exact isWeakEquiv_of_homotopic
    (.of_edge (nonempty_edge_of_isResolution hY.gr_eq_bot hY.anchor_mem hY (G ≫ F) (𝟙 Y)))
    (.of_edge (nonempty_edge_of_isResolution hX.gr_eq_bot hX.anchor_mem hX (F ≫ G) (𝟙 X)))

end Resolution

variable {𝔣 : Submodule A (Derivation ℝ A A)}

/-- **The cohesive modules over geometric resolutions** (the last part of Theorem 6.4 of the paper).
Let `X` and `Y` be geometric resolutions (`HolFol.LInfAlgebroidCat.IsResolution`) of a module `𝔣` of
derivations of `A`, of any length, with projective modules which need not be finitely generated.
Then there is an `L∞`-morphism from `X` to `Y`, and for every `L∞`-morphism `F` the extension of
scalars `F^*` is a quasi-equivalence from the cohesive modules over `Y` to the cohesive modules over
`X`. The same holds for the full dg subcategories which are given by a condition `R` on the graded
module with the internal differential. -/
theorem isQuasiEquivalence_of_isResolution (hX : X.IsResolution 𝔣) (hY : Y.IsResolution 𝔣) :
    Nonempty (X ⟶ Y) ∧ ∀ (F : X ⟶ Y) (R : ∀ V : GradedProjective.{0, w} A, (V →ₗ[A] V) → Prop),
      CohesiveModule.IsQuasiEquivalence (cePull F) (cePull_isOver F)
        (fun E : CohesiveModuleOver.{w} Y =>
          R E.toGradedProjective (E.internal (isConnected_ceFunctions Y.str hY.gr_eq_bot)))
        (fun E : CohesiveModuleOver.{w} X =>
          R E.toGradedProjective (E.internal (isConnected_ceFunctions X.str hX.gr_eq_bot))) :=
  have := hX.projective
  have := hY.projective
  ⟨hY.nonempty_hom hX.gr_eq_bot hX.anchor_mem, fun F R =>
    isQuasiEquivalence_cePull hX.gr_eq_bot hY.gr_eq_bot (isWeakEquiv_of_isResolution hX hY F) R⟩

/-- **Weakly equivalent `L∞`-algebroids have quasi-equivalent cohesive modules.** Let `X` and `Y` be
`L∞`-algebroids in negative degrees on graded projective modules which are joined by a zigzag of
weak equivalences between `L∞`-algebroids in negative degrees, whose modules need not be projective.
Then there is a weak equivalence `F : X → Y`, and for every condition `R` the extension of scalars
`F^*` is a quasi-equivalence from the cohesive modules over `Y` with the property `R` to the
cohesive modules over `X` with this property. -/
theorem exists_isQuasiEquivalence_of_weaklyEquivalent {hX : X.IsConnective} {hY : Y.IsConnective}
    [Module.Projective A X.carrier] [Module.Projective A Y.carrier]
    (h : WeaklyEquivalent ⟨X, hX⟩ ⟨Y, hY⟩) :
    ∃ F : X ⟶ Y, IsWeakEquiv F ∧ ∀ R : ∀ V : GradedProjective.{0, w} A, (V →ₗ[A] V) → Prop,
      CohesiveModule.IsQuasiEquivalence (cePull F) (cePull_isOver F)
        (fun E : CohesiveModuleOver.{w} Y =>
          R E.toGradedProjective (E.internal (isConnected_ceFunctions Y.str hY)))
        (fun E : CohesiveModuleOver.{w} X =>
          R E.toGradedProjective (E.internal (isConnected_ceFunctions X.str hX))) :=
  let ⟨F, _, hF, _⟩ := h.exists_homotopyEquiv
  ⟨F, hF, fun R => isQuasiEquivalence_cePull hX hY hF R⟩

/-- The case of the paper: `A` is the algebra of the smooth functions on a manifold `M`, and `X` and
`Y` are geometric resolutions of a module of derivations of this algebra. Every `L∞`-morphism from
`X` to `Y` induces a quasi-equivalence on the regular cohesive modules. -/
example {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (𝔣 : Submodule C^∞⟮I, M; ℝ⟯ (Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯))
    {X Y : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯)} (hX : X.IsResolution 𝔣)
    (hY : Y.IsResolution 𝔣) (F : X ⟶ Y) :
    CohesiveModule.IsQuasiEquivalence (cePull F) (cePull_isOver F)
      (fun E : CohesiveModuleOver.{0} Y => IsRegular (fun x : M => ContMDiffMap.evalRingHom x)
        E.toGradedProjective (E.internal (isConnected_ceFunctions Y.str hY.gr_eq_bot)))
      (fun E : CohesiveModuleOver.{0} X => IsRegular (fun x : M => ContMDiffMap.evalRingHom x)
        E.toGradedProjective (E.internal (isConnected_ceFunctions X.str hX.gr_eq_bot))) :=
  (isQuasiEquivalence_of_isResolution hX hY).2 F fun V δ => IsRegular _ V δ

end GlobalResolutions
