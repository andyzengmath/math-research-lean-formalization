module

public import GlobalResolutions.CohesiveBase
public import GlobalResolutions.MCFormValues
public import GlobalResolutions.ScalarFamilyMapGluing
public import HolFol.Forms

/-!
# The commutative dg algebra of smooth forms along a simplex

Let `P` be a subset of a normed space, for example an open subset of some `ℝ^d`. The algebra
`ScalarFamily.Space P p` consists of the differential forms along the simplex `Δ^p` whose
coefficients are functions on `P × Δ^p` which are smooth up to the faces. We write
`Ω(Δ^p; C^∞(P))` for this algebra; it is the algebra of functions on `P × T[1]Δ^p`. For an open set
`P = U` these are the relative forms `Ω^•(U × Δ^p / U)` of Section 9.1 of the paper. The
differential is the de Rham differential in the directions of the simplex, and it vanishes on the
functions which depend only on the parameter in `P`.

The package `HolFol` has its own structure `HolFol.Cdga` for commutative dg algebras, and the
Chevalley–Eilenberg algebra of an `L∞`-algebroid is such a structure. In this file the forms along
the simplex are considered as a commutative dg algebra in this sense, so that homomorphisms from the
Chevalley–Eilenberg algebra to these forms can be studied. We translate the pull-back along the maps
of simplices, the change of the parameters and the gluing on open covers to this language.

We also compare the smooth forms with the polynomial forms `HolFol.formCdga ℝ n` on the simplex. A
polynomial form on `Δ^n` is a smooth form which does not depend on the parameter. This defines a
homomorphism of dg algebras, and it is the only one which maps the barycentric coordinates to
themselves.

The simplex `Δ^n` is realized as the set `ordered n` of the points `x` of `ℝ^n` with
`1 ≥ x_0 ≥ ⋯ ≥ x_{n-1} ≥ 0`. The vertex `i` is the point `vertex i` which begins with `i` ones and
continues with zeros. The barycentric coordinate which belongs to this vertex is the function
`weights x i = x_{i-1} - x_i`, where `x_{-1} = 1` and `x_n = 0`. It is `1` at the vertex `i` and
zero at the other vertices (`weights_vertex`). See also `GlobalResolutions.BarOrderedCoordinates`.

## Main definitions

* `Balanced.Differential.cdga`: a graded commutative algebra with a differential as a commutative dg
  algebra of the package `HolFol`. This is the inverse of the translation in
  `GlobalResolutions.CohesiveBase`.
* `HolFol.CdgaHom.ofScalarMap`: a homomorphism of graded algebras which commutes with the
  differentials as a homomorphism of dg algebras.
* `ScalarFamily.cdga`: the commutative dg algebra of the smooth forms along `Δ^p` with parameters in
  `P`.
* `ScalarFamily.pullbackHom`, `ScalarFamily.changeHom`, `ScalarFamily.restrictHom`: the pull-back
  along a map of simplices, the change of the parameters and the restriction to a smaller set of
  parameters, as homomorphisms of dg algebras.
* `ScalarFamily.polynomialForms`: the polynomial forms on `Δ^n` as smooth forms which do not depend
  on the parameter.

## Main results

* `ScalarFamily.hom_ext_of_cover`, `ScalarFamily.existsUnique_hom_of_cover`: the homomorphisms from
  a fixed dg algebra to the smooth forms form a sheaf with respect to the parameters.
* `ScalarFamily.polynomialForms_unique`: the homomorphism `ScalarFamily.polynomialForms` is
  determined by the values of the coordinate functions.
* `ScalarFamily.pullbackHom_comp_polynomialForms`, `ScalarFamily.changeHom_comp_polynomialForms`: it
  is natural in the simplex and in the parameters.
-/

@[expose] public section

open CategoryTheory HolFol Set
open GlobalResolutions.Kernel.Balanced
open scoped ContDiff

noncomputable section

/-! ### Graded algebras with a differential as commutative dg algebras -/

namespace GlobalResolutions.Kernel.Balanced.Differential

variable {B : Type*} [Ring B] [Algebra ℝ B] {β : RingGrade B}

/-- A graded commutative algebra with a differential as a commutative dg algebra of the package
`HolFol`. The homogeneous parts and the differential are not changed. -/
def cdga (d : Differential β) (hβ : β.GradedComm) : Cdga ℝ B where
  gr := β.grade.part
  gradedAlgebra :=
    { one_mem := β.one_mem
      mul_mem := fun _ _ _ _ ha hb => β.mul_mem ha hb
      toDecomposition := β.grade.decomp }
  d := d.toLinearMap
  comm ha hb := by rw [hβ ha hb, negOnePow_smul_eq_koszul_smul]
  d_mem := d.degree
  d_mul ha b := by rw [d.leibniz ha b, negOnePow_smul_eq_koszul_smul]
  d_d := d.square

/-- The grading of the dg algebra `d.cdga hβ` is the given one. -/
theorem ringGrade_cdga (d : Differential β) (hβ : β.GradedComm) : (d.cdga hβ).ringGrade = β := rfl

/-- The differential of the dg algebra `d.cdga hβ` is the given one. -/
theorem differential_cdga (d : Differential β) (hβ : β.GradedComm) :
    (d.cdga hβ).differential = d := rfl

end GlobalResolutions.Kernel.Balanced.Differential

namespace HolFol.CdgaHom

variable {B B' : Type*} [Ring B] [Algebra ℝ B] [Ring B'] [Algebra ℝ B'] {𝓑 : Cdga ℝ B}
  {𝓑' : Cdga ℝ B'}

/-- A homomorphism of graded algebras which commutes with the differentials as a homomorphism of
commutative dg algebras. The inverse construction is `HolFol.CdgaHom.scalarMap`. -/
def ofScalarMap (Φ : ScalarMap 𝓑.ringGrade 𝓑'.ringGrade)
    (h : Φ.Commutes 𝓑.differential 𝓑'.differential) : CdgaHom 𝓑 𝓑' where
  toAlgHom := Φ.hom
  map_mem := Φ.preserves
  map_d := h

theorem scalarMap_ofScalarMap (Φ : ScalarMap 𝓑.ringGrade 𝓑'.ringGrade)
    (h : Φ.Commutes 𝓑.differential 𝓑'.differential) : (ofScalarMap Φ h).scalarMap = Φ := rfl

theorem ofScalarMap_scalarMap (φ : CdgaHom 𝓑 𝓑') :
    ofScalarMap φ.scalarMap φ.scalarMap_commutes = φ := rfl

end HolFol.CdgaHom

/-! ### The dg algebra of smooth forms -/

namespace GlobalResolutions.Kernel.Bar.ScalarFamily

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {P S : Set E} {Q : Set F} {R : Set H} {p q r : ℕ}

variable (P p) in
/-- **The commutative dg algebra of the smooth forms along the simplex `Δ^p` with parameters in
`P`.** Its elements are the differential forms in the directions of the simplex whose coefficients
are functions on `P × Δ^p` which are smooth up to the faces. The differential is the de Rham
differential along the simplex. -/
def cdga : Cdga ℝ (Space P p) := (dg P p).cdga (gradedComm P p)

theorem cdga_gr (P : Set E) (p : ℕ) : (cdga P p).gr = part P p := rfl

theorem cdga_d (P : Set E) (p : ℕ) : (cdga P p).d = d P p := rfl

theorem cdga_ringGrade (P : Set E) (p : ℕ) : (cdga P p).ringGrade = ringGrade P p := rfl

theorem cdga_differential (P : Set E) (p : ℕ) : (cdga P p).differential = dg P p := rfl

/-- There are no forms of negative degree. -/
theorem isNonneg_cdga (P : Set E) (p : ℕ) : (cdga P p).IsNonneg :=
  fun _ hi => part_outside P p (.inl hi)

/-! ### Maps of simplices and changes of parameters -/

/-- The pull-back of forms along the affine map `Δ^q → Δ^p` which belongs to a monotone map `σ` of
the vertices. -/
def pullbackHom (σ : SimplexMap p q) (P : Set E) : CdgaHom (cdga P p) (cdga P q) :=
  .ofScalarMap (pullback σ P) (pullback_commutes σ P)

theorem pullbackHom_apply (σ : SimplexMap p q) (a : Space P p) :
    (pullbackHom σ P).toAlgHom a = (pullback σ P).hom a := rfl

/-- The pull-back along the identity of the simplex is the identity. -/
theorem pullbackHom_top (P : Set E) (p : ℕ) : pullbackHom (Face.top p) P = .id (cdga P p) :=
  CdgaHom.ext pullback_top

/-- The pull-back along a composition of maps of simplices. -/
theorem pullbackHom_comp (σ : SimplexMap p q) (τ : SimplexMap q r) (P : Set E) :
    pullbackHom (σ.comp τ) P = (pullbackHom τ P).comp (pullbackHom σ P) :=
  CdgaHom.ext (pullback_comp σ τ)

variable {g : F → E} {k : H → F} (hg : SmoothParameter g Q P)

/-- The change of the parameters along a smooth map `g : Q → P`. It sends a form with parameters in
`P` to the form with parameters in `Q` whose value at `y` is the value at `g y`. -/
def changeHom (p : ℕ) : CdgaHom (cdga P p) (cdga Q p) :=
  .ofScalarMap (change hg p) (change_commutes hg p)

theorem changeHom_apply (a : Space P p) :
    (changeHom hg p).toAlgHom a = (change hg p).hom a := rfl

/-- The change of the parameters depends only on the values of `g` on `Q`. -/
theorem changeHom_congr {g' : F → E} (hg' : SmoothParameter g' Q P) (h : EqOn g g' Q) (p : ℕ) :
    changeHom hg p = changeHom hg' p :=
  CdgaHom.ext (change_congr hg hg' h)

/-- The change of the parameters along the identity is the identity. -/
theorem changeHom_id (P : Set E) (p : ℕ) : changeHom (.id P) p = .id (cdga P p) := rfl

/-- The change of the parameters along a composition. -/
theorem changeHom_comp (hk : SmoothParameter k R Q) (p : ℕ) :
    changeHom (hg.comp hk) p = (changeHom hk p).comp (changeHom hg p) := rfl

/-- The change of the parameters commutes with the pull-back along maps of simplices. -/
theorem changeHom_comp_pullbackHom (σ : SimplexMap p q) :
    (changeHom hg q).comp (pullbackHom σ P) = (pullbackHom σ Q).comp (changeHom hg p) :=
  CdgaHom.ext (change_pullback hg σ)

/-- The restriction of forms to a smaller set of parameters. -/
def restrictHom (h : S ⊆ P) (p : ℕ) : CdgaHom (cdga P p) (cdga S p) :=
  changeHom (.restrict h) p

/-- The restriction in two steps is the restriction to the smaller set. -/
theorem restrictHom_comp {T : Set E} (h : S ⊆ P) (k : T ⊆ S) (p : ℕ) :
    (restrictHom k p).comp (restrictHom h p) = restrictHom (k.trans h) p := rfl

/-! ### Gluing of homomorphisms to the smooth forms -/

section Gluing

variable {B : Type*} [Ring B] [Algebra ℝ B] {𝓑 : Cdga ℝ B} {ι : Type*} (W : ι → Set E)
  (ho : ∀ i, IsOpen (W i)) (hc : P ⊆ ⋃ i, W i)

include hc in
/-- A homomorphism from a dg algebra to the smooth forms with parameters in `P` is determined by its
restrictions to the sets `P ∩ W i`, if the sets `W i` cover `P`. -/
theorem hom_ext_of_cover {Φ Ψ : CdgaHom 𝓑 (cdga P p)}
    (h : ∀ i, (restrictHom (inter_subset_left (t := W i)) p).comp Φ =
      (restrictHom (inter_subset_left (t := W i)) p).comp Ψ) : Φ = Ψ :=
  CdgaHom.ext fun b => ext_of_restrict W hc fun i => congrArg (fun φ => φ.toAlgHom b) (h i)

include ho hc in
/-- Let the open sets `W i` cover `P`. Homomorphisms from a dg algebra to the smooth forms with
parameters in the sets `P ∩ W i` which agree on the sets `P ∩ (W i ∩ W j)` are the restrictions of a
unique homomorphism to the smooth forms with parameters in `P`. -/
theorem existsUnique_hom_of_cover (Φ : ∀ i, CdgaHom 𝓑 (cdga (P ∩ W i) p))
    (he : ∀ i j,
      (restrictHom (inter_subset_inter_right P (inter_subset_left (t := W j))) p).comp (Φ i) =
        (restrictHom (inter_subset_inter_right P (inter_subset_right (s := W i))) p).comp (Φ j)) :
    ∃! Ψ : CdgaHom 𝓑 (cdga P p),
      ∀ i, (restrictHom (inter_subset_left (t := W i)) p).comp Ψ = Φ i := by
  obtain ⟨Ψ, ⟨hd, hΨ⟩, -⟩ := scalarMap_gluing_commutes P W ho hc (fun i => (Φ i).scalarMap)
    (fun i j x hx hi hj b => congrArg
      (fun φ => atParam (P := P ∩ (W i ∩ W j)) ⟨x, hx, hi, hj⟩ p (φ.toAlgHom b)) (he i j))
    𝓑.differential fun i => (Φ i).scalarMap_commutes
  have h (i) : (restrictHom (inter_subset_left (t := W i)) p).comp (.ofScalarMap Ψ hd) = Φ i :=
    CdgaHom.ext fun b => congrArg (fun φ => φ.hom b) (hΨ i)
  exact ⟨.ofScalarMap Ψ hd, h, fun Ψ' h' => hom_ext_of_cover W hc fun i => (h' i).trans (h i).symm⟩

end Gluing

end GlobalResolutions.Kernel.Bar.ScalarFamily

/-! ### Polynomial forms as smooth forms -/

namespace GlobalResolutions.Kernel.Bar

variable {p q : ℕ}

/-- The barycentric coordinates are smooth functions. -/
theorem contDiff_weights (i : Fin (p + 1)) : ContDiff ℝ ∞ fun t : Times p => weights t i := by
  have h (k : Fin (p + 2)) : ContDiff ℝ ∞ fun t : Times p => Face.pad t k := by
    cases k using Fin.cases with
    | zero => simpa only [Face.pad, Fin.cons_zero] using contDiff_const
    | succ k =>
      cases k using Fin.lastCases with
      | last => simpa only [Face.pad, Fin.cons_succ, Fin.snoc_last] using contDiff_const
      | cast k =>
        simpa only [Face.pad, Fin.cons_succ, Fin.snoc_castSucc] using
          contDiff_apply ℝ (fun _ : Fin p => ℝ) k
  exact (h _).sub (h _)

/-- The barycentric coordinates of the vertex `i`: the coordinate with the index `i` is `1`, and the
other coordinates are zero. -/
theorem weights_vertex (i : Fin (p + 1)) : weights (vertex i) = Pi.single i 1 := by
  have h : vertex i = ofWeights (Pi.single i 1) := by
    rw [ofWeights, Fintype.sum_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, zero_smul],
      Pi.single_eq_same, one_smul]
  rw [h, weights_ofWeights _ (by simp)]

/-- The affine map which belongs to a monotone map `σ` of the vertices in barycentric coordinates:
the coordinate `j` of the image is the sum of the coordinates `i` with `σ i = j`. -/
theorem SimplexMap.weights_map (σ : SimplexMap p q) (t : Times q) (j : Fin (p + 1)) :
    weights (σ.map t) j = ∑ i with σ i = j, weights t i := by
  have h := σ.ofWeights_baryLinear (weights t)
  rw [ofWeights_weights, sum_weights, one_smul, ← SimplexMap.map] at h
  rw [← h, weights_ofWeights]
  · exact Integration.baryLinear_apply _ _ _
  · simp only [Integration.baryLinear_apply]
    exact (Finset.sum_fiberwise _ _ _).trans (sum_weights t)

namespace ScalarFamily

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {P : Set E} {Q : Set F} {n : ℕ}

/-- The barycentric coordinate `t_i` of the simplex `Δ^n`, as a function on `P × Δ^n` which does not
depend on the parameter. -/
def coordinate (P : Set E) (n : ℕ) (i : Fin (n + 1)) : Space P n :=
  ofFunction (u := fun z => weights z.2 i)
    (.of_contDiff (mapsTo_univ _ _) ((contDiff_weights i).comp contDiff_snd))

theorem coordinate_mem (P : Set E) (n : ℕ) (i : Fin (n + 1)) : coordinate P n i ∈ part P n 0 :=
  ofFunction_mem _

theorem point_coordinate (i : Fin (n + 1)) (x : P) (t : ordered n) :
    (point x t).hom (coordinate P n i) = weights t.val i := rfl

/-- The sum of the barycentric coordinates is `1`. -/
theorem sum_coordinate (P : Set E) (n : ℕ) : ∑ i, coordinate P n i = 1 := by
  refine ext_zero (sum_mem fun i _ => coordinate_mem P n i) (ringGrade P n).one_mem fun x t => ?_
  rw [map_sum, map_one]
  exact sum_weights t.val

/-- **The polynomial forms on the simplex `Δ^n` as smooth forms with parameters in `P`.** This is
the homomorphism of dg algebras which sends a polynomial form to the same form, constant in the
parameter. It is determined by the images of the barycentric coordinates, see
`ScalarFamily.polynomialForms_coordForm` and `ScalarFamily.polynomialForms_unique`. -/
def polynomialForms (P : Set E) (n : ℕ) : CdgaHom (formCdga ℝ n) (cdga P n) :=
  (existsUnique_formHom (cdga P n) (coordinate P n) (coordinate_mem P n)
    (sum_coordinate P n)).choose

/-- The barycentric coordinate `t_i` in the polynomial forms is sent to the barycentric coordinate
in the smooth forms. -/
theorem polynomialForms_coordForm (P : Set E) (n : ℕ) (i : Fin (n + 1)) :
    (polynomialForms P n).toAlgHom (coordForm ℝ n i) = coordinate P n i :=
  (existsUnique_formHom (cdga P n) (coordinate P n) (coordinate_mem P n)
    (sum_coordinate P n)).choose_spec.1 i

/-- The barycentric coordinate `t_i`, considered as a smooth form with parameters in `P`, is the
function whose value at `(x, t)` is the barycentric coordinate `i` of `t`. -/
theorem point_polynomialForms (i : Fin (n + 1)) (x : P) (t : ordered n) :
    (point x t).hom ((polynomialForms P n).toAlgHom (coordForm ℝ n i)) = weights t.val i := by
  rw [polynomialForms_coordForm, point_coordinate]

/-- A homomorphism of dg algebras from the polynomial forms on `Δ^n` to the smooth forms with
parameters in `P` is `ScalarFamily.polynomialForms` if it sends each barycentric coordinate `t_i` to
the function `(x, t) ↦ t_i`. -/
theorem polynomialForms_unique {φ : CdgaHom (formCdga ℝ n) (cdga P n)}
    (h : ∀ (i : Fin (n + 1)) (x : P) (t : ordered n),
      (point x t).hom (φ.toAlgHom (coordForm ℝ n i)) = weights t.val i) :
    φ = polynomialForms P n :=
  formHom_ext ℝ fun i => ext_zero (φ.map_mem (coordForm_mem ℝ n i))
    ((polynomialForms P n).map_mem (coordForm_mem ℝ n i)) fun x t =>
      (h i x t).trans (point_polynomialForms i x t).symm

/-- **Naturality in the simplex.** For a morphism `θ : a ⟶ b` of the simplex category, the pull-back
of polynomial forms along `θ` corresponds to the pull-back of smooth forms along the affine map of
simplices which belongs to `θ`. -/
theorem pullbackHom_comp_polynomialForms (P : Set E) {a b : SimplexCategory} (θ : a ⟶ b) :
    (pullbackHom (SSet.stdSimplex.objEquiv.symm θ) P).comp (polynomialForms P b.len) =
      (polynomialForms P a.len).comp (formPullback ℝ θ) := by
  refine formHom_ext ℝ fun i => ?_
  change (pullback (SSet.stdSimplex.objEquiv.symm θ) P).hom
    ((polynomialForms P b.len).toAlgHom (coordForm ℝ b.len i)) =
      (polynomialForms P a.len).toAlgHom ((formMap ℝ θ.toOrderHom).toAlgHom (coordForm ℝ b.len i))
  rw [formMap_coordForm, map_sum, polynomialForms_coordForm]
  simp only [polynomialForms_coordForm]
  refine ext_zero ((pullback _ P).preserves (coordinate_mem P b.len i))
    (sum_mem fun j _ => coordinate_mem P a.len j) fun x t => ?_
  rw [point_pullback, map_sum]
  exact SimplexMap.weights_map (SSet.stdSimplex.objEquiv.symm θ) t.val i

/-- **Naturality in the parameters.** The change of the parameters along a smooth map `g : Q → P`
sends a polynomial form, considered as a smooth form with parameters in `P`, to the same polynomial
form with parameters in `Q`. -/
theorem changeHom_comp_polynomialForms {g : F → E} (hg : SmoothParameter g Q P) (n : ℕ) :
    (changeHom hg n).comp (polynomialForms P n) = polynomialForms Q n :=
  polynomialForms_unique fun i y t => (point_change hg y t _).trans (point_polynomialForms i _ t)

end ScalarFamily

end GlobalResolutions.Kernel.Bar
