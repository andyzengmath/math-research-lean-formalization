module

public import Resolution.Higher.EulerDerivation
public import Resolution.Higher.EulerSections
public import Resolution.Higher.SmoothComparison

/-!
# The total Euler field over the smooth functions on a tube

Let `K` be a graded complex on a tube with the terms `F₀, F₁, F₂, …`, and let `U` be an open set of
the tube. The functions with smooth coefficients on the graded bundle over `U` with the sections
`F₁, F₂, …` are the multilinear cochains with values in the smooth functions on `U`. Let `ξ^a` be
the coordinates of the fibres that are dual to the frame, and let `w_a` be the weights of the frame.
The total Euler field of Section 8 of the paper is

`Ẽ = ∑ y_j ∂_{y_j} - ∑ w_a ξ^a ∂_{ξ^a}`

(`GradedComplex.totalEulerFieldOn`, `GradedComplex.totalEulerFieldOn_nary`). Let `U` contain the
zero section and the segments that join its points to the zero section. An example is the product of
the base with a ball.

* `GradedComplex.mem_weightPartOn_iff_eulerOn`: the sections of weight `d` are the eigenvectors of
  the action of the Euler field on the sections for the eigenvalue `d`.
* `GradedComplex.hasWeight_on_iff_totalEulerFieldOn`: an operation with smooth coefficients has the
  weight `v` if and only if the commutator of `Ẽ` with its vector field is `v` times this vector
  field.
* `GradedComplex.hasWeight_on_iff_commute`: all brackets of a structure of an `L∞`-algebroid with
  smooth coefficients have weight zero if and only if `[Ẽ, Q] = 0`, where `Q` is the homological
  vector field of the structure.
* `GradedComplex.isWeightZeroOn_iff_totalEulerFieldOn`: an `L∞`-morphism has weight zero if and only
  if the pullback of functions along the morphism intertwines the total Euler fields.

In these cases the coefficients of the operations are polynomials in the normal variables, because a
smooth function `f` on `U` with `∑ y_j ∂_{y_j} f = d f` is a homogeneous polynomial
(`eulerDerivation_eq_smul_iff`). For functions with polynomial coefficients the statements hold
without the conditions on `U`, see `Resolution/Higher/EulerField.lean`.
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym TopologicalSpace

namespace Resolution

namespace GradedComplex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c e : ℕ}
  {U : Opens (E × Coord c)}

/-- The action of the Euler field on the sections of the terms of `K` over `U`. It acts on the
coefficients by `∑ y_j ∂_{y_j}`, and it multiplies the elements of the frame by their weights. -/
abbrev eulerOn (hU : ∀ x ∈ U, x.1 ∈ V) (K : GradedComplex V c) :
    (K.freeOn hU).Total →ₗ[ℝ] (K.freeOn hU).Total :=
  (K.freeOn hU).eulerSections (eulerDerivation U) K.weight

/-- **The total Euler field** `Ẽ = ∑ y_j ∂_{y_j} - ∑ w_a ξ^a ∂_{ξ^a}` of Section 8 of the paper. It
acts on the functions with smooth coefficients of the graded bundle over `U`, the multilinear
cochains with values in the smooth functions on `U`; the operator is defined on all linear maps.
Here `ξ^a` are the coordinates of the fibres that are dual to the frame, and `w_a` are the weights
of the frame (`GradedComplex.totalEulerFieldOn_nary`). -/
abbrev totalEulerFieldOn (hU : ∀ x ∈ U, x.1 ∈ V) (K : GradedComplex V c) :
    (GSym ((K.freeOn hU).gradedModule ℝ).gr →ₗ[ℝ] smoothOn U) →ₗ[ℝ]
      GSym ((K.freeOn hU).gradedModule ℝ).gr →ₗ[ℝ] smoothOn U :=
  (K.freeOn hU).eulerField (eulerDerivation U) K.weight

variable {hU : ∀ x ∈ U, x.1 ∈ V} {K K' : GradedComplex V c}

/-- **The total Euler field in coordinates**, the formula `Ẽ = ∑ y_j ∂_{y_j} - ∑ w_a ξ^a ∂_{ξ^a}` of
Section 8 of the paper. A multilinear function `φ` is a sum of terms `f ξ^{b₁} ⋯ ξ^{bₙ}`, where the
smooth coefficients `f` are given by its values on the elements of the frame. The coefficients of
`Ẽ φ` are `∑ y_j ∂_{y_j} f - (w_{b₁} + ⋯ + w_{bₙ}) f`. -/
theorem totalEulerFieldOn_nary (φ : GSym ((K.freeOn hU).gradedModule ℝ).gr →ₗ[ℝ] smoothOn U) {n : ℕ}
    (x : Fin n → Σ i, Fin (K.rank (i + 1))) :
    nary ((K.freeOn hU).gradedModule ℝ).gr (K.totalEulerFieldOn hU φ)
        (fun j ↦ (K.freeOn hU).frameElement (x j)) =
      ∑ j, toSmooth hU (MvPolynomial.X j) * directional U (0, Pi.single j 1)
          (nary ((K.freeOn hU).gradedModule ℝ).gr φ fun j ↦ (K.freeOn hU).frameElement (x j)) -
        (∑ j, K.weight ((x j).1 + 1) (x j).2) •
          nary ((K.freeOn hU).gradedModule ℝ).gr φ fun j ↦ (K.freeOn hU).frameElement (x j) := by
  rw [← eulerDerivation_eq_sum]
  exact (K.freeOn hU).eulerField_nary (D := eulerDerivation U) (w := K.weight) φ x

section Weights

variable [FiniteDimensional ℝ E] (zero : ∀ s ∈ V, (s, (0 : Coord c)) ∈ U)
  (star : ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1, (x.1, t • x.2) ∈ U)

include zero star in
/-- **The weight of a section as an eigenvalue.** Let `U` contain the zero section and the segments
that join its points to the zero section. A section over `U` with smooth coefficients has the weight
`d` if and only if it is an eigenvector of the action of the Euler field for the eigenvalue `d`. In
particular the coefficients of the eigenvectors are polynomials in the normal variables. -/
theorem mem_weightPartOn_iff_eulerOn {d : ℤ} {x : (K.freeOn hU).Total} :
    x ∈ K.weightPartOn hU d ↔ K.eulerOn hU x = d • x :=
  (mem_weightPartOn hU).trans <| (forall_congr' fun _ ↦ forall_congr' fun _ ↦
    (eulerDerivation_eq_smul_iff hU zero star).symm).trans
      (FreeComplex.mem_eulerPart_iff (F := K.freeOn hU) (D := eulerDerivation U)
        (w := K.weight)).symm

include zero star in
/-- The sections of given weight are the eigenvectors of the action of the Euler field. -/
private theorem weightPartOn_eq_eulerPart (K : GradedComplex V c) :
    K.weightPartOn hU = (K.freeOn hU).eulerPart (eulerDerivation U) K.weight :=
  funext fun _ ↦ Submodule.ext fun _ ↦ mem_weightPartOn_iff_eulerOn zero star

include zero star in
/-- **The weight of an operation as an eigenvalue.** Let `U` contain the zero section and the
segments that join its points to the zero section. A multilinear operation `f` with smooth
coefficients on `U` has the weight `v` if and only if `θ ∘ f - f ∘ θ = v f`, where `θ` is the action
of the Euler field on the sections and on the words in the sections. -/
theorem hasWeight_on_iff_eulerOn {m v : ℤ}
    {f : GSym ((K.freeOn hU).gradedModule ℝ).gr →ₗ[ℝ] (K'.freeOn hU).Total}
    (hf : IsLin ((K.freeOn hU).gradedModule ℝ) m f) :
    HasWeight ((K.freeOn hU).gradedModule ℝ).gr (K.weightPartOn hU) (K'.weightPartOn hU) v f ↔
      K'.eulerOn hU ∘ₗ f - f ∘ₗ der (K.eulerOn hU) = v • f := by
  rw [weightPartOn_eq_eulerPart zero star, weightPartOn_eq_eulerPart zero star]
  exact FreeComplex.hasWeight_iff_eulerSections (F := K.freeOn hU) (F' := K'.freeOn hU)
    (D := eulerDerivation U) (w := K.weight) (w' := K'.weight) hf

include zero star in
/-- **Weights of operations and the total Euler field.** Let `U` contain the zero section and the
segments that join its points to the zero section. Composition with the coderivation of an operation
`f` with smooth coefficients is, up to a sign, the vertical vector field with the components `f` on
the graded bundle. The operation has the weight `v` if and only if the commutator of the total Euler
field with this vector field is `v` times the vector field. In this case the coefficients of `f` are
polynomials in the normal variables. -/
theorem hasWeight_on_iff_totalEulerFieldOn {m v : ℤ}
    {f : GSym ((K.freeOn hU).gradedModule ℝ).gr →ₗ[ℝ] (K.freeOn hU).Total}
    (hf : IsHomog (gr ((K.freeOn hU).gradedModule ℝ).gr) ((K.freeOn hU).gradedModule ℝ).gr m f)
    (hf' : IsLin ((K.freeOn hU).gradedModule ℝ) m f) :
    HasWeight ((K.freeOn hU).gradedModule ℝ).gr (K.weightPartOn hU) (K.weightPartOn hU) v f ↔
      ∀ (n : ℤ) (φ : GSym ((K.freeOn hU).gradedModule ℝ).gr →ₗ[ℝ] smoothOn U),
        IsHomog (gr ((K.freeOn hU).gradedModule ℝ).gr) (Cdga.ofComm ℝ (smoothOn U)).gr n φ →
        IsLin ((K.freeOn hU).gradedModule ℝ) n φ →
        K.totalEulerFieldOn hU (φ ∘ₗ GSym.coder f) - K.totalEulerFieldOn hU φ ∘ₗ GSym.coder f =
          v • (φ ∘ₗ GSym.coder f) := by
  rw [weightPartOn_eq_eulerPart zero star]
  exact FreeComplex.hasWeight_iff_eulerField_comp_coder (F := K.freeOn hU)
    (D := eulerDerivation U) (w := K.weight) hf hf'

variable {β : Module.Basis (Fin e) ℝ E} {e₀ : Fin (e + c) ≃ Fin (K.rank 0)}
  {T : LInfAlgebroid ((K.freeOn hU).gradedModule ℝ)}
  {T' : LInfAlgebroid ((K'.freeOn hU).gradedModule ℝ)}

include zero star in
/-- **A structure with smooth coefficients has weight zero if and only if `[Ẽ, Q] = 0`.** Let `U`
contain the zero section and the segments that join its points to the zero section. Let the frame of
the term `F₀` of the graded complex `K` be identified with the constant frame of the vector fields
on the tube, with its weights. Let `T` be a structure of an `L∞`-algebroid on the terms `F₁, F₂, …`
of `K` over the smooth functions on `U` with the differential and the anchor of `K`. All brackets of
`T` have weight zero if and only if the total Euler field commutes with the homological vector field
of `T`, which is the Chevalley–Eilenberg differential of the functions on the graded bundle. In this
case the coefficients of the brackets are polynomials in the normal variables. -/
theorem hasWeight_on_iff_commute (weight : ∀ a, K.weight 0 (e₀ a) = frameWeight e c a)
    (hT : (K.freeOn hU).IsAlgebroid (smoothFrame β U ∘ e₀.symm) T) :
    HasWeight ((K.freeOn hU).gradedModule ℝ).gr (K.weightPartOn hU) (K.weightPartOn hU) 0 T.q ↔
      ∀ (n : ℤ) (φ : GSym ((K.freeOn hU).gradedModule ℝ).gr →ₗ[ℝ] smoothOn U),
        IsHomog (gr ((K.freeOn hU).gradedModule ℝ).gr) (Cdga.ofComm ℝ (smoothOn U)).gr n φ →
        IsLin ((K.freeOn hU).gradedModule ℝ) n φ →
        K.totalEulerFieldOn hU (T.ceD n φ) = T.ceD n (K.totalEulerFieldOn hU φ) := by
  rw [weightPartOn_eq_eulerPart zero star]
  refine hT.hasWeight_iff_eulerField_ceD (F := K.freeOn hU) (D := eulerDerivation U)
    (w := K.weight) (fun a b ↦ ?_) fun a f ↦ ?_
  · exact eulerDerivation_toSmooth_of_mem hU fun l hl ↦ K.homogeneous 0 a b l hl
  · have hw : frameWeight e c (e₀.symm a) = K.weight 0 a :=
      (weight _).symm.trans (congrArg (K.weight 0) (e₀.apply_symm_apply a))
    exact hw ▸ eulerDerivation_smoothFrame hU β (e₀.symm a) f

include zero star in
/-- **Comparison morphisms of weight zero and the total Euler fields.** Let `U` contain the zero
section and the segments that join its points to the zero section. An `L∞`-morphism between
structures on two graded complexes over the smooth functions on `U` has weight zero if and only if
the pullback of functions along the morphism intertwines the total Euler fields of the two graded
bundles. -/
theorem isWeightZeroOn_iff_totalEulerFieldOn
    (Φ : LInfHom T.toPreLInfAlgebroid T'.toPreLInfAlgebroid) :
    IsWeightZeroOn hU Φ ↔
      ∀ (n : ℤ) (φ : GSym ((K'.freeOn hU).gradedModule ℝ).gr →ₗ[ℝ] smoothOn U),
        IsHomog (gr ((K'.freeOn hU).gradedModule ℝ).gr) (Cdga.ofComm ℝ (smoothOn U)).gr n φ →
        IsLin ((K'.freeOn hU).gradedModule ℝ) n φ →
        K.totalEulerFieldOn hU (φ ∘ₗ GSym.expo Φ.F) =
          K'.totalEulerFieldOn hU φ ∘ₗ GSym.expo Φ.F := by
  rw [IsWeightZeroOn, weightPartOn_eq_eulerPart zero star, weightPartOn_eq_eulerPart zero star]
  exact FreeComplex.hasWeight_zero_iff_eulerField_comp_expo (F := K.freeOn hU)
    (F' := K'.freeOn hU) (D := eulerDerivation U) (w := K.weight) (w' := K'.weight) Φ

end Weights

end GradedComplex

end Resolution
