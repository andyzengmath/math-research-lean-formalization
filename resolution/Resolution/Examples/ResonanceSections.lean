module

public import Resolution.Examples.ResonanceAlgebroid
public import Resolution.Higher.Frame
public import Resolution.Quadratic.Universal
import Resolution.Higher.Gluing

/-!
# The resonance example over an open set

The formulas of Example 3.6 also define a strict dg Lie algebroid over the smooth functions on an
open subset `U` of the tube, for example on the whole tube. Its differential and its bracket have
weight zero, and it is a resolution of the module of the vector fields on `U` whose germs belong to
the foliation of the example. So it is a universal `L∞`-algebroid of this module. The same holds
over the smooth germs at a point.
-/

@[expose] public section

noncomputable section

open Filter HolFol MvPolynomial Topology TopologicalSpace VectorField
open scoped ContDiff

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℕ}

/-! ### The dg Lie algebroid over an open set -/

/-- A normal coordinate as a smooth function on an open set of the tube. -/
def coordinateOn (U : Opens (E × Coord c)) (i : Fin c) : smoothOn U :=
  ⟨fun x ↦ x.1.2 i, fun x ↦ x.2 i, (contDiff_pi.mp contDiff_snd i).contDiffOn, fun _ ↦ rfl⟩

/-- The derivative of a coordinate along a field is the component of the field. -/
theorem alongFieldOn_coordinateOn {U : Opens (E × Coord c)} {Y : E × Coord c → E × Coord c}
    (hY : ContDiffOn ℝ ∞ Y U) {i : Fin c} {f : smoothOn U} (h : ∀ x : U, (Y x).2 i = f.1 x) :
    alongFieldOn hY (coordinateOn U i) = f :=
  Subtype.ext <| funext fun x ↦ (alongFieldOn_apply hY (g := fun z ↦ z.2 i) (fun _ ↦ rfl) x).trans
    ((fderiv_coordinate i x (Y x)).trans (h x))

/-- The fields `Y₁`, `Y₂` and `Y₃` are smooth. -/
theorem contDiff_resonanceField (i : Fin 3) :
    ContDiff ℝ ∞ (resonanceField i : E × Coord 4 → E × Coord 4) :=
  contDiff_iff_contDiffAt.mpr fun p ↦ (smoothNear_resonanceField i p).contDiffAt

/-- The values of the first rotation on the coordinates. -/
private theorem first_coordinateOn (U : Opens (E × Coord 4)) (j : Fin 4) :
    alongFieldOn (Y := firstRotation) contDiff_firstRotation.contDiffOn (coordinateOn U j) =
      ![-coordinateOn U 1, coordinateOn U 0, 0, 0] j :=
  alongFieldOn_coordinateOn _ fun _ ↦ by fin_cases j <;> rfl

/-- The values of the second rotation on the coordinates. -/
private theorem second_coordinateOn (U : Opens (E × Coord 4)) (j : Fin 4) :
    alongFieldOn (Y := secondRotation) contDiff_secondRotation.contDiffOn (coordinateOn U j) =
      ![0, 0, -coordinateOn U 3, coordinateOn U 2] j :=
  alongFieldOn_coordinateOn _ fun _ ↦ by fin_cases j <;> rfl

/-- The ring of smooth functions on an open set with the coordinates `x`, `y` and the two
rotations. -/
def resonanceDataOn (U : Opens (E × Coord 4)) : ResonanceData ℝ (smoothOn U) where
  x := coordinateOn U 0
  y := coordinateOn U 1
  rotation := alongFieldOn (Y := firstRotation) contDiff_firstRotation.contDiffOn
  transverse := alongFieldOn (Y := secondRotation) contDiff_secondRotation.contDiffOn
  comm := by exact alongFieldOn_comm _ _ fun x ↦ lieBracket_rotations x.1
  rotation_x := by exact first_coordinateOn U 0
  rotation_y := by exact first_coordinateOn U 1
  transverse_x := by exact second_coordinateOn U 0
  transverse_y := by exact second_coordinateOn U 1

/-- The derivations `x Z₁`, `y Z₁` and `(x² + y²) Z₂` are the derivations along the fields of the
example. -/
theorem resonanceDataOn_field (U : Opens (E × Coord 4)) (i : Fin 3) :
    (resonanceDataOn U).field i = alongFieldOn (contDiff_resonanceField i).contDiffOn := by
  fin_cases i <;> exact (alongFieldOn_smul _ _ fun _ ↦ rfl).symm

/-- The dg Lie algebroid of the data on an open set is the only one with the conditions of
Example 3.6. -/
theorem isResonanceModel_section_iff {U : Opens (E × Coord 4)}
    {A : StrictDGLieAlgebroid ℝ (smoothOn U) ((Fin 3 → smoothOn U) × smoothOn U)} :
    IsResonanceModel (coordinateOn U 0) (coordinateOn U 1)
      (fun i ↦ alongFieldOn (contDiff_resonanceField i).contDiffOn) A ↔
        A = (resonanceDataOn U).algebroid := by
  rw [← (resonanceDataOn U).isResonanceModel_iff (isUnit_two_of_real _),
    funext (resonanceDataOn_field U)]
  rfl

/-- **The dg Lie algebroid of the example over an open set** (Example 3.6). Over the smooth
functions on an open subset `U` of the tube, for example on the whole tube, there is exactly one
strict dg Lie algebroid with the module `𝓐³ ⊕ 𝓐 ε` in the degrees `0` and `-1` in which `eᵢ` is
mapped to `Yᵢ` by the anchor, `d ε = -y e₁ + x e₂`, `[e₁, e₂] = x e₁ + y e₂` and
`[eᵢ, e₃] = [eᵢ, ε] = 0`. -/
theorem existsUnique_resonance_algebroidOn (U : Opens (E × Coord 4)) :
    ∃! A : StrictDGLieAlgebroid ℝ (smoothOn U) ((Fin 3 → smoothOn U) × smoothOn U),
      IsResonanceModel (coordinateOn U 0) (coordinateOn U 1)
        (fun i ↦ alongFieldOn (contDiff_resonanceField i).contDiffOn) A :=
  ⟨_, isResonanceModel_section_iff.mpr rfl, fun _ ↦ isResonanceModel_section_iff.mp⟩

/-- **The differential and the bracket have weight zero** (Example 3.6, over an open set), if the
members `e₁`, `e₂`, `e₃` and `ε` of the frame have the weights `1`, `1`, `2` and `2`: the operator
of the weights (`ResonanceData.weightOperator`) commutes with the differential and is a derivation
of the bracket. -/
theorem resonanceDataOn_weight (U : Opens (E × Coord 4)) :
    let A := (resonanceDataOn U).algebroid
    let D := alongFieldOn (U := U) (Y := euler) contDiff_euler.contDiffOn
    let W := ResonanceData.weightOperator D
    (∀ a, W (A.d a) = A.d (W a)) ∧
      (∀ a b, W (A.bracket a b) = A.bracket (W a) b + A.bracket a (W b)) ∧
        ∀ a, A.anchor (W a) = ⁅D, A.anchor a⁆ :=
  (resonanceDataOn U).weightOperator_derivation (alongFieldOn_coordinateOn _ fun _ ↦ rfl)
    (alongFieldOn_coordinateOn _ fun _ ↦ rfl)
    (alongFieldOn_comm _ _ fun x ↦ (lieBracket_euler_rotations x.1).1)
    (alongFieldOn_comm _ _ fun x ↦ (lieBracket_euler_rotations x.1).2)

/-! ### Exactness and universality -/

/-- **The dg Lie algebroid over an open set is a resolution** of the image of its anchor: the
elements of degree zero with zero anchor are boundaries, and the differential is injective in degree
`-1`. -/
theorem resonanceDataOn_exact [FiniteDimensional ℝ E] (U : Opens (E × Coord 4)) :
    let A := (resonanceDataOn U).algebroid
    (∀ a ∈ A.part 0, A.anchor a = 0 → ∃ b ∈ A.part 1, A.d b = a) ∧
      ∀ a ∈ A.part 1, A.d a = 0 → a = 0 := by
  have hU : ∀ x ∈ U, x.1 ∈ (⊤ : Opens E) := fun _ _ ↦ trivial
  let φ : Poly (⊤ : Opens E) 4 →+* smoothOn U := toSmooth hU
  have coordinate (i : Fin 4) : φ (X i) = coordinateOn U i :=
    Subtype.ext <| funext fun x ↦ value_X i (hU x x.2)
  -- the matrices of the resolution are exact over the smooth functions on `U`
  have exact (i : ℕ) := (resonanceComplex (⊤ : Opens E)).exact_toSmooth hU
    (fun x ↦ resonance_smoothExact _ _) i
  refine (resonanceDataOn U).exact_of_matrix φ (coordinate 0) (coordinate 1) (fun j ↦ ?_)
    (fun j ↦ ?_) ((exact_zero_columns_iff _).mp (exact 1)) (exact 0)
  · simp only [coordinate]
    exact first_coordinateOn U j
  · simp only [coordinate]
    exact second_coordinateOn U j

/-- The image of the anchor of the dg Lie algebroid at a point consists of the derivations along the
vector fields of the foliation. -/
theorem mem_range_resonanceData_anchor {p : E × Coord 4}
    {D : Derivation ℝ (SmoothGerm p) (SmoothGerm p)} :
    D ∈ LinearMap.range (resonanceData p).algebroid.anchor ↔
      ∃ (Y : E × Coord 4 → E × Coord 4) (hY : SmoothNear Y p),
        (Y : Germ (𝓝 p) (E × Coord 4)) ∈ generated resonanceField p ∧ alongField hY = D := by
  rw [ResonanceData.range_anchor, funext (resonanceData_field p)]
  exact mem_span_alongField_iff _

/-- The image of the anchor of the dg Lie algebroid over an open set `U` consists of the derivations
along the smooth vector fields on `U` whose germs belong to the foliation. -/
theorem mem_range_resonanceDataOn_anchor [FiniteDimensional ℝ E] {U : Opens (E × Coord 4)}
    {D : Derivation ℝ (smoothOn U) (smoothOn U)} :
    D ∈ LinearMap.range (resonanceDataOn U).algebroid.anchor ↔
      ∃ (Y : E × Coord 4 → E × Coord 4) (hY : ContDiffOn ℝ ∞ Y U),
        (∀ x : U, (Y : Germ (𝓝 (x : E × Coord 4)) (E × Coord 4)) ∈ generated resonanceField x) ∧
          alongFieldOn hY = D := by
  rw [ResonanceData.range_anchor, funext (resonanceDataOn_field U)]
  exact mem_span_alongFieldOn_iff _

/-- If the differential is injective in degree `-1`, then all cycles of negative degree are
boundaries, because the terms of degree less than `-1` are zero. -/
private theorem exact_of_injective_d {R : Type} [CommRing R] [Algebra ℝ R] {A : ResonanceData ℝ R}
    (exact : (∀ a ∈ A.algebroid.part 0, A.algebroid.anchor a = 0 →
      ∃ b ∈ A.algebroid.part 1, A.algebroid.d b = a) ∧
        ∀ a ∈ A.algebroid.part 1, A.algebroid.d a = 0 → a = 0) :
    (∀ a ∈ A.algebroid.part 0, A.algebroid.anchor a = 0 →
      ∃ b ∈ A.algebroid.part 1, A.algebroid.d b = a) ∧
        ∀ i, ∀ a ∈ A.algebroid.part (i + 1), A.algebroid.d a = 0 →
          ∃ b ∈ A.algebroid.part (i + 2), A.algebroid.d b = a :=
  ⟨exact.1, fun i a ha da ↦ ⟨0, zero_mem _, by
    rw [map_zero]
    cases i with
    | zero => exact (exact.2 a ha da).symm
    | succ i => exact (show a = 0 from ha).symm⟩⟩

/-- **The dg Lie algebroid of the example at a point is universal.** Let `A` be the dg Lie algebroid
of Example 3.6 over the smooth germs at a point of the tube, and let `ℓ` be the `L∞`-algebroid that
`A` defines after the shift by one (`HolFol.DGLieAlgebroid.exists_isShift`). Let `𝓕` be the image of
the anchor of `A`; it consists of the derivations along the fields of the foliation
(`mem_range_resonanceData_anchor`). Then:

* `ℓ` is a geometric resolution of `𝓕`: an `L∞`-algebroid on graded projective modules in negative
  degrees for which the complex with the anchor as augmentation is exact.
* Let `X` be an `L∞`-algebroid over the smooth germs on graded projective modules in negative
  degrees, of any rank and of any length, whose anchor takes values in the foliation. Then there is
  an `L∞`-morphism from `X` to `ℓ`. The simplicial set of these morphisms (`HolFol.mapSSet`), whose
  `m`-simplices have coefficients in the polynomial forms on the `m`-simplex, is a contractible Kan
  complex. In particular any two `L∞`-morphisms from `X` to `ℓ` are homotopic. -/
theorem resonanceData_universal [FiniteDimensional ℝ E] {p : E × Coord 4}
    {ℓ : LInfAlgebroid (resonanceData p).algebroid.dgModule.shift.toGrModule}
    (hℓ : (resonanceData p).algebroid.toDGLie.IsShift ℓ) :
    LInfAlgebroidCat.IsResolution
        ⟨_, (resonanceData p).algebroid.dgModule.shift, ℓ, hℓ.q_eq_d⟩
        (LinearMap.range (resonanceData p).algebroid.anchor) ∧
      ∀ (X : LInfAlgebroidCat (Cdga.ofComm ℝ (SmoothGerm p)))
        [Module.Projective (SmoothGerm p) X.carrier], (∀ i, 0 ≤ i → X.dg.gr i = ⊥) →
        (∀ a, ∃ (Y : E × Coord 4 → E × Coord 4) (hY : SmoothNear Y p),
          (Y : Germ (𝓝 p) (E × Coord 4)) ∈ generated resonanceField p ∧
            X.str.anchor a = alongField hY) →
        Nonempty (LInfHom X.str.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid) ∧
          IsContractibleKan (mapSSet X.str_ι hℓ.q_eq_d) := by
  obtain ⟨r, h⟩ :=
    StrictDGLieAlgebroid.universal _ (exact_of_injective_d (resonanceData_exact p)) hℓ
  refine ⟨r, fun X _ neg mem ↦ h X neg fun a ↦ ?_⟩
  obtain ⟨Y, hY, mem, eq⟩ := mem a
  exact mem_range_resonanceData_anchor.mpr ⟨Y, hY, mem, eq.symm⟩

/-- **The dg Lie algebroid of the example over an open set is universal.** Let `A` be the dg Lie
algebroid of Example 3.6 over the smooth functions on an open subset `U` of the tube, for example on
the whole tube, and let `ℓ` be the `L∞`-algebroid that `A` defines after the shift by one
(`HolFol.DGLieAlgebroid.exists_isShift`). Let `𝓕` be the image of the anchor of `A`; it consists of
the derivations along the smooth fields on `U` whose germs belong to the foliation
(`mem_range_resonanceDataOn_anchor`). Then:

* `ℓ` is a geometric resolution of `𝓕`: an `L∞`-algebroid on graded projective modules in negative
  degrees for which the complex with the anchor as augmentation is exact.
* Let `X` be an `L∞`-algebroid over the smooth functions on `U` on graded projective modules in
  negative degrees, of any rank and of any length, whose anchor takes values in the foliation. Then
  there is an `L∞`-morphism from `X` to `ℓ`. The simplicial set of these morphisms
  (`HolFol.mapSSet`), whose `m`-simplices have coefficients in the polynomial forms on the
  `m`-simplex, is a contractible Kan complex. In particular any two `L∞`-morphisms from `X` to `ℓ`
  are homotopic. -/
theorem resonanceDataOn_universal [FiniteDimensional ℝ E] {U : Opens (E × Coord 4)}
    {ℓ : LInfAlgebroid (resonanceDataOn U).algebroid.dgModule.shift.toGrModule}
    (hℓ : (resonanceDataOn U).algebroid.toDGLie.IsShift ℓ) :
    LInfAlgebroidCat.IsResolution
        ⟨_, (resonanceDataOn U).algebroid.dgModule.shift, ℓ, hℓ.q_eq_d⟩
        (LinearMap.range (resonanceDataOn U).algebroid.anchor) ∧
      ∀ (X : LInfAlgebroidCat (Cdga.ofComm ℝ (smoothOn U)))
        [Module.Projective (smoothOn U) X.carrier], (∀ i, 0 ≤ i → X.dg.gr i = ⊥) →
        (∀ a, ∃ (Y : E × Coord 4 → E × Coord 4) (hY : ContDiffOn ℝ ∞ Y U),
          (∀ x : U, (Y : Germ (𝓝 (x : E × Coord 4)) (E × Coord 4)) ∈ generated resonanceField x) ∧
            X.str.anchor a = alongFieldOn hY) →
        Nonempty (LInfHom X.str.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid) ∧
          IsContractibleKan (mapSSet X.str_ι hℓ.q_eq_d) := by
  obtain ⟨r, h⟩ :=
    StrictDGLieAlgebroid.universal _ (exact_of_injective_d (resonanceDataOn_exact U)) hℓ
  refine ⟨r, fun X _ neg mem ↦ h X neg fun a ↦ ?_⟩
  obtain ⟨Y, hY, mem, eq⟩ := mem a
  exact mem_range_resonanceDataOn_anchor.mpr ⟨Y, hY, mem, eq.symm⟩

end Resolution
