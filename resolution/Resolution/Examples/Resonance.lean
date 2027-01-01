module

public import Resolution.Examples.Radial
public import Resolution.Monics.Separated
public import Resolution.Realization
public import Mathlib.Algebra.MvPolynomial.Division

/-!
# A resonance in the presentation of Euler weights

In the normal coordinates `(x, y, u, v)` let `Z₁ = x ∂_y - y ∂_x`, `Z₂ = u ∂_v - v ∂_u` and
`q = x² + y²`. The fields `Y₁ = x Z₁`, `Y₂ = y Z₁`, `Y₃ = q Z₂` are homogeneous of the weights `1`,
`1`, `2`, and their module is closed under brackets. It has a resolution of length one, given by the
relation `-y Y₁ + x Y₂ = 0`, although the rank of the anchor is not constant on the unit sphere.
This relation also gives matrices `N ≠ 0` with `N Y = 0`, so that the brackets of the Euler field
with the generators can be written with the coefficient matrix `W + N` instead of the diagonal
matrix `W` of the weights. No gauge transformation that is the identity on the zero section
transforms `W + N` to `W`: in the theorem on prescribed weights it is necessary to use the fields,
and not only the coefficient matrix. The homogeneous generators are not unique either: for every
function `κ` of the parameter, `Y₃` can be replaced by `Y₃ + κ y Y₁` (Example 3.6 of the paper).

The coordinates `x`, `y`, `u`, `v` are the variables with the numbers `0`, `1`, `2`, `3`, and the
fields `Y₁`, `Y₂`, `Y₃` have the numbers `0`, `1`, `2`. As in the paper, `E(G)` is the derivative of
a matrix `G` along the Euler field (`eulerDerivative`). In the code `E` is the space of the
parameters.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial Topology TopologicalSpace VectorField
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E}

/-! ### The matrices -/

/-- The matrix whose columns are the components of the fields `Y₁`, `Y₂` and `Y₃`. -/
def resonanceAnchor (V : Opens E) : Matrix (Fin 4) (Fin 3) (Poly V 4) :=
  !![-(X 0 * X 1), -(X 1 ^ 2), 0;
    X 0 ^ 2, X 0 * X 1, 0;
    0, 0, -((X 0 ^ 2 + X 1 ^ 2) * X 3);
    0, 0, (X 0 ^ 2 + X 1 ^ 2) * X 2]

/-- The relation `-y Y₁ + x Y₂ = 0`. -/
def resonanceRelation (V : Opens E) : Matrix (Fin 3) (Fin 1) (Poly V 4) :=
  !![-X 1; X 0; 0]

/-- The weights of the fields `Y₁`, `Y₂` and `Y₃`. -/
def resonanceWeight : Fin 3 → ℕ := ![1, 1, 2]

theorem homogeneous_resonanceAnchor (V : Opens E) :
    Homogeneous (fun _ ↦ -1) (fun i ↦ (resonanceWeight i : ℤ)) (resonanceAnchor V) := by
  have x (i : Fin 4) : (X i : Poly V 4).IsHomogeneous 1 := isHomogeneous_X _ i
  have q := ((x 0).pow 2).add ((x 1).pow 2)
  have zero := isHomogeneous_zero (Fin 4) (smoothOn V)
  have entry (a : Fin 4) (b : Fin 3) :
      (resonanceAnchor V a b).IsHomogeneous (resonanceWeight b + 1) := by
    fin_cases a <;> fin_cases b
    exacts [((x 0).mul (x 1)).neg, ((x 1).pow 2).neg, zero _, (x 0).pow 2, (x 0).mul (x 1), zero _,
      zero _, zero _, (q.mul (x 3)).neg, zero _, zero _, q.mul (x 2)]
  intro a b k hk
  rw [not_imp_comm.mp (entry a b).coeff_eq_zero hk]
  simp

theorem homogeneous_resonanceRelation (V : Opens E) :
    Homogeneous (fun i ↦ (resonanceWeight i : ℤ)) (fun _ ↦ 2) (resonanceRelation V) := by
  have x (i : Fin 4) : (X i : Poly V 4).IsHomogeneous 1 := isHomogeneous_X _ i
  have entry (a : Fin 3) (b : Fin 1) :
      (resonanceRelation V a b).IsHomogeneous (2 - resonanceWeight a) := by
    fin_cases a <;> fin_cases b
    exacts [(x 1).neg, x 0, isHomogeneous_zero _ _ _]
  intro a b k hk
  rw [not_imp_comm.mp (entry a b).coeff_eq_zero hk]
  fin_cases a <;> rfl

/-- The complex given by the fields `Y₁`, `Y₂`, `Y₃` and their relation. -/
def resonanceComplex (V : Opens E) : GradedComplex V 4 :=
  .ofTwo (homogeneous_resonanceAnchor V) (homogeneous_resonanceRelation V)

/-! ### The fields -/

/-- The rotation `Z₁ = x ∂_y - y ∂_x` of the first normal plane. -/
def firstRotation (x : E × Coord 4) : E × Coord 4 := (0, ![-x.2 1, x.2 0, 0, 0])

/-- The rotation `Z₂ = u ∂_v - v ∂_u` of the second normal plane. -/
def secondRotation (x : E × Coord 4) : E × Coord 4 := (0, ![0, 0, -x.2 3, x.2 2])

/-- The fields `Y₁ = x Z₁`, `Y₂ = y Z₁` and `Y₃ = (x² + y²) Z₂`. -/
def resonanceField : Fin 3 → E × Coord 4 → E × Coord 4 :=
  ![fun x ↦ x.2 0 • firstRotation x, fun x ↦ x.2 1 • firstRotation x,
    fun x ↦ (x.2 0 ^ 2 + x.2 1 ^ 2) • secondRotation x]

/-- The coordinates of the normal space are smooth functions. -/
private theorem resonance_contDiff (i : Fin 4) : ContDiff ℝ ∞ fun x : E × Coord 4 ↦ x.2 i :=
  contDiff_pi.mp contDiff_snd i

/-- The first rotation is smooth. -/
theorem contDiff_firstRotation :
    ContDiff ℝ ∞ (firstRotation : E × Coord 4 → E × Coord 4) := by
  refine contDiff_const.prodMk (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  exacts [(resonance_contDiff 1).neg, resonance_contDiff 0, contDiff_const, contDiff_const]

/-- The second rotation is smooth. -/
theorem contDiff_secondRotation :
    ContDiff ℝ ∞ (secondRotation : E × Coord 4 → E × Coord 4) := by
  refine contDiff_const.prodMk (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  exacts [contDiff_const, contDiff_const, (resonance_contDiff 3).neg, resonance_contDiff 2]

theorem smoothNear_resonanceField (i : Fin 3) (p : E × Coord 4) :
    SmoothNear (resonanceField i) p := by
  have x := resonance_contDiff (E := E)
  refine .of_contDiff ?_
  fin_cases i
  exacts [(x 0).smul contDiff_firstRotation, (x 1).smul contDiff_firstRotation,
    (((x 0).pow 2).add ((x 1).pow 2)).smul contDiff_secondRotation]

/-- The values of the anchor matrix are the components of the fields. -/
private theorem resonance_value (a : Fin 4) (b : Fin 3) {x : E × Coord 4} (hx : x.1 ∈ V) :
    value (resonanceAnchor V a b) x = (resonanceField b x).2 a := by
  rw [value_of_mem _ hx]
  fin_cases a <;> fin_cases b <;>
    simp [resonanceAnchor, resonanceField, firstRotation, secondRotation, fibre] <;> ring

/-- The map given by the fields is the anchor matrix, followed by the identification of vectors with
vertical fields. -/
theorem generatedMap_resonanceField (s : V) (y : Coord 4) :
    generatedMap resonanceField ((s : E), y) =
      verticalGerm ((s : E), y) ∘ₗ ((resonanceAnchor V).map (toGerm s y)).mulVecLin := by
  refine generatedMap_eq_comp (fun b x hx ↦ Prod.ext ?_ (funext fun a ↦ ?_)) s y
  · fin_cases b <;> simp [resonanceField, firstRotation, secondRotation]
  · exact (resonance_value a b hx).symm

/-- The fields are homogeneous of the weights `1`, `1` and `2`. -/
theorem homogeneousField_resonanceField (i : Fin 3) :
    HomogeneousField (resonanceWeight i) (resonanceField (E := E) i) := by
  intro s y t
  refine Prod.ext ?_ (funext fun j ↦ ?_)
  · fin_cases i <;> simp [resonanceField, firstRotation, secondRotation]
  · fin_cases i <;> fin_cases j <;>
      simp [resonanceField, firstRotation, secondRotation, resonanceWeight] <;> ring

theorem lieBracket_euler_resonanceField (i : Fin 3) (p : E × Coord 4) :
    lieBracket ℝ euler (resonanceField i) p = (resonanceWeight i : ℝ) • resonanceField i p :=
  (homogeneousField_resonanceField i).lieBracket_euler
    ((smoothNear_resonanceField i p).contDiffAt.differentiableAt (by simp))

/-- A vertical field with linear components is its own derivative. -/
private theorem resonance_fderiv_linear (M : Matrix (Fin 4) (Fin 4) ℝ)
    {Y : E × Coord 4 → E × Coord 4} (h : ∀ x, Y x = (0, M *ᵥ x.2)) (x v : E × Coord 4) :
    fderiv ℝ Y x v = Y v := by
  obtain rfl : Y = (ContinuousLinearMap.inr ℝ E (Coord 4)).comp
      (M.mulVecLin.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ E (Coord 4))) :=
    funext h
  rw [ContinuousLinearMap.fderiv]

/-- The two rotations commute. -/
theorem lieBracket_rotations (x : E × Coord 4) :
    lieBracket ℝ firstRotation secondRotation x = 0 := by
  rw [lieBracket, resonance_fderiv_linear !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]
      fun z ↦ by simp [secondRotation, dotProduct, Fin.sum_univ_four],
    resonance_fderiv_linear !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
      fun z ↦ by simp [firstRotation, dotProduct, Fin.sum_univ_four]]
  simp [firstRotation, secondRotation]

/-- The only bracket of two generators that is different from zero is `[Y₁, Y₂] = x Y₁ + y Y₂`. -/
theorem lieBracket_resonanceField (p : E × Coord 4) :
    lieBracket ℝ (resonanceField 0) (resonanceField 1) p =
        p.2 0 • resonanceField 0 p + p.2 1 • resonanceField 1 p ∧
      lieBracket ℝ (resonanceField 0) (resonanceField 2) p = 0 ∧
      lieBracket ℝ (resonanceField 1) (resonanceField 2) p = 0 := by
  have dx (i : Fin 4) : DifferentiableAt ℝ (fun z : E × Coord 4 ↦ z.2 i) p := by fun_prop
  have dq : DifferentiableAt ℝ (fun z : E × Coord 4 ↦ z.2 0 ^ 2 + z.2 1 ^ 2) p := by fun_prop
  have d₁ := (contDiff_firstRotation (E := E)).differentiable (by simp) p
  have d₂ := (contDiff_secondRotation (E := E)).differentiable (by simp) p
  have q (v : E × Coord 4) : fderiv ℝ (fun z : E × Coord 4 ↦ z.2 0 ^ 2 + z.2 1 ^ 2) p v =
      2 * p.2 0 * v.2 0 + 2 * p.2 1 * v.2 1 := by
    have h := (((dx 0).hasFDerivAt.pow 2).add ((dx 1).hasFDerivAt.pow 2)).fderiv
    refine (DFunLike.congr_fun h v).trans ?_
    simp [fderiv_coordinate]
  have x₁ : (firstRotation p).2 0 = -p.2 1 := rfl
  have y₁ : (firstRotation p).2 1 = p.2 0 := rfl
  have x₂ : (secondRotation p).2 0 = 0 := rfl
  have y₂ : (secondRotation p).2 1 = 0 := rfl
  have mixed (i : Fin 4) (hi : (secondRotation p).2 i = 0) :
      lieBracket ℝ (fun x ↦ x.2 i • firstRotation x)
        (fun x ↦ (x.2 0 ^ 2 + x.2 1 ^ 2) • secondRotation x) p = 0 := by
    rw [lieBracket_smul_left (dx i) d₁, lieBracket_smul_right dq d₂,
      lieBracket_rotations, fderiv_coordinate, q]
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, x₁, y₁, hi]
    module
  refine ⟨?_, mixed 0 x₂, mixed 1 y₂⟩
  change lieBracket ℝ (fun x ↦ x.2 0 • firstRotation x) (fun x ↦ x.2 1 • firstRotation x) p =
    p.2 0 • p.2 0 • firstRotation p + p.2 1 • p.2 1 • firstRotation p
  rw [lieBracket_smul_left (dx 0) d₁, lieBracket_smul_right (dx 1) d₁, lieBracket_self,
    fderiv_coordinate, fderiv_coordinate]
  simp only [Prod.smul_snd, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, x₁, y₁]
  module

/-- The module generated by the fields is closed under brackets. -/
theorem involutiveAt_resonanceField (p : E × Coord 4) :
    InvolutiveAt (generated resonanceField) p := by
  have upper {i j : Fin 3} (h : i < j) :
      ((lieBracket ℝ (resonanceField i) (resonanceField j) : E × Coord 4 → E × Coord 4) :
        Germ (𝓝 p) (E × Coord 4)) ∈ generated resonanceField p := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 := by lia
    · refine mem_generated_iff.mpr ⟨![fun x ↦ x.2 0, fun x ↦ x.2 1, 0], fun i ↦ .of_contDiff ?_,
        .of_forall fun q ↦ ?_⟩
      · fin_cases i
        exacts [resonance_contDiff 0, resonance_contDiff 1, contDiff_const]
      · simp [(lieBracket_resonanceField q).1, Fin.sum_univ_three]
    · exact mem_generated_iff.mpr ⟨0, fun _ ↦ .const 0, .of_forall fun q ↦ by
        simp [(lieBracket_resonanceField q).2.1]⟩
    · exact mem_generated_iff.mpr ⟨0, fun _ ↦ .const 0, .of_forall fun q ↦ by
        simp [(lieBracket_resonanceField q).2.2]⟩
  refine involutiveAt_generated (fun i ↦ smoothNear_resonanceField i p) fun i j ↦ ?_
  obtain h | rfl | h := lt_trichotomy i j
  · exact upper h
  · rw [lieBracket_self]
    exact zero_mem _
  · have swap : lieBracket ℝ (resonanceField i) (resonanceField j) =
        -lieBracket ℝ (resonanceField j) (resonanceField (E := E) i) :=
      _root_.funext fun _ ↦ lieBracket_swap
    rw [swap]
    exact neg_mem (upper h)

/-! ### The resolution -/

/-- If `x`, `x² + y²` and `u` are not zero divisors and every relation between `x` and `y` is a
multiple of `(-y, x)`, then the relation matrix with these entries is injective, and its image is
the kernel of the anchor matrix. -/
private theorem resonance_exact {R : Type} [CommRing R] {x y u v : R}
    (hx : ∀ g, x * g = 0 → g = 0) (hq : ∀ g, (x ^ 2 + y ^ 2) * g = 0 → g = 0)
    (hu : ∀ g, u * g = 0 → g = 0)
    (hxy : ∀ a b, x * a + y * b = 0 → ∃ g, a = -(y * g) ∧ b = x * g) :
    Function.Injective (!![-y; x; 0] : Matrix (Fin 3) (Fin 1) R).mulVec ∧
      Function.Exact (!![-y; x; 0] : Matrix (Fin 3) (Fin 1) R).mulVec
        (!![-(x * y), -(y ^ 2), 0; x ^ 2, x * y, 0; 0, 0, -((x ^ 2 + y ^ 2) * v);
          0, 0, (x ^ 2 + y ^ 2) * u] : Matrix (Fin 4) (Fin 3) R).mulVec := by
  have relation (w : Fin 1 → R) : (!![-y; x; 0] : Matrix (Fin 3) (Fin 1) R) *ᵥ w =
      ![-(y * w 0), x * w 0, 0] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  have anchor (w : Fin 3 → R) : (!![-(x * y), -(y ^ 2), 0; x ^ 2, x * y, 0;
      0, 0, -((x ^ 2 + y ^ 2) * v); 0, 0, (x ^ 2 + y ^ 2) * u] : Matrix (Fin 4) (Fin 3) R) *ᵥ w =
      ![-(y * (x * w 0 + y * w 1)), x * (x * w 0 + y * w 1), -((x ^ 2 + y ^ 2) * (v * w 2)),
        (x ^ 2 + y ^ 2) * (u * w 2)] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  constructor
  · intro w w' h
    simp only [relation] at h
    refine funext fun i ↦ Subsingleton.elim 0 i ▸ sub_eq_zero.mp (hx _ ?_)
    rw [mul_sub, sub_eq_zero]
    exact congrFun h 1
  · refine fun w ↦ ⟨fun hw ↦ ?_, ?_⟩
    · rw [anchor] at hw
      obtain ⟨g, h₀, h₁⟩ := hxy _ _ (hx _ (congrFun hw 1))
      have h₂ := hu _ (hq _ (congrFun hw 3))
      refine ⟨fun _ ↦ g, (relation _).trans (funext fun i ↦ ?_)⟩
      fin_cases i
      exacts [h₀.symm, h₁.symm, h₂.symm]
    · rintro ⟨w, rfl⟩
      have zero : -(x * (y * w 0)) + y * (x * w 0) = 0 := by ring
      simp [anchor, relation, zero]

/-- The images of the two matrices under a ring homomorphism. -/
private theorem resonance_map {R : Type} [CommRing R] (φ : Poly V 4 →+* R) {x : Fin 4 → R}
    (h : ∀ i, φ (X i) = x i) :
    (resonanceAnchor V).map φ = !![-(x 0 * x 1), -(x 1 ^ 2), 0; x 0 ^ 2, x 0 * x 1, 0;
      0, 0, -((x 0 ^ 2 + x 1 ^ 2) * x 3); 0, 0, (x 0 ^ 2 + x 1 ^ 2) * x 2] ∧
        (resonanceRelation V).map φ = !![-x 1; x 0; 0] := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [resonanceAnchor, h]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [resonanceRelation, h]

/-- The two matrices form an exact complex over the real polynomials at every parameter. -/
theorem resonance_fibreExact (s : V) : (resonanceComplex V).FibreExact s := by
  have regular {P : MvPolynomial (Fin 4) ℝ} (hP : P ≠ 0) (g) (h : P * g = 0) : g = 0 :=
    (mul_eq_zero.mp h).resolve_left hP
  have hq : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 4) ℝ) ≠ 0 := fun h ↦ by
    simpa using congrArg (eval (Pi.single 0 1)) h
  obtain ⟨anchor, relation⟩ := resonance_map (V := V) (fibre s) (x := X) (map_X _)
  have h := resonance_exact (v := X 3) (regular (X_ne_zero 0)) (regular hq) (regular (X_ne_zero 2))
    fun a b h ↦ by
      have dvd : (X 0 : MvPolynomial (Fin 4) ℝ) ∣ X 1 * b := ⟨-a, by linear_combination h⟩
      obtain ⟨g, rfl⟩ := (X_dvd_mul_iff.mp dvd).resolve_left (by simp [X_dvd_X])
      exact ⟨g, mul_left_cancel₀ (X_ne_zero 0) (by linear_combination h), rfl⟩
  refine GradedComplex.ofTwo_fibreExact _ _ ?_ ?_
  · rw [anchor, relation]
    exact h.2
  · rw [relation]
    exact h.1

/-- The realized Hilbert function of the module is constant. -/
theorem resonance_hreal :
    HReal (fun i ↦ (resonanceWeight i : ℤ)) (resonanceAnchor V) := by
  intro D s s'
  rw [(resonance_map (fibre s) (map_X _)).1, (resonance_map (fibre s') (map_X _)).1]

/-- A coordinate is monic of degree one in its own direction. -/
private theorem resonance_monicAlong (i : Fin 4) :
    MonicAlong ((0, Pi.single i 1) : E × Coord 4) 1 fun x : E × Coord 4 ↦ x.2 i := fun x ↦
  ⟨Polynomial.X + Polynomial.C (x.2 i), Polynomial.monic_X_add_C _,
    Polynomial.natDegree_X_add_C _, fun t ↦ by simp [add_comm]⟩

/-- The coordinates `x` and `y` are separated monics in their own directions. -/
private theorem resonance_separatedMonics : SeparatedMonics ((0, Pi.single 0 1) : E × Coord 4)
    (0, Pi.single 1 1) (fun x : E × Coord 4 ↦ x.2 0) fun x : E × Coord 4 ↦ x.2 1 :=
  ⟨resonance_contDiff 0, resonance_contDiff 1, ⟨1, resonance_monicAlong 0⟩,
    ⟨1, resonance_monicAlong 1⟩, fun x t ↦ by simp, fun x t ↦ by simp⟩

/-- A polynomial that only vanishes where a coordinate vanishes is not a zero divisor in the ring of
smooth germs. -/
private theorem resonance_regular {P : Poly V 4} {i : Fin 4} {s : V} {y : Coord 4}
    (hP : ∀ x : E × Coord 4, x.1 ∈ V → value P x = 0 → x.2 i = 0) (g : SmoothGerm ((s : E), y))
    (h : toGerm s y P * g = 0) : g = 0 := by
  obtain ⟨f, hf, rfl⟩ := exists_germAt g
  have zero := (germAt_eq_iff (hf := (smoothNear_value P s y).mul hf) (hg := .const 0)).mp h
  refine (germAt_eq_iff (hg := .const 0)).mpr (eventuallyEq_of_frequently
    (hf.mono fun x hx ↦ hx.continuousAt) (.of_forall fun _ ↦ continuousAt_const) ?_)
  filter_upwards [(zero.and ((isOpen_tube V 4).mem_nhds s.2)).eventually_nhds] with x hx
  exact (((resonance_monicAlong i).frequently x).and_eventually hx).mono fun z hz ↦
    (mul_eq_zero.mp hz.2.1).resolve_left fun e ↦ hz.1 (hP z hz.2.2 e)

/-- Every relation between the germs of `x` and `y` is a multiple of `(-y, x)`. -/
private theorem resonance_division [FiniteDimensional ℝ E] {s : V} {y : Coord 4}
    (a b : SmoothGerm ((s : E), y)) (h : toGerm s y (X 0) * a + toGerm s y (X 1) * b = 0) :
    ∃ g, a = -(toGerm s y (X 1) * g) ∧ b = toGerm s y (X 0) * g := by
  obtain ⟨α, hα, rfl⟩ := exists_germAt a
  obtain ⟨β, hβ, rfl⟩ := exists_germAt b
  have tube : ∀ᶠ x : E × Coord 4 in 𝓝 ((s : E), y), x.1 ∈ V := (isOpen_tube V 4).mem_nhds s.2
  have hX (i : Fin 4) := smoothNear_value (X i : Poly V 4) s y
  have zero := (germAt_eq_iff (hf := ((hX 0).mul hα).add ((hX 1).mul hβ)) (hg := .const 0)).mp h
  obtain ⟨W, hW, eq⟩ := exists_smoothNear_quotient resonance_separatedMonics hα hβ <| by
    filter_upwards [zero, tube] with x hx mem
    rwa [value_X 0 mem, value_X 1 mem] at hx
  refine ⟨germAt hW, (germAt_eq_iff (hg := ((hX 1).mul hW).neg)).mpr ?_,
    (germAt_eq_iff (hg := (hX 0).mul hW)).mpr ?_⟩
  · filter_upwards [eq, tube] with x hx mem
    rw [value_X 1 mem, hx.2]
  · filter_upwards [eq, tube] with x hx mem
    rw [value_X 0 mem, hx.1]

/-- The matrices stay exact over smooth germs at every point of the tube. The codimension is four,
so this does not follow from the theorem on normal models; it is proved by division. -/
theorem resonance_smoothExact [FiniteDimensional ℝ E] (s : V) (y : Coord 4) :
    (resonanceComplex V).SmoothExact s y := by
  have regular (i : Fin 4) := resonance_regular (P := X i) (i := i) (s := s) (y := y)
    fun x hx h ↦ (value_X i hx).symm.trans h
  have hq := resonance_regular (P := X 0 ^ 2 + X 1 ^ 2) (i := 0) (s := s) (y := y) fun x hx h ↦ by
    rw [value_of_mem _ hx] at h
    exact (sq_add_sq_eq_zero.mp (by simpa [fibre] using h)).1
  rw [map_add, map_pow, map_pow] at hq
  have h := resonance_exact (v := toGerm s y (X 3)) (regular 0) hq (regular 2) resonance_division
  obtain ⟨anchor, relation⟩ := resonance_map (toGerm s y) fun _ ↦ rfl
  refine (GradedComplex.ofTwo_smoothExact_iff _ _).mpr ⟨?_, ?_⟩
  · rw [relation]
    exact h.1
  · rw [anchor, relation]
    exact h.2

/-- **The resolution of the example** (Example 3.6). At every point of the tube,
`0 → 𝓐 → 𝓐³ → 𝓕 → 0` is exact, where the maps are given by `(-y, x, 0)` and by the three fields. -/
theorem resonance_resolution [FiniteDimensional ℝ E] (s : V) (y : Coord 4) :
    Function.Injective ((resonanceRelation V).map (toGerm s y)).mulVec ∧
      Function.Exact ((resonanceRelation V).map (toGerm s y)).mulVec
        (generatedMap resonanceField ((s : E), y)) ∧
      LinearMap.range (generatedMap resonanceField ((s : E), y)) =
        generated resonanceField ((s : E), y) := by
  obtain ⟨injective, exact⟩ :=
    (GradedComplex.ofTwo_smoothExact_iff _ _).mp (resonance_smoothExact s y)
  refine ⟨injective, ?_, range_generatedMap _ _⟩
  rw [generatedMap_resonanceField]
  exact ((verticalGerm_injective _).comp_exact_iff_exact
    (f := ((resonanceRelation V).map (toGerm s y)).mulVecLin)).mpr exact

/-- The rank of the anchor is two where `(x, y)` and `(u, v)` are both nonzero, one where only
`(x, y)` is nonzero, and zero where `(x, y)` is zero. -/
theorem rank_resonanceAnchor (s : V) (y : Coord 4) :
    (valueMatrix (resonanceAnchor V) ((s : E), y)).rank =
      if y 0 = 0 ∧ y 1 = 0 then 0 else if y 2 = 0 ∧ y 3 = 0 then 1 else 2 := by
  -- the columns of `P` are the values of `Z₁`, `0` and `Z₂`
  let P : Matrix (Fin 4) (Fin 3) ℝ := !![-y 1, 0, 0; y 0, 0, 0; 0, 0, -y 3; 0, 0, y 2]
  let Q : Matrix (Fin 3) (Fin 3) ℝ := !![y 0, y 1, 0; -y 1, y 0, 0; 0, 0, y 0 ^ 2 + y 1 ^ 2]
  have value : valueMatrix (resonanceAnchor V) ((s : E), y) = P * Q := by
    rw [valueMatrix_of_mem _ s.2, Matrix.map_map]
    refine (resonance_map ((eval y).comp (fibre s)) (x := y) fun i ↦ by simp [fibre]).1.trans ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  rw [value]
  by_cases h : y 0 = 0 ∧ y 1 = 0
  · have zero : Q = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Q, h]
    rw [zero, Matrix.mul_zero, Matrix.rank_zero, ite_eq_left h]
  · have det : Q.det = (y 0 ^ 2 + y 1 ^ 2) ^ 2 := by
      simp [Q, Matrix.det_fin_three]
      ring
    have gram : Pᵀ * P = Matrix.diagonal ![y 0 ^ 2 + y 1 ^ 2, 0, y 2 ^ 2 + y 3 ^ 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
    rw [Matrix.rank_mul_eq_left_of_isUnit_det Q P (by simp [det, sq_add_sq_eq_zero, h]),
      ← Matrix.rank_transpose_mul_self, gram, Matrix.rank_diagonal, Fintype.card_subtype,
      Finset.card_filter, Fin.sum_univ_three, ite_eq_right h]
    by_cases h' : y 2 = 0 ∧ y 3 = 0 <;> simp [sq_add_sq_eq_zero, h, h']

/-- The rank of the anchor is not constant on the unit sphere. -/
theorem resonance_not_constantSphereRank (hV : (V : Set E).Nonempty) :
    ¬ ConstantSphereRank (resonanceAnchor V) := by
  obtain ⟨s, hs⟩ := hV
  rintro ⟨r, h⟩
  have h₀ := h ⟨s, hs⟩ (Pi.single 0 1) (by simp [Fin.sum_univ_four])
  have h₁ := h ⟨s, hs⟩ (Pi.single 2 1) (by simp [Fin.sum_univ_four])
  rw [rank_resonanceAnchor] at h₀ h₁
  simp at h₀ h₁
  lia

/-! ### The resonance -/

/-- The diagonal matrix `W` of the weights `1`, `1` and `2`. -/
def resonanceWeightMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i ↦ (resonanceWeight i : ℝ)

/-- The matrix `N`: its third row is `(η y, -η x, 0)`, where `η` is a function of the parameter, and
its other rows are zero. -/
def resonanceDefect (η : E → ℝ) (x : E × Coord 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, 0; η x.1 * x.2 1, -(η x.1 * x.2 0), 0]

/-- The row `h = (0, 0, -η)`. -/
def resonanceHomotopy (η : E → ℝ) (x : E × Coord 4) : Matrix (Fin 1) (Fin 3) ℝ :=
  !![0, 0, -η x.1]

/-- The derivative of a matrix of functions along the Euler field. -/
def eulerDerivative {k l c : ℕ} (G : E × Coord c → Matrix (Fin k) (Fin l) ℝ) (x : E × Coord c) :
    Matrix (Fin k) (Fin l) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun z ↦ G z i j) x (euler x)

/-- The identities `N² = 0`, `[W, N] = N`, `N Y = 0`, `Nᵀ = d h` and `h d = 0`, where `d` is the
column `(-y, x, 0)`. -/
theorem resonanceDefect_identities (η : E → ℝ) (x : E × Coord 4) :
    resonanceDefect η x * resonanceDefect η x = 0 ∧
      resonanceWeightMatrix * resonanceDefect η x -
        resonanceDefect η x * resonanceWeightMatrix = resonanceDefect η x ∧
      (∀ i, ∑ j, resonanceDefect η x i j • resonanceField j x = 0) ∧
      (resonanceDefect η x)ᵀ = !![-x.2 1; x.2 0; 0] * resonanceHomotopy η x ∧
      resonanceHomotopy η x * !![-x.2 1; x.2 0; 0] = 0 := by
  refine ⟨?_, ?_, fun i ↦ ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [resonanceDefect, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    rw [Matrix.sub_apply, resonanceWeightMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [resonanceDefect, resonanceWeight] <;> ring
  · fin_cases i <;> simp [resonanceDefect, resonanceField, Fin.sum_univ_three]
    module
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [resonanceDefect, resonanceHomotopy, Matrix.mul_apply] <;> ring
  · ext i j
    fin_cases i
    fin_cases j
    simp [resonanceHomotopy, Matrix.mul_apply, Fin.sum_univ_three]

/-- The product of a function of the parameter and a coordinate of the normal space is homogeneous
of degree one. -/
private theorem resonance_fderiv_mul {κ : E → ℝ} {x : E × Coord 4}
    (hκ : DifferentiableAt ℝ κ x.1) (i : Fin 4) :
    fderiv ℝ (fun z : E × Coord 4 ↦ κ z.1 * z.2 i) x (euler x) = κ x.1 * x.2 i := by
  have h := (hκ.hasFDerivAt.comp x hasFDerivAt_fst).mul
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ E (Coord 4))).hasFDerivAt (x := x))
  refine (DFunLike.congr_fun h.fderiv (euler x)).trans ?_
  simp [euler]

/-- The matrix `N` is homogeneous of degree one: `E(N) = N`. -/
theorem eulerDerivative_resonanceDefect {η : E → ℝ} {x : E × Coord 4}
    (hη : DifferentiableAt ℝ η x.1) :
    eulerDerivative (resonanceDefect η) x = resonanceDefect η x := by
  ext i j
  have h (k : Fin 4) := resonance_fderiv_mul hη k
  fin_cases i <;> fin_cases j <;> simp [eulerDerivative, resonanceDefect, h]

/-- The brackets of the Euler field with the generators can be written with the coefficient matrix
`W + N`. This is the situation of Corollary 3.5 (`prescribed_euler_weights`), with `C = N`. -/
theorem lieBracket_euler_resonanceField_defect (η : E → ℝ) (i : Fin 3) (x : E × Coord 4) :
    lieBracket ℝ euler (resonanceField i) x = (resonanceWeight i : ℝ) • resonanceField i x +
      ∑ j, resonanceDefect η x i j • resonanceField j x := by
  rw [lieBracket_euler_resonanceField, (resonanceDefect_identities η x).2.2.1, add_zero]

/-- **No gauge removes the resonance.** Let `G` be a smooth matrix near `(s₀, 0)` that is the
identity on the zero section and transforms the coefficient matrix `W + N` to `W`, which means
`E(G) + G (W + N) = W G`. Then `η` vanishes near `s₀`. -/
theorem resonance_no_gauge {η : E → ℝ} {s₀ : E} {G : E × Coord 4 → Matrix (Fin 3) (Fin 3) ℝ}
    (sG : SmoothMatrix G (s₀, 0)) (one : ∀ᶠ s in 𝓝 s₀, G (s, 0) = 1)
    (gauge : ∀ᶠ x in 𝓝 (s₀, (0 : Coord 4)),
      eulerDerivative G x + G x * (resonanceWeightMatrix + resonanceDefect η x) =
        resonanceWeightMatrix * G x) :
    ∀ᶠ s in 𝓝 s₀, η s = 0 := by
  have zero : Tendsto (fun s : E ↦ (s, (0 : Coord 4))) (𝓝 s₀) (𝓝 (s₀, 0)) :=
    (Continuous.prodMk_left (0 : Coord 4)).tendsto s₀
  filter_upwards [one, zero.eventually gauge.eventually_nhds, zero.eventually (sG 2 0),
    zero.eventually (sG 2 2)] with s one gauge f g
  -- The entry with the indices `2`, `0` of the equation, on the line in the direction of `y`.
  let e : E × Coord 4 := (0, Pi.single 1 1)
  have line : Tendsto (fun t : ℝ ↦ (s, (0 : Coord 4)) + t • e) (𝓝 0) (𝓝 (s, 0)) := by
    simpa using (show Continuous fun t : ℝ ↦ (s, (0 : Coord 4)) + t • e by fun_prop).tendsto 0
  have eq : (fun t : ℝ ↦ t * fderiv ℝ (fun x ↦ G x 2 0) ((s, 0) + t • e) e +
      (G ((s, 0) + t • e) 2 0 + G ((s, 0) + t • e) 2 2 * (η s * t))) =ᶠ[𝓝 0]
        fun t ↦ 2 * G ((s, 0) + t • e) 2 0 := by
    filter_upwards [line.eventually gauge] with t h
    have euler_eq : euler ((s, (0 : Coord 4)) + t • e) = t • e := by simp [euler, e]
    have e₁ : e.1 = 0 := rfl
    have e₂ : e.2 1 = 1 := rfl
    simpa [eulerDerivative, euler_eq, resonanceWeightMatrix, resonanceDefect, resonanceWeight,
      Matrix.mul_apply, Fin.sum_univ_three, e₁, e₂] using congrFun₂ h 2 0
  -- The derivatives of both sides at the zero section.
  have hf := (f.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt e
  have hg := (g.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt e
  have hd := (((f.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
    (differentiableAt_const e)).hasFDerivAt.hasLineDerivAt e
  have ht := hasDerivAt_id (0 : ℝ)
  have h := ((ht.mul hd).add (hf.add (hg.mul (ht.const_mul (η s))))).unique
    ((hf.const_mul 2).congr_of_eventuallyEq eq)
  simpa [one, two_mul] using h

/-- The matrix `H = 1 + κ y E₃₁`, where `κ` is a function of the parameter. -/
def resonanceShear (κ : E → ℝ) (x : E × Coord 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; κ x.1 * x.2 1, 0, 1]

/-- **Homogeneous generators are not unique.** The matrix `H = 1 + κ y E₃₁` is the identity on the
zero section, it is a gauge transformation from `W` to `W`, and it changes the third generator to
`Y₃ + κ y Y₁`, which is again homogeneous of weight two. -/
theorem resonanceShear_gauge {κ : E → ℝ} (s : E) (x : E × Coord 4)
    (hκ : DifferentiableAt ℝ κ x.1) :
    resonanceShear κ (s, 0) = 1 ∧
      eulerDerivative (resonanceShear κ) x + resonanceShear κ x * resonanceWeightMatrix =
        resonanceWeightMatrix * resonanceShear κ x ∧
      (∑ j, resonanceShear κ x 2 j • resonanceField j x =
        resonanceField 2 x + (κ x.1 * x.2 1) • resonanceField 0 x) ∧
      HomogeneousField 2 fun z : E × Coord 4 ↦
        resonanceField 2 z + (κ z.1 * z.2 1) • resonanceField 0 z := by
  refine ⟨?_, ?_, ?_, fun s y t ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [resonanceShear]
  · ext i j
    rw [Matrix.add_apply, resonanceWeightMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      simp [eulerDerivative, resonanceShear, resonanceWeight, resonance_fderiv_mul hκ]
    ring
  · simp [resonanceShear, Fin.sum_univ_three, add_comm]
  · refine Prod.ext (by simp [resonanceField, firstRotation, secondRotation]) (funext fun j ↦ ?_)
    fin_cases j <;> simp [resonanceField, firstRotation, secondRotation] <;> ring

end Resolution
