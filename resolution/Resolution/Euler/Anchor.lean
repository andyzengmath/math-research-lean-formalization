module

public import Resolution.Euler.Homogenization
public import Resolution.Freeness
public import Resolution.Main
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Homogeneous anchors and resolutions of Euler-invariant modules

In a frame of constant fields, the homogeneous generators of an Euler-invariant module form a
homogeneous matrix of polynomials in the normal variables with smooth coefficients. If this matrix
satisfies (H-real), the relative graded resolution and the realization criteria apply to the module
(Corollary 6.11 of the paper).
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace VectorField
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c e n : ℕ}

/-- The constant frame of the tube given by a basis of `E` and the normal coordinate fields. -/
def frame (β : Module.Basis (Fin e) ℝ E) : Fin (e + c) → E × Coord c :=
  Fin.append (fun i ↦ (β i, 0)) fun j ↦ (0, Pi.single j 1)

/-- The weights of the constant frame: `0` for the tangential fields and `-1` for the normal
ones. -/
def frameWeight (e c : ℕ) : Fin (e + c) → ℤ := Fin.append (fun _ ↦ 0) fun _ ↦ -1

/-- The germ of the vector field with given coefficients in the constant frame. -/
def fieldOf (β : Module.Basis (Fin e) ℝ E) (p : E × Coord c) :
    (Fin (e + c) → SmoothGerm p) →ₗ[SmoothGerm p] Germ (𝓝 p) (E × Coord c) :=
  Fintype.linearCombination (SmoothGerm p) fun a ↦
    ((fun _ ↦ frame β a : E × Coord c → E × Coord c) : Germ (𝓝 p) (E × Coord c))

/-- A combination of the constant frame has the coefficients of the first `e` fields as its
tangential coordinates and the other coefficients as its normal coordinates. -/
private theorem sum_smul_frame (β : Module.Basis (Fin e) ℝ E) (r : Fin (e + c) → ℝ) :
    ∑ a, r a • frame β a =
      (∑ i, r (Fin.castAdd c i) • β i, fun j ↦ r (Fin.natAdd e j)) := by
  simp only [Fin.sum_univ_add, frame, Fin.append_left, Fin.append_right]
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · simpa [Prod.snd_sum] using (pi_eq_sum_univ' fun j ↦ r (Fin.natAdd e j)).symm

/-- The field whose coefficients are the germs of smooth functions is the germ of the combination
of the constant frame with these functions. -/
private theorem fieldOf_germAt (β : Module.Basis (Fin e) ℝ E) {p : E × Coord c}
    {f : Fin (e + c) → E × Coord c → ℝ} (hf : ∀ a, SmoothNear (f a) p) :
    fieldOf β p (fun a ↦ germAt (hf a)) =
      ((fun x ↦ ∑ a, f a x • frame β a : E × Coord c → E × Coord c) :
        Germ (𝓝 p) (E × Coord c)) := by
  have sum := map_sum (Germ.coeAddHom (𝓝 p)) (fun a x ↦ f a x • (frame β a : E × Coord c))
    Finset.univ
  rw [Finset.sum_fn] at sum
  exact (Fintype.linearCombination_apply _ _ _).trans sum.symm

theorem fieldOf_injective (β : Module.Basis (Fin e) ℝ E) (p : E × Coord c) :
    Function.Injective (fieldOf β p) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  choose f hf eq using fun a ↦ exists_germAt (z a)
  obtain rfl : (fun a ↦ germAt (hf a)) = z := funext eq
  rw [fieldOf_germAt β hf] at hz
  refine funext fun a ↦ (germAt_eq_iff (hg := .const 0)).mpr ?_
  filter_upwards [Germ.coe_eq.mp hz] with x hx
  rw [sum_smul_frame] at hx
  have first := congrArg Prod.fst hx
  have second := congrArg Prod.snd hx
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
  · exact Fintype.linearIndependent_iff.mp β.linearIndependent _ first i
  · exact congrFun second j

/-- A matrix is homogeneous for the weights of the constant frame if its tangential rows are
homogeneous of the degrees `w i` and its normal rows of the degrees `w i + 1`. -/
private theorem homogeneous_append {R : Type} [CommSemiring R] {w : Fin n → ℕ}
    {T : Fin e → Fin n → MvPolynomial (Fin c) R} {N : Fin c → Fin n → MvPolynomial (Fin c) R}
    (hT : ∀ l i, (T l i).IsHomogeneous (w i)) (hN : ∀ j i, (N j i).IsHomogeneous (w i + 1)) :
    Homogeneous (frameWeight e c) (fun i ↦ (w i : ℤ)) (Matrix.of (Fin.append T N)) := by
  intro a i k ne
  rw [Matrix.of_apply] at ne
  induction a using Fin.addCases with
  | left l =>
    rw [Fin.append_left] at ne
    rw [frameWeight, Fin.append_left, not_imp_comm.mp (hT l i).coeff_eq_zero ne, sub_zero]
  | right j =>
    rw [Fin.append_right] at ne
    rw [frameWeight, Fin.append_right, not_imp_comm.mp (hN j i).coeff_eq_zero ne, sub_neg_eq_add,
      Nat.cast_succ]

/-- Fields with `[E, Yᵢ] = wᵢ Yᵢ` on a product tube are the columns of a homogeneous matrix of
polynomials in the normal variables, whose smooth image is the module that they generate. -/
theorem exists_anchor (β : Module.Basis (Fin e) ℝ E) {V : Opens E} {ε : ℝ} (pos : 0 < ε)
    {w : Fin n → ℕ} {Y : Fin n → E × Coord c → E × Coord c}
    (sY : ∀ i, ContDiffOn ℝ ∞ (Y i) ((V : Set E) ×ˢ Metric.ball 0 ε))
    (bracket : ∀ i, ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε,
      lieBracket ℝ euler (Y i) x = (w i : ℝ) • Y i x) :
    ∃ A : Matrix (Fin (e + c)) (Fin n) (Poly V c),
      Homogeneous (frameWeight e c) (fun i ↦ (w i : ℤ)) A ∧
        (∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, ∀ i, Y i x = ∑ a, value (A a i) x • frame β a) ∧
          ∀ (s : V), ∀ y ∈ Metric.ball (0 : Coord c) ε,
            generated Y ((s : E), y) = (imageAt A s y).map (fieldOf β ((s : E), y)) := by
  have := β.finiteDimensional_of_finite
  choose T hT eT using fun (l : Fin e) i ↦
    (exists_polynomial_coefficients pos (sY i) (bracket i)).1 (β.coord l).toContinuousLinearMap
  choose N hN eN using fun (j : Fin c) i ↦
    (exists_polynomial_coefficients pos (sY i) (bracket i)).2 j
  have split : ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, ∀ i,
      Y i x = ∑ a, value (Matrix.of (Fin.append T N) a i) x • frame β a := by
    intro x hx i
    simp only [sum_smul_frame, Matrix.of_apply, Fin.append_left, Fin.append_right]
    refine Prod.ext ?_ (funext fun j ↦ eN j i x hx)
    refine (β.sum_repr _).symm.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
    exact congrArg (· • β l) (eT l i x hx)
  refine ⟨Matrix.of (Fin.append T N), homogeneous_append hT hN, split, fun s y hy ↦ ?_⟩
  rw [generated, imageAt, Matrix.range_mulVecLin, Submodule.map_span, ← Set.range_comp]
  congr 2
  refine funext fun i ↦ (Germ.coe_eq.mpr ?_).trans
    (fieldOf_germAt β fun a ↦ smoothNear_value (Matrix.of (Fin.append T N) a i) s y).symm
  filter_upwards [(V.isOpen.prod Metric.isOpen_ball).mem_nhds ⟨s.2, hy⟩] with x hx
  exact split x hx i

/-- Theorem 3.1 in matrix form: near a point of the zero section, an Euler-invariant locally
finitely generated module tangent to the zero section is the smooth image of a homogeneous
matrix. -/
theorem exists_homogeneous_anchor [FiniteDimensional ℝ E] {F : FieldModule E c} {s₀ : E}
    (β : Module.Basis (Fin e) ℝ E) (fg : LocallyFinitelyGenerated F (s₀, 0))
    (tan : ∀ᶠ s in 𝓝 s₀, TangentAt F s)
    (inv : ∀ᶠ q in 𝓝 (s₀, (0 : Coord c)), EulerInvariantAt F q) :
    ∃ (V : Opens E) (ε : ℝ) (n : ℕ) (w : Fin n → ℕ) (A : Matrix (Fin (e + c)) (Fin n) (Poly V c)),
      s₀ ∈ V ∧ 0 < ε ∧ Homogeneous (frameWeight e c) (fun i ↦ (w i : ℤ)) A ∧
        ∀ (s : V), ∀ y ∈ Metric.ball (0 : Coord c) ε,
          F ((s : E), y) = (imageAt A s y).map (fieldOf β ((s : E), y)) := by
  obtain ⟨V, ε, n, w, Y, hs, pos, sY, bracket, gen⟩ := (euler_homogenization fg tan).mp inv
  obtain ⟨A, hA, -, image⟩ := exists_anchor β pos sY bracket
  exact ⟨V, ε, n, w, A, hs, pos, hA, fun s y hy ↦ (gen _ ⟨s.2, hy⟩).trans (image s y hy)⟩

/-- Restriction to a smaller parameter set does not change the stalks of the smooth image. -/
private theorem imageAt_shrink {V V' : Opens E} {m : ℕ} (le : V' ≤ V)
    (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V') (y : Coord c) :
    imageAt (A.map (shrink le)) s y = imageAt A ⟨s, le s.2⟩ y := by
  have same : (A.map (shrink le)).map (toGerm s y) = A.map (toGerm (⟨s, le s.2⟩ : V) y) := by
    ext1 a b
    refine (germAt_eq_iff (hf := smoothNear_value _ s y)
      (hg := smoothNear_value _ (⟨s, le s.2⟩ : V) y)).mpr ?_
    filter_upwards [(isOpen_tube V' c).mem_nhds s.2] with x hx using value_shrink le _ hx
  rw [imageAt, same, imageAt]

/-- **Resolutions of Euler-invariant modules** (Corollary 6.11). Let the module `F` be, on a tube,
the smooth image of a homogeneous matrix `A` that satisfies (H-real). Near each parameter, `A` is
the first differential of a finite graded complex with at most `c + 1` terms after its target that
is exact in every real fibre. This complex is a resolution of `F` over smooth germs if `c ≤ 3`, or
if the real fibre images are free at the nonzero normal points, or if the later differentials have
constant ranks on the unit normal sphere. -/
theorem euler_realization [FiniteDimensional ℝ E] (hc : 1 ≤ c) {F : FieldModule E c}
    (β : Module.Basis (Fin e) ℝ E) {V : Opens E} {ε : ℝ} {w₁ : Fin n → ℤ}
    {A : Matrix (Fin (e + c)) (Fin n) (Poly V c)} (hA : Homogeneous (frameWeight e c) w₁ A)
    (hr : HReal w₁ A) (gen : ∀ (s : V), ∀ y ∈ Metric.ball (0 : Coord c) ε,
      F ((s : E), y) = (imageAt A s y).map (fieldOf β ((s : E), y))) (s₀ : V) :
    ∃ (V' : Opens E) (le : V' ≤ V), (s₀ : E) ∈ V' ∧ ∃ K : GradedComplex V' c,
      K.StartsWith (frameWeight e c) w₁ (A.map (shrink le)) ∧ K.length ≤ c + 1 ∧
        (∀ s, K.FibreExact s) ∧
        (∀ (s : V'), ∀ y ∈ Metric.ball (0 : Coord c) ε, F ((s : E), y) =
          (imageAt (A.map (shrink le)) s y).map (fieldOf β ((s : E), y))) ∧
        (c ≤ 3 ∨ PuncturedFree (A.map (shrink le)) ∨ (∀ i, ConstantSphereRank (K.d (i + 1))) →
          ∀ s y, K.SmoothExact s y) := by
  obtain ⟨V', le, hs, K, st, len, -, ex⟩ := relative_graded_resolution hc A hA hr s₀
  refine ⟨V', le, hs, K, st, len, ex, fun s y hy ↦ ?_, ?_⟩
  · rw [imageAt_shrink]
    exact gen ⟨s, le s.2⟩ y hy
  · rintro (hc' | free | rank) s y
    · exact K.smoothExact hc hc' ex s y
    · exact K.smoothExact_of_puncturedFree ex st free s y
    · exact K.smoothExact_of_rank ex rank s y

/-- In normal codimension at most three, the stalks of an Euler-invariant module with a homogeneous
matrix that satisfies (H-real) have projective dimension at most `c - 1`. -/
theorem euler_projectiveDimensionLE [FiniteDimensional ℝ E] (hc : 1 ≤ c) (hc' : c ≤ 3)
    {F : FieldModule E c} (β : Module.Basis (Fin e) ℝ E) {V : Opens E} {ε : ℝ} {w₁ : Fin n → ℤ}
    {A : Matrix (Fin (e + c)) (Fin n) (Poly V c)} (hA : Homogeneous (frameWeight e c) w₁ A)
    (hr : HReal w₁ A) (gen : ∀ (s : V), ∀ y ∈ Metric.ball (0 : Coord c) ε,
      F ((s : E), y) = (imageAt A s y).map (fieldOf β ((s : E), y))) (s : V) (y : Coord c)
    (hy : y ∈ Metric.ball 0 ε) :
    CategoryTheory.HasProjectiveDimensionLE
      (ModuleCat.of (SmoothGerm ((s : E), y)) (F ((s : E), y))) (c - 1) := by
  obtain ⟨V', le, hs, -, -, dim, -⟩ := normal_model_realization hc hc' A hA hr s
  have image : CategoryTheory.HasProjectiveDimensionLE
      (ModuleCat.of (SmoothGerm ((s : E), y)) (imageAt A s y)) (c - 1) := by
    have h := dim ⟨s, hs⟩ y
    rwa [ProjectiveDimensionLE, imageAt_shrink] at h
  rw [gen s y hy]
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
    (M := ModuleCat.of (SmoothGerm ((s : E), y)) (imageAt A s y))
    (Submodule.equivMapOfInjective _ (fieldOf_injective β _) (imageAt A s y)) (c - 1)

end Resolution
