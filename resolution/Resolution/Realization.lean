module

public import Resolution.Algebra.Generic
public import Resolution.Analysis.Origin
public import Resolution.Analysis.Punctured
public import Resolution.Monics.Family
public import Resolution.Relative

/-!
# Smooth realization of homogeneous resolutions

A complex of homogeneous polynomial matrices that is exact in every fibre stays exact over smooth
germs, with unchanged matrices, when the internal differentials have constant rank on the unit
normal sphere, and unconditionally in normal codimension at most three. These are Theorems 6.4 and
7.2 of the paper.
-/

@[expose] public section

noncomputable section

open Filter Topology MvPolynomial TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : Opens E}
  {c : ℕ}

/-- The matrix `D` has constant rank on `V` times the unit normal sphere. -/
def ConstantSphereRank {m n : ℕ} (D : Matrix (Fin m) (Fin n) (Poly V c)) : Prop :=
  ∃ r : ℕ, ∀ (s : V) (y : Coord c), ∑ i, y i ^ 2 = 1 → (valueMatrix D ((s : E), y)).rank = r

/-! ### Constant rank along rays -/

omit [FiniteDimensional ℝ E] in
/-- A homogeneous matrix has the same rank at all points of a punctured line through the origin of
the normal space. -/
theorem rank_valueMatrix_smul {m n : ℕ} {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ}
    {D : Matrix (Fin m) (Fin n) (Poly V c)} (hD : Homogeneous w₀ w₁ D) {t : ℝ} (ht : t ≠ 0) (s : E)
    (y : Coord c) : (valueMatrix D (s, t • y)).rank = (valueMatrix D (s, y)).rank := by
  have eq : valueMatrix D (s, t • y) = Matrix.diagonal (fun i ↦ t ^ (-w₀ i)) *
      (valueMatrix D (s, y) * Matrix.diagonal fun j ↦ t ^ w₁ j) := by
    ext i j
    rw [valueMatrix_dilate hD, Matrix.diagonal_mul, Matrix.mul_diagonal, sub_eq_neg_add,
      zpow_add₀ ht]
    ring
  have unit {n : ℕ} (w : Fin n → ℤ) : IsUnit (Matrix.diagonal fun i ↦ t ^ w i).det := by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ ht).isUnit
  rw [eq, Matrix.rank_mul_eq_right_of_isUnit_det _ _ (unit fun i ↦ -w₀ i),
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ (unit w₁)]

omit [FiniteDimensional ℝ E] in
/-- Constant rank on the unit normal sphere is constant rank off the zero section. -/
theorem ConstantSphereRank.exists_rank_eq {m n : ℕ} {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ}
    {D : Matrix (Fin m) (Fin n) (Poly V c)} (h : ConstantSphereRank D) (hD : Homogeneous w₀ w₁ D) :
    ∃ r : ℕ, ∀ (s : V) (y : Coord c), y ≠ 0 → (valueMatrix D ((s : E), y)).rank = r := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, fun s y hy ↦ ?_⟩
  have pos : radius y ≠ 0 := fun h ↦ hy (radius_eq_zero.mp h)
  have unit : ∑ i, ((radius y)⁻¹ • y) i ^ 2 = 1 := by
    have one : radius ((radius y)⁻¹ • y) = 1 := by
      have nonneg : 0 ≤ (radius y)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
      rw [radius_smul nonneg, inv_mul_cancel₀ pos]
    exact Real.sqrt_eq_one.mp one
  rw [← hr s _ unit, rank_valueMatrix_smul hD (inv_ne_zero pos)]

/-! ### Exactness off the zero section and at the zero section -/

omit [FiniteDimensional ℝ E] in
/-- Constant rank of `dᵢ₊₂` off the zero section gives exactness at `Fᵢ₊₁` on germs there, with a
passive parameter. -/
theorem GradedComplex.exactNear_of_rank_eq (K : GradedComplex V c) (ex : ∀ s, K.FibreExact s)
    {i r : ℕ} (hr : ∀ (s : V) (y : Coord c), y ≠ 0 →
      (valueMatrix (K.d (i + 1)) ((s : E), y)).rank = r) (s : V) {y : Coord c} (hy : y ≠ 0) :
    ExactNear (fun x : (E × Coord c) × ℝ ↦ valueMatrix (K.d i) x.1)
      (fun x ↦ valueMatrix (K.d (i + 1)) x.1) (((s : E), y), 0) := by
  refine exactNear_of_rank (r := r) ((smoothMatrix_valueMatrix _ s y).comp_fst 0)
    ((genericExact_valueMatrix (fun s ↦ ex s i) s y).comp_fst 0) ?_
  have inside : ∀ᶠ x in 𝓝 ((s : E), y), x.1 ∈ V := (isOpen_tube V c).mem_nhds s.2
  have near : ∀ᶠ x in 𝓝 ((s : E), y), x.1 ∈ V ∧ x.2 ≠ 0 :=
    inside.and (continuous_snd.continuousAt.eventually_ne (x := ((s : E), y)) hy)
  have first : Tendsto (Prod.fst : (E × Coord c) × ℝ → E × Coord c) (𝓝 (((s : E), y), 0))
      (𝓝 ((s : E), y)) := continuous_fst.tendsto _
  filter_upwards [first.eventually near] with x hx using hr ⟨x.1.1, hx.1⟩ x.1.2 hx.2

/-- Exactness at `Fᵢ₊₁` on germs off the zero section, with a passive parameter, gives exactness on
germs at every point. -/
theorem GradedComplex.exact_toGerm_of_off (K : GradedComplex V c) (ex : ∀ s, K.FibreExact s)
    {i : ℕ} (s : V) (off : ∀ y : Coord c, y ≠ 0 →
      ExactNear (fun x : (E × Coord c) × ℝ ↦ valueMatrix (K.d i) x.1)
        (fun x ↦ valueMatrix (K.d (i + 1)) x.1) (((s : E), y), 0)) (y : Coord c) :
    Function.Exact ((K.d (i + 1)).map (toGerm s y)).mulVec ((K.d i).map (toGerm s y)).mulVec := by
  refine exact_toGerm_of_exactNear (mul_eq_zero_of_exact fun s ↦ ex s i) ?_
  by_cases hy : y = 0
  · subst hy
    exact exactNear_zero (K.homogeneous i) (K.homogeneous (i + 1)) (fun s ↦ ex s i)
      (K.hreal ex (i + 1)) s off
  · exact (off y hy).of_comp_fst

/-! ### Minors as homogeneous polynomials -/

/-- The degrees of the monomials of a product of homogeneous polynomials add up. -/
private theorem degree_of_coeff_prod {R ι : Type} [CommRing R] (s : Finset ι)
    (f : ι → MvPolynomial (Fin c) R) (z : ι → ℤ)
    (h : ∀ i ∈ s, ∀ k, (f i).coeff k ≠ 0 → (k.degree : ℤ) = z i) :
    ∀ k, (∏ i ∈ s, f i).coeff k ≠ 0 → (k.degree : ℤ) = ∑ i ∈ s, z i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k hk
    have : k = 0 := by
      by_contra ne
      exact hk (by simp [coeff_one, ne])
    simp [this]
  | insert i s hi ih =>
    intro k hk
    rw [Finset.prod_insert hi, coeff_mul] at hk
    obtain ⟨⟨k₁, k₂⟩, mem, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    have sum := Finset.HasAntidiagonal.mem_antidiagonal.mp mem
    have first := h i (Finset.mem_insert_self i s) k₁ (left_ne_zero_of_mul ne)
    have second := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)) k₂ (right_ne_zero_of_mul ne)
    rw [Finset.sum_insert hi, ← first, ← second, ← sum]
    simp

/-- A minor of a homogeneous matrix is a homogeneous polynomial. -/
theorem Homogeneous.exists_degree_minor {R : Type} [CommRing R] {m n r : ℕ} {w₀ : Fin m → ℤ}
    {w₁ : Fin n → ℤ} {D : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)}
    (hD : Homogeneous w₀ w₁ D) (I : Fin r → Fin m) (J : Fin r → Fin n) :
    ∃ d : ℕ, ∀ k, (minor D I J).coeff k ≠ 0 → k.degree = d := by
  have key : ∀ k, (minor D I J).coeff k ≠ 0 → (k.degree : ℤ) = ∑ i, w₁ (J i) - ∑ i, w₀ (I i) := by
    intro k hk
    rw [minor, Matrix.det_apply', coeff_sum] at hk
    obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [← map_intCast (C : R →+* MvPolynomial (Fin c) R), coeff_C_mul] at hσ
    rw [degree_of_coeff_prod Finset.univ _ (fun i ↦ w₁ (J i) - w₀ (I (σ i)))
      (fun i _ ↦ hD (I (σ i)) (J i)) k (right_ne_zero_of_mul hσ), Finset.sum_sub_distrib,
      Equiv.sum_comp σ fun i ↦ w₀ (I i)]
  exact ⟨(∑ i, w₁ (J i) - ∑ i, w₀ (I i)).toNat, fun k hk ↦ by have := key k hk; lia⟩

omit [FiniteDimensional ℝ E] in
/-- The minors of an order larger than the rank in every fibre vanish. -/
theorem minor_eq_zero_of_rank_fibre {m n r : ℕ} {D : Matrix (Fin m) (Fin n) (Poly V c)}
    (h : ∀ s : V, (D.map (fibre s)).rank < r) (I : Fin r → Fin m) (J : Fin r → Fin n) :
    minor D I J = 0 := by
  refine fibre_ext fun s ↦ ?_
  rw [← minor_map, map_zero]
  exact minor_eq_zero_of_rank_lt (h s) I J

omit [FiniteDimensional ℝ E] in
/-- A combination of generalized inverses attached to minors acts through the same combination of
the minors. -/
theorem valueMatrix_mul_sum_mul {m n r : ℕ} {D : Matrix (Fin m) (Fin n) (Poly V c)}
    (h : ∀ (I : Fin (r + 1) → Fin m) (J : Fin (r + 1) → Fin n), minor D I J = 0)
    (a : (Fin r → Fin m) × (Fin r → Fin n) → ℝ) {x : E × Coord c} (hx : x.1 ∈ V) :
    valueMatrix D x * (∑ j, a j • valueMatrix (minorInverse D j.1 j.2) x) * valueMatrix D x =
      (∑ j, a j * value (minor D j.1 j.2) x) • valueMatrix D x := by
  rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← valueMatrix_mul _ _ hx, ← valueMatrix_mul _ _ hx,
    mul_minorInverse_mul D j.1 j.2 h, mul_smul]
  congr 1
  ext p q
  exact value_mul hx

/-- In three normal variables, the complex is exact at `F₁` on germs off the zero section, with a
passive parameter. -/
theorem GradedComplex.exactNear_of_three (K : GradedComplex V 3) (ex : ∀ s, K.FibreExact s)
    (s₀ : V) {y : Coord 3} (hy : y ≠ 0) :
    ExactNear (fun x : (E × Coord 3) × ℝ ↦ valueMatrix (K.d 0) x.1)
      (fun x ↦ valueMatrix (K.d 1) x.1) (((s₀ : E), y), 0) := by
  set r := ((K.d 1).map (fibre s₀)).rank with hr
  have vanish : ∀ (I : Fin (r + 1) → Fin (K.rank 1)) (J : Fin (r + 1) → Fin (K.rank 2)),
      minor (K.d 1) I J = 0 := fun I J ↦
    minor_eq_zero_of_rank_fibre
      (fun s ↦ by rw [K.rank_fibre_eq ex 1 s s₀]; exact Nat.lt_succ_self r) I J
  obtain ⟨u, v, P, Q, A, B, sep, sA, sB, eq⟩ := exists_separated_combinations
    (fun j : (Fin r → Fin (K.rank 1)) × (Fin r → Fin (K.rank 2)) ↦ minor (K.d 1) j.1 j.2)
    (fun j ↦ (K.homogeneous 1).exists_degree_minor j.1 j.2) s₀ fun p hp ↦ by
      obtain ⟨I, J, h⟩ := exists_minor_not_dvd (fun i ↦ (K.d i).map (fibre s₀)) K.rank_eq_zero
        (ex s₀) hp le_rfl
      exact ⟨(I, J), by rwa [← minor_map]⟩
  obtain ⟨ρ, hρ⟩ := K.exists_rank_eq ex (i := 2) le_rfl
  have near : ∀ᶠ x in 𝓝 (((s₀ : E), y), (0 : ℝ)), x.1.1 ∈ V ∧ x.1.2 ≠ 0 ∧
      ∀ y', P (x.1.1, y') = ∑ j, A j (x.1.1, y') * value (minor (K.d 1) j.1 j.2) (x.1.1, y') ∧
        Q (x.1.1, y') = ∑ j, B j (x.1.1, y') * value (minor (K.d 1) j.1 j.2) (x.1.1, y') := by
    have first : Tendsto (fun x : (E × Coord 3) × ℝ ↦ x.1.1) (𝓝 (((s₀ : E), y), 0)) (𝓝 (s₀ : E)) :=
      (continuous_fst.comp continuous_fst).tendsto _
    have second : ContinuousAt (fun x : (E × Coord 3) × ℝ ↦ x.1.2) (((s₀ : E), y), 0) :=
      (continuous_snd.comp continuous_fst).continuousAt
    filter_upwards [first.eventually (V.isOpen.mem_nhds s₀.2), second.eventually_ne hy,
      first.eventually eq] with x h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩
  have smooth (a : (Fin r → Fin (K.rank 1)) × (Fin r → Fin (K.rank 2)) → E × Coord 3 → ℝ)
      (ha : ∀ j, ContDiff ℝ ∞ (a j)) :
      SmoothMatrix (fun x : (E × Coord 3) × ℝ ↦
        ∑ j, a j x.1 • valueMatrix (minorInverse (K.d 1) j.1 j.2) x.1) (((s₀ : E), y), 0) :=
    SmoothMatrix.sum fun j _ ↦ SmoothMatrix.smul
      (.of_contDiff ((ha j).comp contDiff_fst)) ((smoothMatrix_valueMatrix _ s₀ y).comp_fst 0)
  refine exactNear_of_monics (L := fun x ↦ valueMatrix (K.d 2) x.1) (r := ρ)
    ((smoothMatrix_valueMatrix _ s₀ y).comp_fst 0) ((smoothMatrix_valueMatrix _ s₀ y).comp_fst 0)
    ?_ ((genericExact_valueMatrix (fun s ↦ ex s 0) s₀ y).comp_fst 0)
    ((genericExact_valueMatrix (fun s ↦ ex s 1) s₀ y).comp_fst 0) ?_ sep.comp_fst (smooth A sA)
    (smooth B sB) ?_ ?_
  · filter_upwards [near] with x hx
    rw [← valueMatrix_mul _ _ hx.1, mul_eq_zero_of_exact fun s ↦ ex s 1]
    ext i j
    simp [valueMatrix, value]
  · exact near.mono fun x hx ↦ hρ ⟨x.1.1, hx.1⟩ x.1.2 hx.2.1
  · filter_upwards [near] with x hx
    rw [valueMatrix_mul_sum_mul vanish _ hx.1, ← (hx.2.2 x.1.2).1]
  · filter_upwards [near] with x hx
    rw [valueMatrix_mul_sum_mul vanish _ hx.1, ← (hx.2.2 x.1.2).2]

/-! ### The realization theorems -/

/-- Constant rank of `dᵢ₊₂` on the unit normal sphere gives exactness on germs at `Fᵢ₊₁`, at every
point of the tube. No condition is imposed on the other differentials. -/
theorem GradedComplex.smoothExact_term (K : GradedComplex V c) (ex : ∀ s, K.FibreExact s) {i : ℕ}
    (rank : ConstantSphereRank (K.d (i + 1))) (s : V) (y : Coord c) :
    Function.Exact ((K.d (i + 1)).map (toGerm s y)).mulVec ((K.d i).map (toGerm s y)).mulVec := by
  obtain ⟨r, hr⟩ := rank.exists_rank_eq (K.homogeneous (i + 1))
  exact K.exact_toGerm_of_off ex s (fun y hy ↦ K.exactNear_of_rank_eq ex hr s hy) y

/-- Theorem 6.4: constant internal ranks on the unit normal sphere give smooth exactness, without
any condition on the rank of the first differential. -/
theorem GradedComplex.smoothExact_of_rank (K : GradedComplex V c) (ex : ∀ s, K.FibreExact s)
    (rank : ∀ i, ConstantSphereRank (K.d (i + 1))) (s : V) (y : Coord c) : K.SmoothExact s y :=
  fun i ↦ K.smoothExact_term ex (rank i) s y

/-- Theorem 7.2: in normal codimension at most three every fibrewise exact homogeneous complex
stays exact over smooth germs, at every point of the tube. -/
theorem GradedComplex.smoothExact (hc : 1 ≤ c) (hc' : c ≤ 3) (K : GradedComplex V c)
    (ex : ∀ s, K.FibreExact s) (s : V) (y : Coord c) : K.SmoothExact s y := by
  intro i
  refine K.exact_toGerm_of_off ex s (fun y hy ↦ ?_) y
  by_cases hi : c ≤ i + 1 + 1
  · obtain ⟨r, hr⟩ := K.exists_rank_eq ex hi
    exact K.exactNear_of_rank_eq ex hr s hy
  · obtain rfl : c = 3 := by lia
    obtain rfl : i = 0 := by lia
    exact K.exactNear_of_three ex s hy

end Resolution
