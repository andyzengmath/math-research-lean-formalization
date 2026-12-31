module

public import Resolution.Algebra.Generic
public import Resolution.Analysis.Annular
public import Resolution.Analysis.Punctured
public import Resolution.Monics.Family
public import Resolution.Relative

/-!
# Smooth realization of homogeneous resolutions

A complex of homogeneous polynomial matrices that is exact in every fibre stays exact over smooth
germs, with unchanged matrices, when the internal differentials have constant rank on the unit
normal sphere, and unconditionally in normal codimension at most three. These are Theorem 6.4 and
the first assertion of Theorem 7.2 of the paper. The other assertions of Theorem 7.2 are in
`Resolution.Main`.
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
  have unit : ∑ i, ((radius y)⁻¹ • y) i ^ 2 = 1 := Real.sqrt_eq_one.mp (radius_inv_smul hy)
  rw [← hr s _ unit, rank_valueMatrix_smul hD (inv_ne_zero (mt radius_eq_zero.mp hy))]

/-! ### Exactness off the zero section and at the zero section -/

omit [FiniteDimensional ℝ E] in
/-- Constant rank of the matrix of `Fᵢ₊₂ → Fᵢ₊₁` off the zero section gives exactness at `Fᵢ₊₁` on
germs there. -/
theorem GradedComplex.exactNear_of_rank_eq (K : GradedComplex V c) (ex : ∀ s, K.FibreExact s)
    {i r : ℕ} (hr : ∀ (s : V) (y : Coord c), y ≠ 0 →
      (valueMatrix (K.d (i + 1)) ((s : E), y)).rank = r) (s : V) {y : Coord c} (hy : y ≠ 0) :
    ExactNear (valueMatrix (K.d i)) (valueMatrix (K.d (i + 1))) ((s : E), y) := by
  refine exactNear_of_rank (r := r) (smoothMatrix_valueMatrix _ s y)
    (genericExact_valueMatrix (fun s ↦ ex s i) s y) ?_
  filter_upwards [(isOpen_tube V c).mem_nhds s.2,
    continuous_snd.continuousAt.eventually_ne (x := ((s : E), y)) hy] with x hx ne
    using hr ⟨x.1, hx⟩ x.2 ne

/-- Exactness at `Fᵢ₊₁` on germs off the zero section gives exactness on germs at every point. -/
theorem GradedComplex.exact_toGerm_of_off (K : GradedComplex V c) (ex : ∀ s, K.FibreExact s)
    {i : ℕ} (s : V) (off : ∀ y : Coord c, y ≠ 0 →
      ExactNear (valueMatrix (K.d i)) (valueMatrix (K.d (i + 1))) ((s : E), y)) (y : Coord c) :
    Function.Exact ((K.d (i + 1)).map (toGerm s y)).mulVec ((K.d i).map (toGerm s y)).mulVec := by
  refine exact_toGerm_of_exactNear (mul_eq_zero_of_exact_fibre fun s ↦ ex s i) ?_
  rcases eq_or_ne y 0 with rfl | hy
  · refine exactNear_zero_of_sphere (K.homogeneous i) (K.homogeneous (i + 1))
      (exact_of_forall_fibre (K.homogeneous (i + 1)) (K.hreal ex (i + 1)) fun s ↦ ex s i) s
      fun y hy ↦ off y ?_
    rintro rfl
    exact zero_ne_one ((radius_eq_zero.mpr rfl).symm.trans hy)
  · exact off y hy

/-! ### Minors as homogeneous polynomials -/

/-- A minor of a homogeneous matrix is a homogeneous polynomial. -/
theorem Homogeneous.exists_degree_minor {R : Type} [CommRing R] {m n r : ℕ} {w₀ : Fin m → ℤ}
    {w₁ : Fin n → ℤ} {D : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)}
    (hD : Homogeneous w₀ w₁ D) (I : Fin r → Fin m) (J : Fin r → Fin n) :
    ∃ d : ℕ, ∀ k, (minor D I J).coeff k ≠ 0 → k.degree = d := by
  have weight (k : Fin c →₀ ℕ) : Finsupp.weight (fun _ ↦ (1 : ℤ)) k = k.degree := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Finsupp.degree_eq_sum]
  have key : IsWeightedHomogeneous (fun _ ↦ (1 : ℤ)) (minor D I J)
      (∑ i, w₁ (J i) - ∑ i, w₀ (I i)) := by
    rw [minor, Matrix.det_apply']
    refine .sum _ _ _ fun σ _ ↦ ?_
    rw [← map_intCast (C : R →+* MvPolynomial (Fin c) R), ← Equiv.sum_comp σ fun i ↦ w₀ (I i),
      ← Finset.sum_sub_distrib]
    exact (IsWeightedHomogeneous.prod _ _ _ fun i _ k hk ↦ (weight k).trans (hD _ _ k hk)).C_mul _
  refine ⟨(∑ i, w₁ (J i) - ∑ i, w₀ (I i)).toNat, fun k hk ↦ ?_⟩
  rw [← key hk, weight, Int.toNat_natCast]

omit [FiniteDimensional ℝ E] in
/-- The minors of an order larger than the rank in every fibre vanish. -/
theorem minor_eq_zero_of_rank_fibre {m n r : ℕ} {D : Matrix (Fin m) (Fin n) (Poly V c)}
    (h : ∀ s : V, (D.map (fibre s)).rank < r) (I : Fin r → Fin m) (J : Fin r → Fin n) :
    minor D I J = 0 := by
  refine fibre_ext fun s ↦ ?_
  rw [← minor_map, map_zero]
  exact minor_eq_zero_of_rank_lt (h s) I J

omit [FiniteDimensional ℝ E] in
/-- Let all minors of order `r + 1` of `D` vanish, and let `B` be a combination of the values of the
matrices `minorInverse D I J`. Then `D B D = δ D`, where `δ` is the same combination of the values
of the minors `minor D I J`. -/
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

/-- In three normal variables, the complex is exact at `F₁` on germs off the zero section. -/
theorem GradedComplex.exactNear_of_three (K : GradedComplex V 3) (ex : ∀ s, K.FibreExact s)
    (s₀ : V) {y : Coord 3} (hy : y ≠ 0) :
    ExactNear (valueMatrix (K.d 0)) (valueMatrix (K.d 1)) ((s₀ : E), y) := by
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
  have near : ∀ᶠ x in 𝓝 ((s₀ : E), y), x.1 ∈ V ∧ x.2 ≠ 0 ∧
      P x = ∑ j, A j x * value (minor (K.d 1) j.1 j.2) x ∧
        Q x = ∑ j, B j x * value (minor (K.d 1) j.1 j.2) x := by
    have first : Tendsto (Prod.fst : E × Coord 3 → E) (𝓝 ((s₀ : E), y)) (𝓝 (s₀ : E)) :=
      continuous_fst.tendsto _
    filter_upwards [(isOpen_tube V 3).mem_nhds s₀.2,
      continuous_snd.continuousAt.eventually_ne (x := ((s₀ : E), y)) hy, first.eventually eq]
      with x h₁ h₂ h₃ using ⟨h₁, h₂, h₃ x.2⟩
  have smooth (a : (Fin r → Fin (K.rank 1)) × (Fin r → Fin (K.rank 2)) → E × Coord 3 → ℝ)
      (ha : ∀ j, ContDiff ℝ ∞ (a j)) :
      SmoothMatrix (fun x ↦ ∑ j, a j x • valueMatrix (minorInverse (K.d 1) j.1 j.2) x)
        ((s₀ : E), y) :=
    SmoothMatrix.sum fun j _ ↦ SmoothMatrix.smul (.of_contDiff (ha j))
      (smoothMatrix_valueMatrix _ s₀ y)
  refine exactNear_of_monics (L := valueMatrix (K.d 2)) (r := ρ)
    (smoothMatrix_valueMatrix _ s₀ y) (smoothMatrix_valueMatrix _ s₀ y) ?_
    (genericExact_valueMatrix (fun s ↦ ex s 0) s₀ y)
    (genericExact_valueMatrix (fun s ↦ ex s 1) s₀ y) ?_ sep (smooth A sA) (smooth B sB) ?_ ?_
  · filter_upwards [near] with x hx using
      valueMatrix_mul_eq_zero (mul_eq_zero_of_exact_fibre fun s ↦ ex s 1) hx.1
  · exact near.mono fun x hx ↦ hρ ⟨x.1, hx.1⟩ x.2 hx.2.1
  · filter_upwards [near] with x hx
    rw [valueMatrix_mul_sum_mul vanish _ hx.1, ← hx.2.2.1]
  · filter_upwards [near] with x hx
    rw [valueMatrix_mul_sum_mul vanish _ hx.1, ← hx.2.2.2]

/-! ### The realization theorems -/

/-- Constant rank of the matrix of `Fᵢ₊₂ → Fᵢ₊₁` on the unit normal sphere gives exactness on germs
at `Fᵢ₊₁`, at every point of the tube. No condition is imposed on the other differentials. -/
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

/-- The first assertion of Theorem 7.2: in normal codimension at most three every fibrewise exact
homogeneous complex stays exact over smooth germs, at every point of the tube. -/
theorem GradedComplex.smoothExact (hc : c ≤ 3) (K : GradedComplex V c)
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
