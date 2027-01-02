module

public import Resolution.Algebra.Minors
public import Resolution.Analysis.Polar
public import Resolution.Analysis.Taylor
public import Resolution.Realization
import Resolution.Analysis.Dilation
import Resolution.Analysis.Sphere
import Resolution.Freeness
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Generalized inverses off the zero section and normally flat right-hand sides

Let `D` be a homogeneous matrix of polynomials in the normal variables `y` whose coefficients are
smooth functions of a parameter `s ∈ V`. Suppose that the real matrix `D(s, θ)` has the same rank
for all `s` and all unit vectors `θ`.

* `IsRadialInverse D G` says that the matrix-valued function `G` is smooth for `y ≠ 0`, satisfies
  `D G D = D`, and has derivatives that are bounded by negative powers of the Euclidean norm `|y|`.
* `exists_isRadialInverse` (Lemma 6.2) shows that such a function exists. The explicit function is
  `radialInverse`.
* `IsRadialInverse.exists_normallyFlat_solution` (Lemma 6.3) solves the system `D u = R` for a
  normally flat right-hand side `R` whose values for `y ≠ 0` are in the images of the real matrices.
  The solution is `G R`, extended by zero to the zero section. It is smooth and normally flat.

For the unit vectors `G` is given by `pinv`, a formula in the minors of `D`. The weights extend it
to all `y ≠ 0` such that its entries are homogeneous in `y`. So the derivatives of `G` at `(s, y)`
are bounded by a power of `|y|` times the derivatives at the unit vector `y / |y|`, which are
bounded for the parameters in a compact set. By the Leibniz rule every derivative of `G R` tends to
zero faster than every power of `|y|` as `y → 0`. A function that vanishes on the zero section, is
smooth elsewhere, and has derivatives at most of the order of the square of the distance to each
point of the zero section is smooth, and its derivatives vanish on the zero section.
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace Set
open scoped ContDiff Matrix
open Submersion.Division (FlatAlong)

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c m n : ℕ}

/-! ### Homogeneous functions off the zero section -/

/-- The dilation of the normal variables by a number `t ≠ 0`. -/
private def dilation {t : ℝ} (ht : t ≠ 0) : (E × Coord c) ≃L[ℝ] (E × Coord c) :=
  (ContinuousLinearEquiv.refl ℝ E).prodCongr (ContinuousLinearEquiv.smulLeft (Units.mk0 t ht))

private theorem norm_dilation_le {t : ℝ} (ht : 0 < t) :
    ‖((dilation ht.ne' : (E × Coord c) ≃L[ℝ] (E × Coord c)) :
      (E × Coord c) →L[ℝ] (E × Coord c))‖ ≤ max 1 t := by
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (le_max_left _ _)) fun x ↦ ?_
  change ‖(x.1, t • x.2)‖ ≤ _
  rw [Prod.norm_mk, norm_smul, Real.norm_of_nonneg ht.le]
  refine max_le ?_ ?_
  · calc ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
      _ ≤ max 1 t * ‖x‖ := le_mul_of_one_le_left (norm_nonneg x) (le_max_left _ _)
  · exact mul_le_mul (le_max_right _ _) (norm_snd_le x) (norm_nonneg _)
      (zero_le_one.trans (le_max_left _ _))

/-- The derivatives of a function that is homogeneous of degree `p` in the normal variables are
bounded by those at a dilated point. -/
private theorem norm_iteratedFDeriv_le_of_homogeneous {f : E × Coord c → ℝ} {p : ℤ}
    (hom : ∀ t : ℝ, 0 < t → ∀ x : E × Coord c, f (x.1, t • x.2) = t ^ p * f x) (k : ℕ) {t : ℝ}
    (ht : 0 < t) {x : E × Coord c} (smooth : ContDiffAt ℝ k f x) :
    ‖iteratedFDeriv ℝ k f x‖ ≤
      t ^ p * max 1 t⁻¹ ^ k * ‖iteratedFDeriv ℝ k f (x.1, t⁻¹ • x.2)‖ := by
  let L : (E × Coord c) ≃L[ℝ] (E × Coord c) := dilation (inv_ne_zero ht.ne')
  have eq : f ∘ L = t⁻¹ ^ p • f := funext fun z ↦ hom t⁻¹ (inv_pos.mpr ht) z
  have derivative := L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (L x)) k
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, eq,
    iteratedFDeriv_const_smul_apply smooth] at derivative
  have bound := congrArg norm derivative
  have le := (iteratedFDeriv ℝ k f (L x)).norm_compContinuousLinearMap_le
    fun _ ↦ (L : (E × Coord c) →L[ℝ] (E × Coord c))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at le
  have pos : 0 < t ^ p := zpow_pos ht p
  calc ‖iteratedFDeriv ℝ k f x‖
      = t ^ p * ‖t⁻¹ ^ p • iteratedFDeriv ℝ k f x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (inv_nonneg.mpr ht.le) p), inv_zpow,
          mul_inv_cancel_left₀ pos.ne']
    _ ≤ t ^ p * (‖iteratedFDeriv ℝ k f (L x)‖ * max 1 t⁻¹ ^ k) := by
        rw [bound]
        refine mul_le_mul_of_nonneg_left (le.trans ?_) pos.le
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_dilation_le (inv_pos.mpr ht)) k) (norm_nonneg _)
    _ = _ := by
        rw [mul_assoc, mul_comm (max 1 t⁻¹ ^ k)]
        rfl

/-- On a bounded interval of positive numbers a power with an exponent between `-P` and `P` and the
powers of the maximum of `1` and the inverse are bounded by a power of the inverse. -/
private theorem zpow_mul_max_pow_le {A : ℝ} (hA : 1 ≤ A) {t : ℝ} (ht : 0 < t) (tA : t ≤ A) {p : ℤ}
    {P : ℕ} (hp : p.natAbs ≤ P) (k : ℕ) :
    t ^ p * max 1 t⁻¹ ^ k ≤ A ^ (2 * P + k) * t⁻¹ ^ (P + k) := by
  have first : t ^ p ≤ A ^ (2 * P) * t⁻¹ ^ P := by
    obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = p + P := ⟨(p + P).toNat, by omega⟩
    have eq : t ^ p = t ^ q * t⁻¹ ^ P := by
      rw [inv_pow, ← zpow_natCast, ← zpow_natCast, hq, zpow_add₀ ht.ne', mul_assoc,
        mul_inv_cancel₀ (zpow_ne_zero _ ht.ne'), mul_one]
    rw [eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (pow_le_pow_left₀ ht.le tA q).trans (pow_le_pow_right₀ hA (by omega))
  have second : max 1 t⁻¹ ≤ A * t⁻¹ := by
    refine max_le ?_ ?_
    · rw [← div_eq_mul_inv, one_le_div ht]
      exact tA
    · exact le_mul_of_one_le_left (inv_nonneg.mpr ht.le) hA
  calc t ^ p * max 1 t⁻¹ ^ k
      ≤ A ^ (2 * P) * t⁻¹ ^ P * (A * t⁻¹) ^ k :=
        mul_le_mul first (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) second k)
          (by positivity) (by positivity)
    _ = A ^ (2 * P + k) * t⁻¹ ^ (P + k) := by rw [mul_pow, pow_add, pow_add]; ring

/-! ### The generalized inverse -/

/-- The matrix-valued function `G` is a generalized inverse of the polynomial matrix `D` on the
punctured tube over `V`: it is smooth there, `D G D = D`, and its derivatives of every order are
bounded by a constant times a negative power of the Euclidean norm `|y|` on `{0 < |y| < ε}`, for the
parameters in a compact subset of `V`. The constant and the exponent may depend on the compact
subset, on the order of the derivative and on `ε`. The derivative of order `k` contains all mixed
partial derivatives of total order `k` in the parameters and in the normal variables. -/
structure IsRadialInverse (D : Matrix (Fin m) (Fin n) (Poly V c))
    (G : E × Coord c → Matrix (Fin n) (Fin m) ℝ) : Prop where
  /-- The entries of `G` are smooth off the zero section. -/
  contDiffOn : ∀ b a, ContDiffOn ℝ ∞ (fun x ↦ G x b a) {x | x.1 ∈ V ∧ x.2 ≠ 0}
  /-- `G` is a generalized inverse of `D` off the zero section. -/
  mul_mul_cancel : ∀ x : E × Coord c, x.1 ∈ V → x.2 ≠ 0 →
    valueMatrix D x * G x * valueMatrix D x = valueMatrix D x
  /-- Every derivative of `G` is bounded by a negative power of `|y|`. -/
  bound : ∀ K : Set E, IsCompact K → K ⊆ V → ∀ (k : ℕ) (ε : ℝ), ∃ (C : ℝ) (N : ℕ), 0 < C ∧
    ∀ s ∈ K, ∀ y : Coord c, 0 < radius y → radius y < ε → ∀ b a,
      ‖iteratedFDeriv ℝ k (fun x ↦ G x b a) (s, y)‖ ≤ C * (radius y)⁻¹ ^ N

/-- The generalized inverse of a homogeneous matrix `D` of rank `r` off the zero section: the
generalized inverse of `D(s, θ)` for the unit vectors `θ`, extended to the vectors `y = t θ` with
`t > 0` by the powers of `t` that the weights prescribe. -/
def radialInverse (w₀ : Fin m → ℤ) (w₁ : Fin n → ℤ) (D : Matrix (Fin m) (Fin n) (Poly V c)) (r : ℕ)
    (x : E × Coord c) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun b a ↦
    radius x.2 ^ (w₀ a - w₁ b) * pinv r (valueMatrix D (x.1, (radius x.2)⁻¹ • x.2)) b a

variable {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ} {D : Matrix (Fin m) (Fin n) (Poly V c)} {r : ℕ}

private theorem radius_pos {y : Coord c} (hy : y ≠ 0) : 0 < radius y :=
  (radius_nonneg y).lt_of_ne' (mt radius_eq_zero.mp hy)

/-- The entries of the generalized inverse are homogeneous in the normal variables. -/
theorem radialInverse_smul {t : ℝ} (ht : 0 < t) (x : E × Coord c) (b : Fin n) (a : Fin m) :
    radialInverse w₀ w₁ D r (x.1, t • x.2) b a =
      t ^ (w₀ a - w₁ b) * radialInverse w₀ w₁ D r x b a := by
  have direction : (radius (t • x.2))⁻¹ • t • x.2 = (radius x.2)⁻¹ • x.2 := by
    rw [radius_smul ht.le, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ ht.ne', one_mul]
  change radius (t • x.2) ^ (w₀ a - w₁ b) *
    pinv r (valueMatrix D (x.1, (radius (t • x.2))⁻¹ • t • x.2)) b a = _
  rw [direction, radius_smul ht.le, mul_zpow, mul_assoc]
  rfl

/-- The generalized inverse is smooth off the zero section. -/
private theorem smoothMatrix_radialInverse
    (rank : ∀ (s : V) (y : Coord c), ∑ i, y i ^ 2 = 1 → (valueMatrix D ((s : E), y)).rank = r)
    {x : E × Coord c} (hs : x.1 ∈ V) (hx : x.2 ≠ 0) :
    SmoothMatrix (radialInverse w₀ w₁ D r) x := by
  have ne : radius x.2 ≠ 0 := (radius_pos hx).ne'
  have direction : SmoothNear (fun x : E × Coord c ↦ (x.1, (radius x.2)⁻¹ • x.2)) x :=
    (SmoothNear.of_contDiff contDiff_fst).prodMk
      (((smoothNear_radius hx).inv ne).smul (.of_contDiff contDiff_snd))
  have smooth : SmoothMatrix (fun x : E × Coord c ↦
      valueMatrix D (x.1, (radius x.2)⁻¹ • x.2)) x := fun i j ↦
    SmoothNear.comp (q := fun x : E × Coord c ↦ (x.1, (radius x.2)⁻¹ • x.2))
      (smoothMatrix_valueMatrix D ⟨x.1, hs⟩ ((radius x.2)⁻¹ • x.2) i j) direction
  have inverse := smooth.pinv (rank ⟨x.1, hs⟩ _ (Real.sqrt_eq_one.mp (radius_inv_smul hx)))
  exact fun b a ↦ ((smoothNear_radius hx).zpow ne _).mul (inverse b a)

private theorem radialInverse_mul_mul_cancel (hD : Homogeneous w₀ w₁ D)
    (rank : ∀ (s : V) (y : Coord c), ∑ i, y i ^ 2 = 1 → (valueMatrix D ((s : E), y)).rank = r)
    {x : E × Coord c} (hs : x.1 ∈ V) (hx : x.2 ≠ 0) :
    valueMatrix D x * radialInverse w₀ w₁ D r x * valueMatrix D x = valueMatrix D x := by
  have pos := radius_pos hx
  have cancel := mul_pinv_mul (rank ⟨x.1, hs⟩ _ (Real.sqrt_eq_one.mp (radius_inv_smul hx)))
  have entry (i : Fin m) (j : Fin n) : valueMatrix D x i j = radius x.2 ^ (w₁ j - w₀ i) *
      valueMatrix D (x.1, (radius x.2)⁻¹ • x.2) i j := by
    rw [← valueMatrix_dilate hD, smul_inv_smul₀ pos.ne']
  ext i j
  rw [entry i j, ← congrFun (congrFun cancel i) j]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have weights : w₁ j - w₀ i = (w₁ b - w₀ i) + (w₀ a - w₁ b) + (w₁ j - w₀ a) := by ring
  rw [entry i b, entry a j, weights, zpow_add₀ pos.ne', zpow_add₀ pos.ne']
  simp only [radialInverse, Matrix.of_apply]
  ring

private theorem exists_bound_radialInverse
    (rank : ∀ (s : V) (y : Coord c), ∑ i, y i ^ 2 = 1 → (valueMatrix D ((s : E), y)).rank = r)
    {K : Set E} (compact : IsCompact K) (sub : K ⊆ V) (k : ℕ) (ε : ℝ) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ s ∈ K, ∀ y : Coord c, 0 < radius y → radius y < ε → ∀ b a,
      ‖iteratedFDeriv ℝ k (fun x ↦ radialInverse w₀ w₁ D r x b a) (s, y)‖ ≤
        C * (radius y)⁻¹ ^ N := by
  have smooth {x : E × Coord c} (hs : x.1 ∈ V) (hx : x.2 ≠ 0) (b : Fin n) (a : Fin m) :
      ContDiffAt ℝ ∞ (fun x ↦ radialInverse w₀ w₁ D r x b a) x :=
    (smoothMatrix_radialInverse rank hs hx b a).contDiffAt
  -- the exponents and the derivatives on the unit sphere are bounded
  obtain ⟨P, hP⟩ := Finite.exists_le fun i : Fin n × Fin m ↦ (w₀ i.2 - w₁ i.1).natAbs
  have sphere (i : Fin n × Fin m) : ∃ M : ℝ, ∀ x ∈ K ×ˢ {y : Coord c | radius y = 1},
      ‖iteratedFDeriv ℝ k (fun x ↦ radialInverse w₀ w₁ D r x i.1 i.2) x‖ ≤ M := by
    refine (compact.prod isCompact_sphere).exists_bound_of_continuousOn fun x hx ↦ ?_
    have ne : x.2 ≠ 0 := fun h ↦ one_ne_zero (hx.2.symm.trans (radius_eq_zero.mpr h))
    exact ((smooth (sub hx.1) ne i.1 i.2).iteratedFDeriv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  choose M hM using sphere
  obtain ⟨M₀, hM₀⟩ := Finite.exists_le M
  have one : 1 ≤ max 1 ε := le_max_left _ _
  refine ⟨max 1 ε ^ (2 * P + k) * max 1 M₀, P + k, by positivity, fun s hs y pos lt b a ↦ ?_⟩
  have hy : y ≠ 0 := mt radius_eq_zero.mpr pos.ne'
  have scaled := norm_iteratedFDeriv_le_of_homogeneous (p := w₀ a - w₁ b)
    (fun t ht x ↦ radialInverse_smul ht x b a) k pos
    ((smooth (x := (s, y)) (sub hs) hy b a).of_le (by simp))
  have unit : ‖iteratedFDeriv ℝ k (fun x ↦ radialInverse w₀ w₁ D r x b a)
      (s, (radius y)⁻¹ • y)‖ ≤ max 1 M₀ :=
    (hM (b, a) _ ⟨hs, radius_inv_smul hy⟩).trans ((hM₀ (b, a)).trans (le_max_right _ _))
  have factor := zpow_mul_max_pow_le one pos (lt.le.trans (le_max_right _ _)) (hP (b, a)) k
  calc _ ≤ _ := scaled
    _ ≤ max 1 ε ^ (2 * P + k) * (radius y)⁻¹ ^ (P + k) * max 1 M₀ :=
      mul_le_mul factor unit (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **Lemma 6.2 of the paper, with the explicit inverse.** Let `D` be a homogeneous polynomial
matrix whose real matrices have the rank `r` at all points `(s, θ)` with `s ∈ V` and `|θ| = 1`. Then
`radialInverse w₀ w₁ D r` is a generalized inverse of `D` off the zero section, and its derivatives
are bounded by negative powers of `|y|`. -/
theorem isRadialInverse_radialInverse (hD : Homogeneous w₀ w₁ D)
    (rank : ∀ (s : V) (y : Coord c), ∑ i, y i ^ 2 = 1 → (valueMatrix D ((s : E), y)).rank = r) :
    IsRadialInverse D (radialInverse w₀ w₁ D r) where
  contDiffOn b a _ hx :=
    (smoothMatrix_radialInverse rank hx.1 hx.2 b a).contDiffAt.contDiffWithinAt
  mul_mul_cancel _ hs hx := radialInverse_mul_mul_cancel hD rank hs hx
  bound _ compact sub k ε := exists_bound_radialInverse rank compact sub k ε

/-- **Lemma 6.2 of the paper.** Let `D` be a homogeneous polynomial matrix whose real matrices have
constant rank on `V` times the unit normal sphere. Then there is a matrix-valued function `G` that
is smooth on the punctured tube, satisfies `D G D = D` there, and whose derivatives of every order
are bounded by negative powers of `|y|` for `0 < |y| < ε` and for the parameters in a compact subset
of `V`. The case `c = 1`, in which the sphere consists of two points, is included. -/
theorem exists_isRadialInverse (hD : Homogeneous w₀ w₁ D) (rank : ConstantSphereRank D) :
    ∃ G, IsRadialInverse D G :=
  let ⟨_, hr⟩ := rank
  ⟨_, isRadialInverse_radialInverse hD hr⟩

/-- **Lemma 6.2 of the paper for rank zero.** A homogeneous polynomial matrix whose real matrices
vanish on `V` times the unit normal sphere is zero, and the zero matrix is a generalized inverse
with the properties of the lemma. The normal space has positive dimension. -/
theorem eq_zero_and_isRadialInverse_zero (hc : 1 ≤ c) (hD : Homogeneous w₀ w₁ D)
    (rank : ∀ (s : V) (y : Coord c), ∑ i, y i ^ 2 = 1 → (valueMatrix D ((s : E), y)).rank = 0) :
    D = 0 ∧ IsRadialInverse D fun _ ↦ 0 := by
  have vanish (x : E × Coord c) (hs : x.1 ∈ V) (hx : x.2 ≠ 0) : valueMatrix D x = 0 := by
    have lt := (rank ⟨x.1, hs⟩ _ (Real.sqrt_eq_one.mp (radius_inv_smul hx))).trans_lt one_pos
    ext i j
    have zero := minor_eq_zero_of_rank_lt lt (fun _ ↦ i) fun _ ↦ j
    rw [minor, Matrix.det_fin_one, Matrix.submatrix_apply] at zero
    have entry := valueMatrix_dilate hD (radius x.2) x.1 ((radius x.2)⁻¹ • x.2) i j
    rw [smul_inv_smul₀ (radius_pos hx).ne', zero, mul_zero] at entry
    exact entry
  have eq : D = 0 := by
    ext1 i j
    refine fibre_ext fun s ↦ ?_
    refine (eq_zero_of_eval_eq_zero hc fun y hy ↦ ?_).trans (map_zero _).symm
    have entry := congrFun (congrFun (vanish ((s : E), y) s.2 hy) i) j
    exact (value_of_mem (D i j) (x := ((s : E), y)) s.2).symm.trans entry
  refine ⟨eq, ⟨fun _ _ ↦ contDiffOn_const, fun x hs hx ↦ ?_, fun K _ _ k ε ↦ ⟨1, 0, one_pos, ?_⟩⟩⟩
  · rw [vanish x hs hx, Matrix.zero_mul, Matrix.zero_mul]
  · intro s _ y _ _ b a
    have zero : iteratedFDeriv ℝ k (fun _ : E × Coord c ↦ (0 : Matrix (Fin n) (Fin m) ℝ) b a)
        (s, y) = 0 := congrFun (iteratedFDeriv_zero (𝕜 := ℝ) (E := E × Coord c) (F := ℝ)) (s, y)
    rw [zero, norm_zero]
    positivity

/-! ### Extension by zero across the zero section -/

/-- A function that vanishes at the points of `S` near `x₀` and is at most a constant times
`‖x - x₀‖ ^ 2` at the other points has the derivative zero at `x₀`. -/
private theorem hasFDerivAt_zero_of_bound {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {O S : Set X} (op : IsOpen O) {f : X → F}
    (zero : ∀ x ∈ O, x ∈ S → f x = 0) {x₀ : X} (mem : x₀ ∈ O) {C : ℝ}
    (bound : ∀ᶠ x in 𝓝 x₀, x ∉ S → ‖iteratedFDeriv ℝ 0 f x‖ ≤ C * ‖x - x₀‖ ^ 2) :
    HasFDerivAt f (0 : X →L[ℝ] F) x₀ := by
  refine Asymptotics.IsBigO.hasFDerivAt (n := 2) (.of_bound |C| ?_) one_lt_two
  filter_upwards [bound, op.mem_nhds mem] with x hx hO
  rw [norm_pow, norm_norm]
  by_cases hS : x ∈ S
  · rw [zero x hO hS, norm_zero]
    positivity
  · rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    exact (hx hS).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

/-- Let `f` vanish on `S` and be smooth at the other points of the open set `O`. Near every point
`x₀` of `S` in `O` let each derivative of `f` at the points outside `S` be at most a constant times
`‖x - x₀‖ ^ 2`. Then `f` is smooth on `O`, and all its derivatives vanish at the points of `S`. -/
private theorem contDiffOn_and_eq_zero_of_bound {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {O S : Set X} (op : IsOpen O) (k : ℕ) : ∀ {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : X → F} (_ : ∀ x ∈ O, x ∈ S → f x = 0)
    (_ : ∀ x ∈ O, x ∉ S → ContDiffAt ℝ ∞ f x)
    (_ : ∀ x₀ ∈ O, x₀ ∈ S → ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ x in 𝓝 x₀, x ∉ S →
      ‖iteratedFDeriv ℝ j f x‖ ≤ C * ‖x - x₀‖ ^ 2),
    ContDiffOn ℝ k f O ∧ ∀ x ∈ O, x ∈ S → iteratedFDeriv ℝ k f x = 0 := by
  induction k with
  | zero =>
    intro F _ _ f zero smooth bound
    refine ⟨?_, fun x hx hS ↦ norm_eq_zero.mp ?_⟩
    · rw [Nat.cast_zero, contDiffOn_zero]
      intro x hx
      by_cases hS : x ∈ S
      · obtain ⟨C, hC⟩ := bound x hx hS 0
        exact (hasFDerivAt_zero_of_bound op zero hx hC).continuousAt.continuousWithinAt
      · exact (smooth x hx hS).continuousAt.continuousWithinAt
    · rw [norm_iteratedFDeriv_zero, zero x hx hS, norm_zero]
  | succ k ih =>
    intro F _ _ f zero smooth bound
    have derivative (x : X) (hx : x ∈ O) (hS : x ∈ S) : HasFDerivAt f (0 : X →L[ℝ] F) x := by
      obtain ⟨C, hC⟩ := bound x hx hS 0
      exact hasFDerivAt_zero_of_bound op zero hx hC
    obtain ⟨smooth', flat'⟩ := ih (f := fderiv ℝ f) (fun x hx hS ↦ (derivative x hx hS).fderiv)
      (fun x hx hS ↦ (smooth x hx hS).fderiv_right (m := ∞) (by simp)) fun x₀ hx hS j ↦ by
        simpa only [norm_iteratedFDeriv_fderiv] using bound x₀ hx hS (j + 1)
    refine ⟨?_, fun x hx hS ↦ norm_eq_zero.mp ?_⟩
    · rw [Nat.cast_succ]
      refine (contDiffOn_succ_iff_fderiv_of_isOpen op).mpr ⟨fun x hx ↦ ?_, by simp, smooth'⟩
      by_cases hS : x ∈ S
      · exact (derivative x hx hS).differentiableAt.differentiableWithinAt
      · exact ((smooth x hx hS).differentiableAt (by simp)).differentiableWithinAt
    · rw [← norm_iteratedFDeriv_fderiv, flat' x hx hS, norm_zero]

/-- The maximum norm is at most the Euclidean norm. -/
private theorem norm_le_radius (y : Coord c) : ‖y‖ ≤ radius y :=
  (pi_norm_le_iff_of_nonneg (radius_nonneg y)).mpr (abs_le_radius y)

/-- Let the derivatives of `g` be bounded by negative powers of `|y|` for the parameters in `K`, and
let `F` be smooth and flat along the zero section. Then near a point of the zero section over the
interior of `K` every derivative of `g F` at the points off the zero section is at most a constant
times the square of the distance. -/
private theorem exists_bound_mul_of_flat [FiniteDimensional ℝ E] {g F : E × Coord c → ℝ}
    (sg : ContDiffOn ℝ ∞ g {x | x.1 ∈ V ∧ x.2 ≠ 0}) {K : Set E} (sub : K ⊆ V)
    (bound : ∀ k : ℕ, ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ s ∈ K, ∀ y : Coord c, 0 < radius y →
      radius y < 1 → ‖iteratedFDeriv ℝ k g (s, y)‖ ≤ C * (radius y)⁻¹ ^ N)
    (sF : ContDiff ℝ ∞ F) (flat : FlatAlong {x | x.2 = 0} F) {x₀ : E × Coord c} (zero : x₀.2 = 0)
    (mem : x₀.1 ∈ interior K) (k : ℕ) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 x₀, x.2 ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun x ↦ g x * F x) x‖ ≤ C * ‖x - x₀‖ ^ 2 := by
  choose C N pos hC using bound
  choose A hA₀ hA using fun l ↦
    Submersion.Division.compact_decay sF flat (k - l) (N l + 2) (‖x₀‖ + 1)
  refine ⟨∑ l ∈ Finset.range (k + 1), k.choose l * C l * A l, ?_⟩
  have small : ∀ᶠ x : E × Coord c in 𝓝 x₀, radius x.2 < 1 :=
    (continuous_radius.comp continuous_snd).continuousAt.eventually_lt_const
      (by simp [zero, radius_eq_zero.mpr])
  have op : IsOpen {x : E × Coord c | x.1 ∈ V ∧ x.2 ≠ 0} :=
    (isOpen_tube V c).inter (isOpen_ne.preimage continuous_snd)
  filter_upwards [continuous_fst.continuousAt.eventually (isOpen_interior.mem_nhds mem), small,
    Metric.ball_mem_nhds x₀ one_pos] with x h₁ h₂ h₃ hx
  have inside : x ∈ {x : E × Coord c | x.1 ∈ V ∧ x.2 ≠ 0} := ⟨sub (interior_subset h₁), hx⟩
  have leibniz := norm_iteratedFDerivWithin_mul_le sg sF.contDiffOn op.uniqueDiffOn inside
    (n := k) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ op inside] at leibniz
  refine leibniz.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have norm_pos : 0 < ‖x.2‖ := norm_pos_iff.mpr hx
  have one : ‖iteratedFDeriv ℝ l g x‖ ≤ C l * ‖x.2‖⁻¹ ^ N l :=
    (hC l x.1 (interior_subset h₁) x.2 (radius_pos hx) h₂).trans <|
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (radius_nonneg _))
        (inv_anti₀ norm_pos (norm_le_radius x.2)) _) (pos l).le
  have two : ‖iteratedFDeriv ℝ (k - l) F x‖ ≤ A l * ‖x.2‖ ^ (N l + 2) := by
    have distance : dist x (x.1, (0 : Coord c)) = ‖x.2‖ := by
      rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]
    rw [← distance]
    refine hA l x (x.1, 0) rfl ?_ (distance.trans_le ((norm_le_radius x.2).trans h₂.le))
    have near := mem_ball_iff_norm.mp h₃
    linarith [norm_le_norm_add_norm_sub' x x₀]
  have three : ‖x.2‖ ≤ ‖x - x₀‖ := by
    have := norm_snd_le (x - x₀)
    rwa [Prod.snd_sub, zero, sub_zero] at this
  calc k.choose l * ‖iteratedFDeriv ℝ l g x‖ * ‖iteratedFDeriv ℝ (k - l) F x‖
      ≤ k.choose l * (C l * ‖x.2‖⁻¹ ^ N l) * (A l * ‖x.2‖ ^ (N l + 2)) := by
        have := (pos l).le
        have := hA₀ l
        gcongr
    _ = k.choose l * C l * A l * ‖x.2‖ ^ 2 := by
        rw [inv_pow, pow_add]
        field_simp
    _ ≤ k.choose l * C l * A l * ‖x - x₀‖ ^ 2 := by
        have := (pos l).le
        have := hA₀ l
        gcongr

/-- Let the derivatives of `g` be bounded by negative powers of `|y|`, uniformly for the parameters
in a compact subset of `V`. The product of `g` with a normally flat function, extended by zero to
the zero section, is smooth and normally flat. -/
private theorem exists_normallyFlat_mul [FiniteDimensional ℝ E] {O : Opens (E × Coord c)}
    (hO : ∀ s ∈ V, (s, (0 : Coord c)) ∈ O) (hV : ∀ x ∈ O, x.1 ∈ V) {g : E × Coord c → ℝ}
    (sg : ContDiffOn ℝ ∞ g {x | x.1 ∈ V ∧ x.2 ≠ 0})
    (bound : ∀ K : Set E, IsCompact K → K ⊆ V → ∀ k : ℕ, ∃ (C : ℝ) (N : ℕ), 0 < C ∧
      ∀ s ∈ K, ∀ y : Coord c, 0 < radius y → radius y < 1 →
        ‖iteratedFDeriv ℝ k g (s, y)‖ ≤ C * (radius y)⁻¹ ^ N)
    {f : smoothOn O} (flat : f ∈ normallyFlat hO) :
    ∃ h ∈ normallyFlat hO, (∀ x : O, x.1.2 ≠ 0 → h.1 x = g x.1 * f.1 x) ∧
      ∀ x : O, x.1.2 = 0 → h.1 x = 0 := by
  let S : Set (E × Coord c) := {x | x.2 = 0}
  let P : E × Coord c → ℝ := Sᶜ.indicator fun x ↦ g x * extend f.1 x
  have on {x : E × Coord c} (hx : x.2 = 0) : P x = 0 :=
    indicator_of_notMem (s := Sᶜ) (fun h ↦ h hx) _
  have off {x : E × Coord c} (hx : x.2 ≠ 0) : P =ᶠ[𝓝 x] fun x ↦ g x * extend f.1 x := by
    filter_upwards [continuous_snd.continuousAt.eventually_ne hx] with z hz
      using indicator_of_mem (s := Sᶜ) hz _
  have op : IsOpen {x : E × Coord c | x.1 ∈ V ∧ x.2 ≠ 0} :=
    (isOpen_tube V c).inter (isOpen_ne.preimage continuous_snd)
  have smooth (x : E × Coord c) (hx : x ∈ (O : Set (E × Coord c))) (hS : x ∉ S) :
      ContDiffAt ℝ ∞ P x :=
    ((sg.contDiffAt (op.mem_nhds ⟨hV x hx, hS⟩)).mul
      ((contDiffOn_extend f).contDiffAt (O.isOpen.mem_nhds hx))).congr_of_eventuallyEq (off hS)
  have flat' : FlatAlong ((O : Set (E × Coord c)) ∩ S) (extend f.1) := fun x hx ↦
    mem_normallyFlat_iff_flatAlong.mp flat x ⟨hV x hx.1, hx.2⟩
  have key (k : ℕ) := contDiffOn_and_eq_zero_of_bound O.isOpen k (S := S) (f := P)
    (fun x _ hx ↦ on hx) smooth fun x₀ hx₀ hS j ↦ by
      obtain ⟨K, compact, mem, sub⟩ := exists_compact_subset V.isOpen (hV x₀ hx₀)
      obtain ⟨F, sF, flatF, eq⟩ := Submersion.Division.extend_flat (O.isOpen.mem_nhds hx₀)
        (contDiffOn_extend f) flat'
      obtain ⟨C, hC⟩ := exists_bound_mul_of_flat sg sub (bound K compact sub) sF flatF hS mem j
      refine ⟨C, ?_⟩
      filter_upwards [hC, eq.eventuallyEq_nhds] with x hx near hS
      have eqP : P =ᶠ[𝓝 x] fun x ↦ g x * F x :=
        (off hS).trans (near.mono fun z hz ↦ congrArg (g z * ·) hz.symm)
      rw [(eqP.iteratedFDeriv ℝ j).eq_of_nhds]
      exact hx hS
  let h : smoothOn O := ⟨fun x ↦ P x, P, contDiffOn_infty.mpr fun k ↦ (key k).1, fun _ ↦ rfl⟩
  refine ⟨h, mem_normallyFlat_iff_flatAlong.mpr fun x hx k ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ on hx⟩
  · have mem : x ∈ O := by
      rw [← Prod.mk.eta (p := x), hx.2]
      exact hO _ hx.1
    have eq : extend h.1 =ᶠ[𝓝 x] P := by
      filter_upwards [O.isOpen.mem_nhds mem] with z hz using extend_of_mem _ hz
    rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds]
    exact (key k).2 x mem hx.2
  · exact (off hx).self_of_nhds.trans (congrArg (g x * ·) (extend_coe f.1 x))

/-! ### Normally flat right-hand sides -/

/-- **Lemma 6.3 of the paper.** Let `G` be a generalized inverse of the polynomial matrix `D` off
the zero section whose derivatives are bounded by negative powers of `|y|`, as in Lemma 6.2. Let `O`
be an open subset of the tube over `V` that contains the zero section, for example a product tube,
and let `R` be a vector of smooth functions on `O` that are normally flat. Suppose that `R(s, y)` is
in the image of `D(s, y)` whenever `y ≠ 0`. Then the function `u` that is equal to `G R` for `y ≠ 0`
and to zero for `y = 0` is smooth and normally flat on `O`, and `D u = R` on `O`. The parameter
space is finite-dimensional. -/
theorem IsRadialInverse.exists_normallyFlat_solution [FiniteDimensional ℝ E]
    {G : E × Coord c → Matrix (Fin n) (Fin m) ℝ} (hG : IsRadialInverse D G)
    {O : Opens (E × Coord c)} (hO : ∀ s ∈ V, (s, (0 : Coord c)) ∈ O) (hV : ∀ x ∈ O, x.1 ∈ V)
    {R : Fin m → smoothOn O} (flat : ∀ i, R i ∈ normallyFlat hO)
    (image : ∀ x : O, x.1.2 ≠ 0 → (fun i ↦ (R i).1 x) ∈ range (valueMatrix D x.1).mulVec) :
    ∃ u : Fin n → smoothOn O,
      (∀ x : O, x.1.2 ≠ 0 → (fun j ↦ (u j).1 x) = G x.1 *ᵥ fun i ↦ (R i).1 x) ∧
      (∀ x : O, x.1.2 = 0 → (fun j ↦ (u j).1 x) = 0) ∧
      (∀ j, u j ∈ normallyFlat hO) ∧ D.map (toSmooth hV) *ᵥ u = R := by
  have entry (j : Fin n) (i : Fin m) := exists_normallyFlat_mul hO hV (hG.contDiffOn j i)
    (fun K compact sub k ↦
      let ⟨C, N, pos, h⟩ := hG.bound K compact sub k 1
      ⟨C, N, pos, fun s hs y h₁ h₂ ↦ h s hs y h₁ h₂ j i⟩) (flat i)
  choose h mem off on using entry
  have sum (j : Fin n) (x : O) : (∑ i, h j i).1 x = ∑ i, (h j i).1 x :=
    map_sum (evalAt x) _ _
  have valueOff (x : O) (hx : x.1.2 ≠ 0) :
      (fun j ↦ (∑ i, h j i).1 x) = G x.1 *ᵥ fun i ↦ (R i).1 x := funext fun j ↦
    (sum j x).trans (Finset.sum_congr rfl fun i _ ↦ off j i x hx)
  have valueOn (x : O) (hx : x.1.2 = 0) : (fun j ↦ (∑ i, h j i).1 x) = 0 := funext fun j ↦
    (sum j x).trans (Finset.sum_eq_zero fun i _ ↦ on j i x hx)
  refine ⟨fun j ↦ ∑ i, h j i, valueOff, valueOn, fun j ↦ Ideal.sum_mem _ fun i _ ↦ mem j i,
    funext fun i ↦ Subtype.ext <| funext fun x ↦ ?_⟩
  have product : ((D.map (toSmooth hV) *ᵥ fun j ↦ ∑ i, h j i) i).1 x =
      (valueMatrix D x.1 *ᵥ fun j ↦ (∑ i, h j i).1 x) i :=
    RingHom.map_mulVec (evalAt x : smoothOn O →+* ℝ) _ _ i
  rw [product]
  by_cases hx : x.1.2 = 0
  · rw [valueOn x hx, Matrix.mulVec_zero]
    have zero := (mem_normallyFlat_iff_flatAlong.mp (flat i)).zero
      (x := x.1) ⟨hV x.1 x.2, hx⟩
    exact (zero.symm.trans (extend_coe _ x))
  · obtain ⟨v, hv⟩ := image x hx
    rw [valueOff x hx, ← hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hG.mul_mul_cancel x.1 (hV x.1 x.2) hx]
    exact congrFun hv i

end Resolution
