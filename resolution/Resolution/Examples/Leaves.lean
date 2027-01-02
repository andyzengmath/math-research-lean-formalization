module

public import Resolution.Examples.LiePoisson
public import Resolution.Quadratic.Leaves
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The leaves of the Lie–Poisson contraction

Consider the forms `x² + y² + a(s) z²` on `ℝ³`, with an arbitrary smooth function `a`, and the
covector `f = (x, y, a(s) z)`. A point with `f = 0` is a leaf, and the leaf through a point with
`f ≠ 0` is the connected component of this point in the regular part of the level set of the form in
the fibre (`liePoisson_leaf_eq_connectedComponentIn`). These components are the ellipsoids for
`a(s) > 0`, the cylinders for `a(s) = 0`, and the components of the hyperboloids and the two halves
of the cone without the origin for `a(s) < 0` (`liePoisson_leaf`). Two points of a leaf are joined
by three integral curves of the fields `x ∂_y - y ∂_x` and `a z ∂_x - x ∂_z`
(`liePoisson_exists_onTrajectory`). These are the statements on the leaves in Example 9.4 of the
paper.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial Set Topology TopologicalSpace
open scoped ContDiff

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E}

/-! ### The linear flows -/

/-- The solutions of `C' = -α S`, `S' = C` with `C(0) = 1` and `S(0) = 0` take every pair of values
`(c, σ)` with `c² + α σ² = 1`, where `c > 0` if `α ≤ 0`. -/
private theorem leaves_exists_solution {α c σ : ℝ} (h : c ^ 2 + α * σ ^ 2 = 1)
    (pos : α ≤ 0 → 0 < c) :
    ∃ (C S : ℝ → ℝ) (T : ℝ), (∀ t, HasDerivAt C (-(α * S t)) t) ∧ (∀ t, HasDerivAt S (C t) t) ∧
      C 0 = 1 ∧ S 0 = 0 ∧ C T = c ∧ S T = σ := by
  obtain neg | rfl | hα := lt_trichotomy α 0
  · -- hyperbolic functions
    obtain ⟨β, hβ, rfl⟩ : ∃ β : ℝ, 0 < β ∧ α = -β ^ 2 :=
      ⟨√(-α), Real.sqrt_pos.mpr (neg_pos.mpr neg),
        by rw [Real.sq_sqrt (neg_pos.mpr neg).le, neg_neg]⟩
    have linear (t : ℝ) : HasDerivAt (fun t ↦ β * t) β t := by
      simpa using (hasDerivAt_id t).const_mul β
    refine ⟨fun t ↦ Real.cosh (β * t), fun t ↦ Real.sinh (β * t) / β, Real.arsinh (β * σ) / β,
      fun t ↦ (linear t).cosh.congr_deriv ?_, fun t ↦ ((linear t).sinh.div_const β).congr_deriv ?_,
      by simp, by simp, ?_, ?_⟩
    · field_simp
    · field_simp
    · beta_reduce
      rw [mul_div_cancel₀ _ hβ.ne', Real.cosh_arsinh, ← Real.sqrt_sq (pos neg.le).le]
      congr 1
      linear_combination -h
    · beta_reduce
      rw [mul_div_cancel₀ _ hβ.ne', Real.sinh_arsinh, mul_div_cancel_left₀ _ hβ.ne']
  · refine ⟨fun _ ↦ 1, id, σ, fun t ↦ by simpa using hasDerivAt_const t (1 : ℝ), hasDerivAt_id,
      rfl, rfl, ?_, rfl⟩
    exact ((pow_eq_one_iff_of_nonneg (pos le_rfl).le two_ne_zero).mp (by simpa using h)).symm
  · -- trigonometric functions
    obtain ⟨β, hβ, rfl⟩ : ∃ β : ℝ, 0 < β ∧ α = β ^ 2 :=
      ⟨√α, Real.sqrt_pos.mpr hα, (Real.sq_sqrt hα.le).symm⟩
    have linear (t : ℝ) : HasDerivAt (fun t ↦ β * t) β t := by
      simpa using (hasDerivAt_id t).const_mul β
    have norm : ‖(⟨c, β * σ⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
      linear_combination h
    have cos := Complex.norm_mul_cos_arg ⟨c, β * σ⟩
    have sin := Complex.norm_mul_sin_arg ⟨c, β * σ⟩
    rw [norm, one_mul] at cos sin
    refine ⟨fun t ↦ Real.cos (β * t), fun t ↦ Real.sin (β * t) / β, Complex.arg ⟨c, β * σ⟩ / β,
      fun t ↦ (linear t).cos.congr_deriv ?_, fun t ↦ ((linear t).sin.div_const β).congr_deriv ?_,
      by simp, by simp, ?_, ?_⟩
    · field_simp
    · field_simp
    · simpa only [mul_div_cancel₀ _ hβ.ne'] using cos
    · simp only [mul_div_cancel₀ _ hβ.ne', sin]
      exact mul_div_cancel_left₀ _ hβ.ne'

/-- Two points `(x, z)`, `(x', z')` of the half plane `x ≥ 0` with the same value of `x² + α z²` are
related by the flow of the field `α z ∂_x - x ∂_z`, if this field does not vanish at the first point
and, in the case that `α < 0` and the value is not positive, `z` and `z'` have the same sign. -/
private theorem leaves_exists_parameters {α x z x' z' : ℝ}
    (eq : x' ^ 2 + α * z' ^ 2 = x ^ 2 + α * z ^ 2) (hx : 0 ≤ x) (hx' : 0 ≤ x')
    (reg : x ≠ 0 ∨ α * z ≠ 0) (sheet : α < 0 → x ^ 2 + α * z ^ 2 ≤ 0 → 0 < z * z') :
    ∃ c σ : ℝ, c ^ 2 + α * σ ^ 2 = 1 ∧ (α ≤ 0 → 0 < c) ∧
      x * c + α * z * σ = x' ∧ z * c - x * σ = z' := by
  by_cases zero : x ^ 2 + α * z ^ 2 = 0
  · -- the cone
    have neg : α < 0 := by
      by_contra! hα
      have first : x = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (by nlinarith [sq_nonneg x, mul_nonneg hα (sq_nonneg z)])
      refine (reg.resolve_left (not_not.mpr first)) ?_
      have second : α * z ^ 2 = 0 := by simpa [first] using zero
      simpa using second
    have prod := sheet neg zero.le
    have hα := neg.ne
    have hz : z ≠ 0 := left_ne_zero_of_mul prod.ne'
    have hz' : z' ≠ 0 := right_ne_zero_of_mul prod.ne'
    have ratio : 0 < z' / z := by
      rw [← mul_div_mul_left _ _ hz]
      exact div_pos prod (mul_self_pos.mpr hz)
    have square : x ^ 2 = -α * z ^ 2 := by linear_combination zero
    have first : x' = z' / z * x := by
      refine (sq_eq_sq₀ hx' (by positivity)).mp ?_
      field_simp
      linear_combination z ^ 2 * eq + (z ^ 2 - z' ^ 2) * zero
    refine ⟨(z' / z + z / z') / 2, x * (z' / z - z / z') / (2 * α * z), ?_, fun _ ↦ ?_, ?_, ?_⟩
    · field_simp
      rw [square]
      ring
    · rw [← inv_div z' z]
      positivity
    · rw [first]
      field_simp
      ring
    · field_simp
      rw [square]
      ring
  · refine ⟨(x * x' + α * z * z') / (x ^ 2 + α * z ^ 2), (z * x' - x * z') / (x ^ 2 + α * z ^ 2),
      ?_, fun hα ↦ ?_, ?_, ?_⟩
    · field_simp
      linear_combination (x ^ 2 + α * z ^ 2) * eq
    · have hβ := neg_nonneg.mpr hα
      obtain neg | pos := lt_or_gt_of_ne zero
      · have hα' : α < 0 := by
          by_contra! h
          nlinarith [sq_nonneg x, mul_nonneg h (sq_nonneg z)]
        have factor : 0 < -α * z' ^ 2 + x ^ 2 := by nlinarith [sq_nonneg x', sq_nonneg x]
        have bound : (x * x') ^ 2 < (-α * (z * z')) ^ 2 := by
          nlinarith [mul_pos (neg_pos.mpr neg) factor]
        refine div_pos_of_neg_of_neg ?_ neg
        linarith [abs_lt_of_sq_lt_sq bound (mul_nonneg hβ (sheet hα' neg.le).le),
          le_abs_self (x * x')]
      · have factor : 0 < x' ^ 2 + -α * z ^ 2 := by
          nlinarith [mul_nonneg hβ (sq_nonneg z), mul_nonneg hβ (sq_nonneg z')]
        have bound : (-α * (z * z')) ^ 2 < (x * x') ^ 2 := by nlinarith [mul_pos pos factor]
        refine div_pos ?_ pos
        linarith [abs_lt_of_sq_lt_sq bound (mul_nonneg hx hx'), le_abs_self (-α * (z * z'))]
    · field_simp
      ring
    · rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_iff zero]
      ring

variable (a : smoothOn V) (s : V)

/-- The field `x ∂_y - y ∂_x` generates the rotations about the `z`-axis. -/
private theorem leaves_rotation (y : Coord 3) {c σ : ℝ} (h : c ^ 2 + σ ^ 2 = 1) :
    OnTrajectory (quadraticField (liePoissonForm a) 0 1) ((s : E), y)
      ((s : E), ![y 0 * c - y 1 * σ, y 1 * c + y 0 * σ, y 2]) := by
  obtain ⟨C, S, T, hC, hS, C0, S0, CT, ST⟩ :=
    leaves_exists_solution (α := 1) (by rwa [one_mul]) fun h ↦ absurd h (by norm_num)
  refine ⟨fun t ↦ ((s : E), ![y 0 * C t - y 1 * S t, y 1 * C t + y 0 * S t, y 2]), T,
    fun t ↦ ?_, Prod.ext rfl ?_, by simp only [CT, ST]⟩
  · beta_reduce
    rw [(quadraticField_liePoissonForm a s _).2.2]
    refine (hasDerivAt_const t (s : E)).prodMk (hasDerivAt_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact (((hC t).const_mul (y 0)).sub ((hS t).const_mul (y 1))).congr_deriv (by simp; ring)
    · exact (((hC t).const_mul (y 1)).add ((hS t).const_mul (y 0))).congr_deriv (by simp; ring)
    · exact hasDerivAt_const t (y 2)
  · funext i
    fin_cases i <;> simp [C0, S0]

/-- The flow of the field `a z ∂_x - x ∂_z`. -/
private theorem leaves_tilt (y : Coord 3) {c σ : ℝ} (h : c ^ 2 + a.1 s * σ ^ 2 = 1)
    (pos : a.1 s ≤ 0 → 0 < c) :
    OnTrajectory (quadraticField (liePoissonForm a) 2 0) ((s : E), y)
      ((s : E), ![y 0 * c + a.1 s * y 2 * σ, y 1, y 2 * c - y 0 * σ]) := by
  obtain ⟨C, S, T, hC, hS, C0, S0, CT, ST⟩ := leaves_exists_solution h pos
  refine ⟨fun t ↦ ((s : E), ![y 0 * C t + a.1 s * y 2 * S t, y 1, y 2 * C t - y 0 * S t]), T,
    fun t ↦ ?_, Prod.ext rfl ?_, by simp only [CT, ST]⟩
  · beta_reduce
    rw [(quadraticField_liePoissonForm a s _).2.1]
    refine (hasDerivAt_const t (s : E)).prodMk (hasDerivAt_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact (((hC t).const_mul (y 0)).add ((hS t).const_mul (a.1 s * y 2))).congr_deriv
        (by simp; ring)
    · exact hasDerivAt_const t (y 1)
    · exact (((hC t).const_mul (y 2)).sub ((hS t).const_mul (y 0))).congr_deriv (by simp; ring)
  · funext i
    fin_cases i <;> simp [C0, S0]

/-- Every point can be rotated about the `z`-axis into the half plane `y = 0`, `x ≥ 0`. -/
private theorem leaves_to_halfPlane (y : Coord 3) :
    OnTrajectory (quadraticField (liePoissonForm a) 0 1) ((s : E), y)
      ((s : E), ![√(y 0 ^ 2 + y 1 ^ 2), 0, y 2]) := by
  by_cases zero : y 0 ^ 2 + y 1 ^ 2 = 0
  · have h₀ : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    have h₁ : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    simpa [h₀, h₁] using leaves_rotation a s y (c := 1) (σ := 0) (by simp)
  · have pos : 0 < y 0 ^ 2 + y 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm zero)
    have sq := Real.sq_sqrt pos.le
    have ne := (Real.sqrt_pos.mpr pos).ne'
    generalize √(y 0 ^ 2 + y 1 ^ 2) = ρ at sq ne
    have unit : (y 0 / ρ) ^ 2 + (-(y 1 / ρ)) ^ 2 = 1 := by
      field_simp
      exact sq.symm
    have first : y 0 * (y 0 / ρ) - y 1 * -(y 1 / ρ) = ρ := by
      field_simp
      linear_combination -sq
    have second : y 1 * (y 0 / ρ) + y 0 * -(y 1 / ρ) = 0 := by ring
    have := leaves_rotation a s y unit
    rwa [first, second] at this

/-! ### The leaves of the example -/

/-- Two points of a fibre with the same value of `x² + y² + a z²` are joined by three trajectories
of the fields, if the fields do not all vanish at the first point and, in the case that `a < 0` and
the value is not positive, the coordinates `z` have the same sign. -/
private theorem leaves_exists_onTrajectory {y η : Coord 3}
    (eq : η 0 ^ 2 + η 1 ^ 2 + a.1 s * η 2 ^ 2 = y 0 ^ 2 + y 1 ^ 2 + a.1 s * y 2 ^ 2)
    (reg : y 0 ≠ 0 ∨ y 1 ≠ 0 ∨ a.1 s * y 2 ≠ 0)
    (sheet : a.1 s < 0 → y 0 ^ 2 + y 1 ^ 2 + a.1 s * y 2 ^ 2 ≤ 0 → 0 < y 2 * η 2) :
    ∃ p₁ p₂, OnTrajectory (quadraticField (liePoissonForm a) 0 1) ((s : E), y) p₁ ∧
      OnTrajectory (quadraticField (liePoissonForm a) 2 0) p₁ p₂ ∧
        OnTrajectory (quadraticField (liePoissonForm a) 0 1) p₂ ((s : E), η) := by
  have sq (y : Coord 3) : √(y 0 ^ 2 + y 1 ^ 2) ^ 2 = y 0 ^ 2 + y 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have reg' : √(y 0 ^ 2 + y 1 ^ 2) ≠ 0 ∨ a.1 s * y 2 ≠ 0 := by
    by_contra! h
    have zero : y 0 ^ 2 + y 1 ^ 2 = 0 := by rw [← sq, h.1, zero_pow two_ne_zero]
    have h₀ : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    have h₁ : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    simp [h₀, h₁, h.2] at reg
  obtain ⟨c, σ, h, pos, e₁, e₂⟩ := leaves_exists_parameters (x := √(y 0 ^ 2 + y 1 ^ 2))
    (x' := √(η 0 ^ 2 + η 1 ^ 2)) (z' := η 2) (by rwa [sq, sq]) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) reg' (by rwa [sq])
  refine ⟨_, _, leaves_to_halfPlane a s y, ?_, (leaves_to_halfPlane a s η).symm⟩
  have tilt := leaves_tilt a s ![√(y 0 ^ 2 + y 1 ^ 2), 0, y 2] h pos
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at tilt
  rwa [e₁, e₂] at tilt

/-- The condition `f ≠ 0` for the covector `f = (x, y, a z)`, in terms of the coordinates. -/
private theorem leaves_regular_iff (y : Coord 3) :
    (∃ i, value (gradient (liePoissonForm a) i) ((s : E), y) ≠ 0) ↔
      y 0 ≠ 0 ∨ y 1 ≠ 0 ∨ a.1 s * y 2 ≠ 0 := by
  have component (i : Fin 3) := congrFun (gradientVector_liePoissonForm a s y) i
  simp only [gradientVector] at component
  simp [component, Fin.exists_fin_succ]

/-- The points of the fibre on the same sheet of the level set of `x² + y² + a z²` as `y`. -/
private def leavesSheet (y : Coord 3) : Set (Coord 3) :=
  {η | η 0 ^ 2 + η 1 ^ 2 + a.1 s * η 2 ^ 2 = y 0 ^ 2 + y 1 ^ 2 + a.1 s * y 2 ^ 2 ∧
    (η 0 ≠ 0 ∨ η 1 ≠ 0 ∨ a.1 s * η 2 ≠ 0) ∧
      (a.1 s < 0 → y 0 ^ 2 + y 1 ^ 2 + a.1 s * y 2 ^ 2 ≤ 0 → 0 < y 2 * η 2)}

/-- The component of the regular part of the level set is contained in the sheet, because the
coordinate `z` does not vanish on the two-sheeted hyperboloids and on the cone without the
origin. -/
private theorem leaves_component_subset {y : Coord 3} (reg : y 0 ≠ 0 ∨ y 1 ≠ 0 ∨ a.1 s * y 2 ≠ 0) :
    connectedComponentIn (regularLevel (liePoissonForm a) ((s : E), y)) ((s : E), y) ⊆
      {(s : E)} ×ˢ leavesSheet a s y := by
  have level {x : E × Coord 3} (hx : x ∈ regularLevel (liePoissonForm a) ((s : E), y)) :
      x.1 = s ∧ x.2 0 ^ 2 + x.2 1 ^ 2 + a.1 s * x.2 2 ^ 2 =
        y 0 ^ 2 + y 1 ^ 2 + a.1 s * y 2 ^ 2 ∧ (x.2 0 ≠ 0 ∨ x.2 1 ≠ 0 ∨ a.1 s * x.2 2 ≠ 0) := by
    obtain ⟨t, η⟩ := x
    obtain ⟨rfl, h₂, h₃⟩ := hx
    rw [value_quadraticForm_liePoissonForm, value_quadraticForm_liePoissonForm] at h₂
    exact ⟨rfl, h₂, (leaves_regular_iff a s η).mp h₃⟩
  have mem : ((s : E), y) ∈ regularLevel (liePoissonForm a) ((s : E), y) :=
    ⟨rfl, rfl, (leaves_regular_iff a s y).mpr reg⟩
  intro x hx
  obtain ⟨h₁, h₂, h₃⟩ := level (connectedComponentIn_subset _ _ hx)
  refine ⟨h₁, h₂, h₃, fun neg nonpos ↦ ?_⟩
  have ne {x : E × Coord 3} (hx : x ∈ regularLevel (liePoissonForm a) ((s : E), y)) :
      x.2 2 ≠ 0 := fun zero ↦ by
    obtain ⟨-, h₂, h₃⟩ := level hx
    rw [← h₂, zero] at nonpos
    have h₀ : x.2 0 = 0 := by nlinarith [sq_nonneg (x.2 0), sq_nonneg (x.2 1)]
    have h₁ : x.2 1 = 0 := by nlinarith [sq_nonneg (x.2 0), sq_nonneg (x.2 1)]
    simp [h₀, h₁, zero] at h₃
  by_contra! h
  obtain ⟨w, hw, zero⟩ := isPreconnected_connectedComponentIn.intermediate_value hx
    (mem_connectedComponentIn mem) (f := fun x ↦ y 2 * x.2 2) (by fun_prop)
    ⟨h, mul_self_nonneg (y 2)⟩
  exact (mul_ne_zero (ne mem) (ne (connectedComponentIn_subset _ _ hw))) zero

/-- The sheet is contained in the leaf. -/
private theorem leaves_sheet_subset {y : Coord 3} (reg : y 0 ≠ 0 ∨ y 1 ≠ 0 ∨ a.1 s * y 2 ≠ 0) :
    {(s : E)} ×ˢ leavesSheet a s y ⊆
      leaf (quadraticModule (liePoissonForm a)) {x | x.1 ∈ V} ((s : E), y) := by
  rintro ⟨_, η⟩ ⟨rfl, h₁, -, h₂⟩
  obtain ⟨p₁, p₂, k₁, k₂, k₃⟩ := leaves_exists_onTrajectory a s h₁ reg h₂
  have step (i j : Fin 3) {p q : E × Coord 3}
      (h : OnTrajectory (quadraticField (liePoissonForm a) i j) p q) (hp : p.1 = s) :
      q.1 = s ∧ leaf (quadraticModule (liePoissonForm a)) {x | x.1 ∈ V} q =
        leaf (quadraticModule (liePoissonForm a)) {x | x.1 ∈ V} p := by
    have mem := h.mem_leaf (isSectionOn_quadraticField (liePoissonForm a) i j) (fun _ ↦ rfl)
      (hp ▸ s.2)
    obtain ⟨t, η⟩ := p
    obtain rfl : t = s := hp
    exact ⟨(eq_of_mem_leaf_quadraticModule (isSymm_liePoissonForm a) mem).1, leaf_eq_of_mem mem⟩
  obtain ⟨e₁, l₁⟩ := step 0 1 k₁ rfl
  obtain ⟨e₂, l₂⟩ := step 2 0 k₂ e₁
  obtain ⟨-, l₃⟩ := step 0 1 k₃ e₂
  rw [← l₁, ← l₂, ← l₃]
  exact mem_leaf_self _ _ _

/-- The leaf through a point with `f ≠ 0` is the sheet. -/
private theorem leaves_eq_sheet {y : Coord 3} (reg : y 0 ≠ 0 ∨ y 1 ≠ 0 ∨ a.1 s * y 2 ≠ 0) :
    leaf (quadraticModule (liePoissonForm a)) {x | x.1 ∈ V} ((s : E), y) =
      {(s : E)} ×ˢ leavesSheet a s y :=
  ((leaf_subset_connectedComponentIn (isSymm_liePoissonForm a)
    ((leaves_regular_iff a s y).mpr reg)).trans (leaves_component_subset a s reg)).antisymm
      (leaves_sheet_subset a s reg)

/-- **The regular leaves** (Example 9.4). Let `a` be an arbitrary smooth function. The leaf of the
module of the forms `x² + y² + a(s) z²` through a point where the covector `f = B ξ` does not vanish
is the connected component of this point in the regular part `f ≠ 0` of the level set of the form in
the fibre. -/
theorem liePoisson_leaf_eq_connectedComponentIn {y : Coord 3}
    (reg : ∃ i, value (gradient (liePoissonForm a) i) ((s : E), y) ≠ 0) :
    leaf (quadraticModule (liePoissonForm a)) {x | x.1 ∈ V} ((s : E), y) =
      connectedComponentIn (regularLevel (liePoissonForm a) ((s : E), y)) ((s : E), y) :=
  leaf_quadraticModule_eq_connectedComponentIn (isSymm_liePoissonForm a) reg

/-- **The leaves of the example** (Example 9.4). Let `a` be an arbitrary smooth function, and let
`(s, (x, y, z))` be a point with `x² + y² + a(s) z² = r`.

* If `x = y = 0` and `a(s) z = 0`, then the point is a leaf. These are the origins of the fibres
  and, if `a(s) = 0`, all points of the `z`-axis.
* If `a(s) > 0`, then the leaf is the ellipsoid `x² + y² + a(s) z² = r`. For `r = 0` it is the
  origin.
* If `a(s) < 0` and `r > 0`, then the leaf is the one-sheeted hyperboloid `x² + y² + a(s) z² = r`.
* If `a(s) < 0`, `r ≤ 0` and `z ≠ 0`, then the leaf is the part of `x² + y² + a(s) z² = r` where the
  coordinate `z` has the same sign as at the given point. This is a sheet of a two-sheeted
  hyperboloid for `r < 0`, and one half of the cone without the origin for `r = 0`.
* If `a(s) = 0` and `r > 0`, then the leaf is the cylinder `x² + y² = r`.

These cases cover all points of the fibre. -/
theorem liePoisson_leaf {y : Coord 3} {r : ℝ} (hr : y 0 ^ 2 + y 1 ^ 2 + a.1 s * y 2 ^ 2 = r) :
    let L := leaf (quadraticModule (liePoissonForm a)) {x | x.1 ∈ V} ((s : E), y)
    (y 0 = 0 ∧ y 1 = 0 ∧ a.1 s * y 2 = 0 → L = {((s : E), y)}) ∧
      (0 < a.1 s → L = {(s : E)} ×ˢ {η | η 0 ^ 2 + η 1 ^ 2 + a.1 s * η 2 ^ 2 = r}) ∧
      (a.1 s < 0 → 0 < r → L = {(s : E)} ×ˢ {η | η 0 ^ 2 + η 1 ^ 2 + a.1 s * η 2 ^ 2 = r}) ∧
      (a.1 s < 0 → r ≤ 0 → y 2 ≠ 0 →
        L = {(s : E)} ×ˢ {η | η 0 ^ 2 + η 1 ^ 2 + a.1 s * η 2 ^ 2 = r ∧ 0 < y 2 * η 2}) ∧
      (a.1 s = 0 → 0 < r → L = {(s : E)} ×ˢ {η | η 0 ^ 2 + η 1 ^ 2 = r}) := by
  subst hr
  -- the fields do not all vanish on the level sets with `r ≠ 0`
  have regular {η : Coord 3} (ne : η 0 ^ 2 + η 1 ^ 2 + a.1 s * η 2 ^ 2 ≠ 0) :
      η 0 ≠ 0 ∨ η 1 ≠ 0 ∨ a.1 s * η 2 ≠ 0 := by
    by_contra! h
    refine ne ?_
    linear_combination η 0 * h.1 + η 1 * h.2.1 + η 2 * h.2.2
  have point (h : y 0 = 0 ∧ y 1 = 0 ∧ a.1 s * y 2 = 0) :
      leaf (quadraticModule (liePoissonForm a)) {x | x.1 ∈ V} ((s : E), y) = {((s : E), y)} := by
    refine leaf_quadraticModule_eq_singleton ?_
    by_contra! reg
    obtain h' | h' | h' := (leaves_regular_iff a s y).mp reg
    exacts [h' h.1, h' h.2.1, h' h.2.2]
  have level (ne : y 0 ^ 2 + y 1 ^ 2 + a.1 s * y 2 ^ 2 ≠ 0)
      (pos : ¬ (a.1 s < 0 ∧ y 0 ^ 2 + y 1 ^ 2 + a.1 s * y 2 ^ 2 ≤ 0)) :
      leavesSheet a s y = {η | η 0 ^ 2 + η 1 ^ 2 + a.1 s * η 2 ^ 2 =
        y 0 ^ 2 + y 1 ^ 2 + a.1 s * y 2 ^ 2} :=
    Set.ext fun η ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, regular (h.trans_ne ne),
      fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ pos⟩⟩
  refine ⟨point, fun pos ↦ ?_, fun neg pos ↦ ?_, fun neg nonpos ne ↦ ?_, fun zero pos ↦ ?_⟩
  · obtain eq | ne := eq_or_ne (y 0 ^ 2 + y 1 ^ 2 + a.1 s * y 2 ^ 2) 0
    · have origin {η : Coord 3} (h : η 0 ^ 2 + η 1 ^ 2 + a.1 s * η 2 ^ 2 = 0) : η = 0 := by
        have h₀ := sq_nonneg (η 0)
        have h₁ := sq_nonneg (η 1)
        have h₂ := mul_nonneg pos.le (sq_nonneg (η 2))
        have e₀ : η 0 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
        have e₁ : η 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
        have e₂ : η 2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp
          ((mul_eq_zero.mp (by linarith : a.1 s * η 2 ^ 2 = 0)).resolve_left pos.ne')
        funext i
        fin_cases i
        exacts [e₀, e₁, e₂]
      rw [origin eq] at point ⊢
      rw [point (by simp)]
      ext ⟨t, η⟩
      simp only [mem_singleton_iff, Prod.mk.injEq, mem_prod, mem_ofPred_eq, Pi.zero_apply]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ by simp [h], fun h ↦ origin (by simpa using h)⟩
    · rw [leaves_eq_sheet a s (regular ne), level ne fun h ↦ pos.not_gt h.1]
  · rw [leaves_eq_sheet a s (regular pos.ne'), level pos.ne' fun h ↦ pos.not_ge h.2]
  · rw [leaves_eq_sheet a s (.inr (.inr (mul_ne_zero neg.ne ne)))]
    refine congrArg _ (Set.ext fun η ↦ ⟨fun h ↦ ⟨h.1, h.2.2 neg nonpos⟩, fun h ↦ ⟨h.1, ?_,
      fun _ _ ↦ h.2⟩⟩)
    exact .inr (.inr (mul_ne_zero neg.ne (right_ne_zero_of_mul h.2.ne')))
  · rw [leaves_eq_sheet a s (regular pos.ne'), level pos.ne' fun h ↦ pos.not_ge h.2]
    simp [zero]

/-- **Three integral curves are sufficient.** Two points of a leaf are joined by integral curves of
the fields `x ∂_y - y ∂_x`, `a z ∂_x - x ∂_z` and `x ∂_y - y ∂_x`, in this order. So the leaves are
also the classes of the equivalence relation that is generated by the integral curves of these two
fields. -/
theorem liePoisson_exists_onTrajectory {y : Coord 3} {q : E × Coord 3}
    (hq : q ∈ leaf (quadraticModule (liePoissonForm a)) {x | x.1 ∈ V} ((s : E), y)) :
    ∃ p₁ p₂, OnTrajectory (quadraticField (liePoissonForm a) 0 1) ((s : E), y) p₁ ∧
      OnTrajectory (quadraticField (liePoissonForm a) 2 0) p₁ p₂ ∧
        OnTrajectory (quadraticField (liePoissonForm a) 0 1) p₂ q := by
  by_cases reg : y 0 ≠ 0 ∨ y 1 ≠ 0 ∨ a.1 s * y 2 ≠ 0
  · obtain ⟨_, η⟩ := q
    rw [leaves_eq_sheet a s reg] at hq
    obtain ⟨rfl, h₁, -, h₂⟩ := hq
    exact leaves_exists_onTrajectory a s h₁ reg h₂
  · push Not at reg
    rw [(liePoisson_leaf a s rfl).1 reg] at hq
    obtain rfl := hq
    have stay (i j : Fin 3) : OnTrajectory (quadraticField (liePoissonForm a) i j)
        ((s : E), y) ((s : E), y) := by
      refine ⟨fun _ ↦ ((s : E), y), 0, fun t ↦ ?_, rfl, rfl⟩
      have zero := (liePoisson_zeros a s y).mpr ⟨reg.1, reg.2.1, mul_eq_zero.mp reg.2.2⟩ i j
      beta_reduce
      rw [zero]
      exact hasDerivAt_const t _
    exact ⟨_, _, stay 0 1, stay 2 0, stay 0 1⟩

end Resolution
