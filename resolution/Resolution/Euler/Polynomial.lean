module

public import Resolution.Euler.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Coefficients of homogeneous fields

A smooth function on a product tube that satisfies `E h = k h` is a homogeneous polynomial of degree
`k` in the normal variables, with smooth coefficients. So the coefficients of a field `Y` with
`[E, Y] = w Y` are homogeneous polynomials, of degree `w` in the tangential directions and of degree
`w + 1` in the normal directions.
-/

@[expose] public section

noncomputable section

open Filter Topology MvPolynomial TopologicalSpace VectorField
open scoped ContDiff

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c : ℕ} {ε : ℝ}

omit [NormedSpace ℝ E] in
/-- A product tube is open. -/
private theorem isOpen_productTube (V : Opens E) (c : ℕ) (ε : ℝ) :
    IsOpen ((V : Set E) ×ˢ Metric.ball (0 : Coord c) ε) :=
  V.isOpen.prod Metric.isOpen_ball

omit [NormedSpace ℝ E] in
/-- A product tube contains the segments that join its points to the zero section. -/
private theorem smul_mem_productTube {s : E} {y : Coord c}
    (h : (s, y) ∈ (V : Set E) ×ˢ Metric.ball (0 : Coord c) ε) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    (s, t • y) ∈ (V : Set E) ×ˢ Metric.ball (0 : Coord c) ε := by
  refine ⟨h.1, ?_⟩
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg h₀]
  exact (mul_le_of_le_one_left (norm_nonneg y) h₁).trans_lt (mem_ball_zero_iff.mp h.2)

/-- A function on a product tube whose derivative along the Euler field vanishes only depends on
the base point. -/
private theorem eq_zero_section {h : E × Coord c → ℝ}
    (dh : ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, DifferentiableAt ℝ h x)
    (euler_eq : ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, fderiv ℝ h x (euler x) = 0)
    {s : E} {y : Coord c} (hx : (s, y) ∈ (V : Set E) ×ˢ Metric.ball (0 : Coord c) ε) :
    h (s, y) = h (s, 0) := by
  have line (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
      HasDerivAt (fun t : ℝ ↦ h (s, t • y)) (fderiv ℝ h (s, t • y) (0, y)) t := by
    have ray : HasDerivAt (fun t : ℝ ↦ (s, t • y)) ((0, y) : E × Coord c) t :=
      (hasDerivAt_const t s).prodMk (by simpa using (hasDerivAt_id t).smul_const y)
    exact (dh _ (smul_mem_productTube hx h₀ h₁)).hasFDerivAt.comp_hasDerivAt t ray
  obtain ⟨t, ht, slope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ h (s, t • y))
    (fun t ↦ fderiv ℝ h (s, t • y) (0, y)) one_pos
    (fun t ht ↦ (line t ht.1 ht.2).continuousAt.continuousWithinAt)
    fun t ht ↦ line t ht.1.le ht.2.le
  have split : ((0, y) : E × Coord c) = t⁻¹ • euler (s, t • y) := by
    simp [euler, smul_smul, inv_mul_cancel₀ ht.1.ne']
  rw [split, map_smul, euler_eq _ (smul_mem_productTube hx ht.1.le ht.2.le), smul_zero] at slope
  simp only [one_smul, zero_smul, sub_zero, div_one] at slope
  exact sub_eq_zero.mp slope.symm

/-- The normal derivatives of a solution of `E h = (k + 1) h` are solutions of `E g = k g`. -/
private theorem fderiv_normal_euler {k : ℕ} {h : E × Coord c → ℝ}
    (sh : ContDiffOn ℝ ∞ h ((V : Set E) ×ˢ Metric.ball 0 ε))
    (euler_eq : ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε,
      fderiv ℝ h x (euler x) = ((k + 1 : ℕ) : ℝ) * h x) (y : Coord c) {x : E × Coord c}
    (hx : x ∈ (V : Set E) ×ˢ Metric.ball (0 : Coord c) ε) :
    fderiv ℝ (fun z ↦ fderiv ℝ h z (0, y)) x (euler x) = (k : ℝ) * fderiv ℝ h x (0, y) := by
  have op := isOpen_productTube V c ε
  have cd : ContDiffAt ℝ ∞ h x := sh.contDiffAt (op.mem_nhds hx)
  have second : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) x) x :=
    ((cd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have right : HasFDerivAt (fun z ↦ ((k + 1 : ℕ) : ℝ) * h z)
      (((k + 1 : ℕ) : ℝ) • fderiv ℝ h x) x :=
    (cd.differentiableAt (by simp)).hasFDerivAt.const_mul _
  have same : (fun z ↦ fderiv ℝ h z (euler z)) =ᶠ[𝓝 x] fun z ↦ ((k + 1 : ℕ) : ℝ) * h z :=
    (op.eventually_mem hx).mono euler_eq
  have both : fderiv ℝ h x (0, y) + fderiv ℝ (fderiv ℝ h) x (0, y) (euler x) =
      ((k : ℝ) + 1) * fderiv ℝ h x (0, y) := by
    simpa using congrArg (fun L ↦ L ((0, y) : E × Coord c))
      ((second.clm_apply (hasFDerivAt_euler x)).unique (right.congr_of_eventuallyEq same))
  have outer : fderiv ℝ (fun z ↦ fderiv ℝ h z (0, y)) x (euler x) =
      fderiv ℝ (fderiv ℝ h) x (euler x) (0, y) := by
    rw [(second.clm_apply (hasFDerivAt_const ((0, y) : E × Coord c) x)).fderiv]
    simp
  rw [outer, ← (cd.isSymmSndFDerivAt (by simp)).eq (0, y) (euler x)]
  linarith

/-- The derivative along the Euler field is `∑ yᵢ ∂/∂yᵢ`. -/
private theorem fderiv_euler (h : E × Coord c → ℝ) (x : E × Coord c) :
    fderiv ℝ h x (euler x) = ∑ i, x.2 i * fderiv ℝ h x (0, Pi.single i 1) := by
  have split : euler x = ∑ i, x.2 i • ((0, Pi.single i 1) : E × Coord c) := by
    refine Prod.ext ?_ ?_
    · simp [euler, Prod.fst_sum]
    · simpa [euler, Prod.snd_sum] using pi_eq_sum_univ' x.2
  rw [split, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- The value of a polynomial of degree zero is its coefficient. -/
private theorem value_C (f : smoothOn V) {x : E × Coord c} (hx : x.1 ∈ V) :
    value (C f : Poly V c) x = f.1 ⟨x.1, hx⟩ := by
  simp [value_of_mem _ hx, fibre]

/-- The polynomial `r ∑ Xᵢ Pᵢ` has the value `r ∑ yᵢ Pᵢ(s, y)` at `(s, y)`. -/
private theorem value_C_mul_sum (r : ℝ) (P : Fin c → Poly V c) {x : E × Coord c} (hx : x.1 ∈ V) :
    value (C (algebraMap ℝ (smoothOn V) r) * ∑ i, X i * P i) x =
      r * ∑ i, x.2 i * value (P i) x := by
  simp [value_of_mem _ hx, fibre]

/-- A smooth function with `E h = k h` on a product tube is a homogeneous polynomial of degree `k`
in the normal variables. -/
theorem exists_polynomial (pos : 0 < ε) (k : ℕ) {h : E × Coord c → ℝ}
    (sh : ContDiffOn ℝ ∞ h ((V : Set E) ×ˢ Metric.ball 0 ε))
    (euler_eq : ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, fderiv ℝ h x (euler x) = (k : ℝ) * h x) :
    ∃ P : Poly V c, P.IsHomogeneous k ∧
      ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, h x = value P x := by
  have op := isOpen_productTube V c ε
  induction k generalizing h with
  | zero =>
    -- The function only depends on the base point.
    have smooth : ContDiffOn ℝ ∞ (fun s ↦ h (s, 0)) V :=
      sh.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun s hs ↦ ⟨hs, Metric.mem_ball_self pos⟩
    refine ⟨C ⟨fun s ↦ h (s, 0), _, smooth, fun _ ↦ rfl⟩, isHomogeneous_C _ _, fun x hx ↦ ?_⟩
    rw [value_C _ hx.1]
    exact eq_zero_section
      (fun z hz ↦ (sh.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp))
      (fun z hz ↦ by simpa using euler_eq z hz) hx
  | succ k ih =>
    -- The normal derivatives of `h` are polynomials of degree `k`, and `(k + 1) h = ∑ yᵢ ∂h/∂yᵢ`.
    have step (i : Fin c) := ih (h := fun z ↦ fderiv ℝ h z (0, Pi.single i 1))
      ((sh.fderiv_of_isOpen op (by simp)).clm_apply contDiffOn_const)
      fun x hx ↦ fderiv_normal_euler sh euler_eq (Pi.single i 1) hx
    choose P hom eq using step
    refine ⟨C (algebraMap ℝ (smoothOn V) ((k + 1 : ℕ) : ℝ)⁻¹) * ∑ i, X i * P i, ?_, fun x hx ↦ ?_⟩
    · refine IsHomogeneous.C_mul (IsHomogeneous.sum _ _ _ fun i _ ↦ ?_) _
      rw [add_comm]
      exact (isHomogeneous_X _ i).mul (hom i)
    · rw [value_C_mul_sum _ _ hx.1, eq_inv_mul_iff_mul_eq₀ (by positivity), ← euler_eq x hx,
        fderiv_euler]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← eq i x hx]

/-- If `[E, Y] = w Y`, then the derivative of `L Y` along the Euler field is `w L Y` plus the value
of `L` at the normal part of `Y`. -/
private theorem fderiv_functional_euler (L : E × Coord c →L[ℝ] ℝ) {w : ℝ}
    {Y : E × Coord c → E × Coord c} {x : E × Coord c} (dY : DifferentiableAt ℝ Y x)
    (bracket : lieBracket ℝ euler Y x = w • Y x) :
    fderiv ℝ (fun z ↦ L (Y z)) x (euler x) = w * L (Y x) + L (0, (Y x).2) := by
  have ray : fderiv ℝ Y x (euler x) = w • Y x + (0, (Y x).2) := by
    rw [← bracket, lieBracket_euler, sub_add_cancel]
  have chain : fderiv ℝ (fun z ↦ L (Y z)) x = L.comp (fderiv ℝ Y x) :=
    (L.hasFDerivAt.comp x dY.hasFDerivAt).fderiv
  rw [chain, ContinuousLinearMap.comp_apply, ray, map_add, map_smul, smul_eq_mul]

/-- The coefficients of a field with `[E, Y] = w Y` are homogeneous polynomials in the normal
variables, of degree `w` for the tangential ones and of degree `w + 1` for the normal ones. -/
theorem exists_polynomial_coefficients (pos : 0 < ε) {w : ℕ} {Y : E × Coord c → E × Coord c}
    (sY : ContDiffOn ℝ ∞ Y ((V : Set E) ×ˢ Metric.ball 0 ε))
    (bracket : ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, lieBracket ℝ euler Y x = (w : ℝ) • Y x) :
    (∀ φ : E →L[ℝ] ℝ, ∃ P : Poly V c, P.IsHomogeneous w ∧
      ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, φ (Y x).1 = value P x) ∧
    ∀ j, ∃ P : Poly V c, P.IsHomogeneous (w + 1) ∧
      ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, (Y x).2 j = value P x := by
  have dY (x : E × Coord c) (hx : x ∈ (V : Set E) ×ˢ Metric.ball (0 : Coord c) ε) :
      DifferentiableAt ℝ Y x :=
    (sY.contDiffAt ((isOpen_productTube V c ε).mem_nhds hx)).differentiableAt (by simp)
  constructor
  · intro φ
    let L : E × Coord c →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.fst ℝ E (Coord c))
    refine exists_polynomial pos w (h := fun x ↦ L (Y x)) (L.contDiff.comp_contDiffOn sY)
      fun x hx ↦ ?_
    rw [fderiv_functional_euler L (dY x hx) (bracket x hx)]
    simp [L]
  · intro j
    let L : E × Coord c →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ E (Coord c))
    refine exists_polynomial pos (w + 1) (h := fun x ↦ L (Y x)) (L.contDiff.comp_contDiffOn sY)
      fun x hx ↦ ?_
    rw [fderiv_functional_euler L (dY x hx) (bracket x hx)]
    simp [L, add_mul]

end Resolution
