module

public import Resolution.Analysis.ControlData
public import Resolution.Analysis.Semialgebraic
public import Resolution.Quadratic.Whitney
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Control data for the family of corank two

Let the smooth function `a` vanish exactly for `s ≤ 0`. The common zeros of the fields of the forms
`x² + a(s) y²` on `ℝ³` are the set `Z = {x = 0, s ≤ 0} ∪ {x = y = 0}` in the space `ℝ × ℝ³` with the
coordinates `(s, (x, y, z))`. The five sets `degenerateStratum i` are a Whitney stratification of
the whole space, and the last four of them are a stratification of `Z`
(`degenerateForm_isWhitneyStratification`). This file completes the statements of Proposition 9.6
of the paper and of the text after its proof:

* the strata and the set `Z` are semialgebraic (`isSemialgebraic_degenerateStratum`);
* the stratification has control data in the sense of Thom and Mather
  (`degenerateStratum_isControlData`). The neighborhoods of the strata are tubular neighborhoods
  (`degenerateStratum_isTube` in `Resolution.Examples.ControlTubes`).

The theorem `degenerateForm_semialgebraic_controlData` collects the statements about `Z`.

The control data are given by explicit formulas. The retraction `π` to a stratum and the squared
distance `ρ` from it are

* `π = (-√(s² + x²), (0, y, z))` and `ρ = x²` for the stratum `{x = 0, s < 0}`;
* `π = (0, (0, ±√(s² + x² + y²), z))` and `ρ = s² + x²` for the stratum `{x = s = 0, y ≠ 0}`, with
  the sign of `y`;
* `π = (√(s² + x² + y²), (0, 0, z))` and `ρ = x² + y²` for the stratum `{x = y = 0, s > 0}`;
* `π = (0, (0, 0, z))` and `ρ = s² + x² + y²` for the line `{x = y = s = 0}`.

With these square roots the retraction to a larger stratum preserves the squared distances from the
smaller strata in its closure; the linear projections do not. The control data belong to the
stratified space only. No compatibility with the module of vector fields of the forms is claimed.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial Topology TopologicalSpace
open scoped ContDiff

namespace Resolution

/-! ### A square root with a sign -/

/-- The number with the sign of `t` and the square `t ^ 2 + w`, for `t ≠ 0` and `t ^ 2 + w > 0`. -/
def signedRoot (t w : ℝ) : ℝ := t * √(1 + w / t ^ 2)

theorem signedRoot_sq {t w : ℝ} (ht : t ≠ 0) (h : 0 ≤ t ^ 2 + w) :
    signedRoot t w ^ 2 = t ^ 2 + w := by
  have pos : 0 < t ^ 2 := by positivity
  have eq : 1 + w / t ^ 2 = (t ^ 2 + w) / t ^ 2 := by field_simp
  rw [signedRoot, mul_pow, Real.sq_sqrt (eq ▸ div_nonneg h pos.le), eq, mul_div_cancel₀ _ pos.ne']

theorem signedRoot_zero (t : ℝ) : signedRoot t 0 = t := by simp [signedRoot]

/-- The root has the sign of `t`. -/
theorem signedRoot_pos_iff {t w : ℝ} (ht : t ≠ 0) (h : 0 < t ^ 2 + w) :
    0 < signedRoot t w ↔ 0 < t := by
  have pos : 0 < t ^ 2 := by positivity
  have eq : 1 + w / t ^ 2 = (t ^ 2 + w) / t ^ 2 := by field_simp
  exact mul_pos_iff_of_pos_right (Real.sqrt_pos.mpr (eq ▸ div_pos h pos))

theorem signedRoot_neg_iff {t w : ℝ} (ht : t ≠ 0) (h : 0 < t ^ 2 + w) :
    signedRoot t w < 0 ↔ t < 0 := by
  have pos : 0 < t ^ 2 := by positivity
  have eq : 1 + w / t ^ 2 = (t ^ 2 + w) / t ^ 2 := by field_simp
  have root := Real.sqrt_pos.mpr (eq ▸ div_pos h pos)
  exact ⟨fun h ↦ by_contra fun h' ↦ (mul_nonneg (not_lt.mp h') root.le).not_gt h,
    fun h ↦ mul_neg_of_neg_of_pos h root⟩

theorem signedRoot_ne_zero {t w : ℝ} (ht : t ≠ 0) (h : 0 < t ^ 2 + w) : signedRoot t w ≠ 0 := by
  intro zero
  have := signedRoot_sq ht h.le
  rw [zero] at this
  linarith

theorem signedRoot_eq_sqrt {t w : ℝ} (ht : 0 < t) (h : 0 < t ^ 2 + w) :
    signedRoot t w = √(t ^ 2 + w) := by
  rw [← signedRoot_sq ht.ne' h.le, Real.sqrt_sq ((signedRoot_pos_iff ht.ne' h).mpr ht).le]

theorem signedRoot_eq_neg_sqrt {t w : ℝ} (ht : t < 0) (h : 0 < t ^ 2 + w) :
    signedRoot t w = -√(t ^ 2 + w) := by
  rw [← signedRoot_sq ht.ne h.le, Real.sqrt_sq_eq_abs,
    abs_of_neg ((signedRoot_neg_iff ht.ne h).mpr ht), neg_neg]

/-- Two roots in succession are one root. -/
theorem signedRoot_signedRoot {t w w' : ℝ} (ht : t ≠ 0) (h : 0 < t ^ 2 + w)
    (h' : 0 < t ^ 2 + w + w') : signedRoot (signedRoot t w) w' = signedRoot t (w + w') := by
  have ne := signedRoot_ne_zero ht h
  have sq := signedRoot_sq ht h.le
  have left : 0 < signedRoot t w ^ 2 + w' := by rwa [sq]
  have right : 0 < t ^ 2 + (w + w') := by rwa [← add_assoc]
  obtain neg | pos := ht.lt_or_gt
  · rw [signedRoot_eq_neg_sqrt ((signedRoot_neg_iff ht h).mpr neg) left,
      signedRoot_eq_neg_sqrt neg right, sq, add_assoc]
  · rw [signedRoot_eq_sqrt ((signedRoot_pos_iff ht h).mpr pos) left,
      signedRoot_eq_sqrt pos right, sq, add_assoc]

section Smooth

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {t w : X → ℝ} {x : X}

theorem contDiffAt_signedRoot (ht : ContDiffAt ℝ ∞ t x) (hw : ContDiffAt ℝ ∞ w x) (ne : t x ≠ 0)
    (pos : 0 < t x ^ 2 + w x) : ContDiffAt ℝ ∞ (fun y ↦ signedRoot (t y) (w y)) x := by
  have sq : 0 < t x ^ 2 := by positivity
  have eq : 1 + w x / t x ^ 2 = (t x ^ 2 + w x) / t x ^ 2 := by field_simp
  exact ht.mul ((contDiffAt_const.add (hw.div (ht.pow 2) sq.ne')).sqrt
    (eq ▸ (div_pos pos sq).ne'))

/-- The derivative of the root, computed from the derivative of its square. -/
theorem hasFDerivAt_signedRoot {t' w' : X →L[ℝ] ℝ} (ht : ContDiffAt ℝ ∞ t x)
    (hw : ContDiffAt ℝ ∞ w x) (ht' : HasFDerivAt t t' x) (hw' : HasFDerivAt w w' x)
    (ne : t x ≠ 0) (pos : 0 < t x ^ 2 + w x) :
    HasFDerivAt (fun y ↦ signedRoot (t y) (w y))
      ((signedRoot (t x) (w x))⁻¹ • (t x • t' + (2⁻¹ : ℝ) • w')) x := by
  have root := (contDiffAt_signedRoot ht hw ne pos).differentiableAt (by simp)
  have ne' := signedRoot_ne_zero ne pos
  have near : (fun y ↦ signedRoot (t y) (w y) ^ 2) =ᶠ[𝓝 x] fun y ↦ t y ^ 2 + w y := by
    have cont : ContinuousAt (fun y ↦ t y ^ 2 + w y) x :=
      (ht.continuousAt.pow 2).add hw.continuousAt
    filter_upwards [ht.continuousAt.eventually_ne ne, cont.eventually_const_lt pos] with y h h'
    exact signedRoot_sq h h'.le
  have square := (root.hasFDerivAt.pow 2).unique
    (((ht'.pow 2).add hw').congr_of_eventuallyEq near)
  refine root.hasFDerivAt.congr_fderiv ?_
  rw [eq_inv_smul_iff₀ ne']
  ext v
  have := congrArg (· v) square
  simp at this ⊢
  linarith

end Smooth

/-! ### The neighborhoods, the retractions and the distances -/

/-- The neighborhoods of the five strata: the first stratum itself, `{s < 0}`,
`{s ^ 2 + x ^ 2 < y ^ 2}`, `{s > 0, x ^ 2 + y ^ 2 < s ^ 2}` and `{s ^ 2 + x ^ 2 + y ^ 2 < 1}`. -/
def controlTube : Fin 5 → Set (ℝ × Coord 3) :=
  ![degenerateStratum 0, {p : ℝ × Coord 3 | p.1 < 0},
    {p : ℝ × Coord 3 | p.1 ^ 2 + p.2 0 ^ 2 < p.2 1 ^ 2},
    {p : ℝ × Coord 3 | 0 < p.1 ∧ p.2 0 ^ 2 + p.2 1 ^ 2 < p.1 ^ 2},
    {p : ℝ × Coord 3 | p.1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2 < 1}]

/-- The retractions of the neighborhoods to the five strata. The first one is the identity; the
formulas for the others are in the theorem `controlProj_apply`. -/
def controlProj : Fin 5 → ℝ × Coord 3 → ℝ × Coord 3 :=
  ![fun p ↦ p, fun p ↦ (signedRoot p.1 (p.2 0 ^ 2), ![0, p.2 1, p.2 2]),
    fun p ↦ (0, ![0, signedRoot (p.2 1) (p.1 ^ 2 + p.2 0 ^ 2), p.2 2]),
    fun p ↦ (signedRoot p.1 (p.2 0 ^ 2 + p.2 1 ^ 2), ![0, 0, p.2 2]),
    fun p ↦ (0, ![0, 0, p.2 2])]

/-- The squared distances from the five strata: zero on the first neighborhood, which is the open
stratum, and `x ^ 2`, `s ^ 2 + x ^ 2`, `x ^ 2 + y ^ 2` and `s ^ 2 + x ^ 2 + y ^ 2` on the others. -/
def controlDist : Fin 5 → ℝ × Coord 3 → ℝ :=
  ![fun _ ↦ 0, fun p ↦ p.2 0 ^ 2, fun p ↦ p.1 ^ 2 + p.2 0 ^ 2, fun p ↦ p.2 0 ^ 2 + p.2 1 ^ 2,
    fun p ↦ p.1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2]

/-- The retractions to the four strata of the set of zeros, with the coordinates
`(s, (x, y, z))`. -/
theorem controlProj_apply (p : ℝ × Coord 3) :
    (p.1 < 0 → controlProj 1 p = (-√(p.1 ^ 2 + p.2 0 ^ 2), ![0, p.2 1, p.2 2])) ∧
      (0 < p.2 1 →
        controlProj 2 p = (0, ![0, √(p.1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2), p.2 2])) ∧
      (p.2 1 < 0 →
        controlProj 2 p = (0, ![0, -√(p.1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2), p.2 2])) ∧
      (0 < p.1 → controlProj 3 p = (√(p.1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2), ![0, 0, p.2 2])) ∧
      controlProj 4 p = (0, ![0, 0, p.2 2]) := by
  have comm : p.2 1 ^ 2 + (p.1 ^ 2 + p.2 0 ^ 2) = p.1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2 := add_comm _ _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, rfl⟩
  · exact congrArg (fun r ↦ (r, (![0, p.2 1, p.2 2] : Coord 3)))
      (signedRoot_eq_neg_sqrt h (by have := h.ne; positivity))
  · exact congrArg (fun r ↦ ((0 : ℝ), (![0, r, p.2 2] : Coord 3)))
      ((signedRoot_eq_sqrt h (by positivity)).trans (by rw [comm]))
  · exact congrArg (fun r ↦ ((0 : ℝ), (![0, r, p.2 2] : Coord 3)))
      ((signedRoot_eq_neg_sqrt h (by have := h.ne; positivity)).trans (by rw [comm]))
  · exact congrArg (fun r ↦ (r, (![0, 0, p.2 2] : Coord 3)))
      ((signedRoot_eq_sqrt h (by positivity)).trans (by rw [add_assoc]))

/-! ### The submersions -/

/-- The coordinate `s` as a linear function. -/
private abbrev controlS : ℝ × Coord 3 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Coord 3)

/-- The coordinates `x`, `y`, `z` as linear functions. -/
private abbrev controlY (i : Fin 3) : ℝ × Coord 3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Coord 3))

private theorem control_sq (l : ℝ × Coord 3 →L[ℝ] ℝ) (p : ℝ × Coord 3) :
    HasFDerivAt (fun q ↦ l q ^ 2) ((2 * l p) • l) p := by
  simpa using l.hasFDerivAt.pow 2

/-- The derivative of a map that is given by its four components. -/
private theorem control_hasFDerivAt {f₀ f₁ f₂ f₃ : ℝ × Coord 3 → ℝ}
    {l₀ l₁ l₂ l₃ : ℝ × Coord 3 →L[ℝ] ℝ} {p : ℝ × Coord 3} (h₀ : HasFDerivAt f₀ l₀ p)
    (h₁ : HasFDerivAt f₁ l₁ p) (h₂ : HasFDerivAt f₂ l₂ p) (h₃ : HasFDerivAt f₃ l₃ p) :
    HasFDerivAt (fun q ↦ (f₀ q, (![f₁ q, f₂ q, f₃ q] : Coord 3)))
      (l₀.prod (ContinuousLinearMap.pi ![l₁, l₂, l₃])) p :=
  h₀.prodMk (hasFDerivAt_pi.mpr fun i ↦ by fin_cases i; exacts [h₁, h₂, h₃])

/-- Two maps with given derivatives define a submersion of `A` to `B × ℝ` if the derivatives take
all pairs of values. -/
private theorem control_submersion {π : ℝ × Coord 3 → ℝ × Coord 3} {ρ : ℝ × Coord 3 → ℝ}
    {L : ℝ × Coord 3 →L[ℝ] ℝ × Coord 3} {l : ℝ × Coord 3 →L[ℝ] ℝ} {p : ℝ × Coord 3}
    (hπ : HasFDerivAt π L p) (hρ : HasFDerivAt ρ l p) {A B : Submodule ℝ (ℝ × Coord 3)}
    (maps : ∀ u ∈ A, L u ∈ B) (surj : ∀ v ∈ B, ∀ r, ∃ u ∈ A, L u = v ∧ l u = r) :
    A.map ((fderiv ℝ π p).prod (fderiv ℝ ρ p) : ℝ × Coord 3 →ₗ[ℝ] (ℝ × Coord 3) × ℝ) =
      B.prod ⊤ := by
  rw [hπ.fderiv, hρ.fderiv]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨maps u hu, trivial⟩
  · rintro ⟨v, r⟩ ⟨hv, -⟩
    obtain ⟨u, hu, rfl, rfl⟩ := surj v hv r
    exact ⟨u, hu, rfl⟩

private theorem control_mem_tangent (u : ℝ × Coord 3) :
    u ∈ degenerateTangent 0 ∧ (u ∈ degenerateTangent 1 ↔ u.2 0 = 0) ∧
      (u ∈ degenerateTangent 2 ↔ u.2 0 = 0 ∧ u.1 = 0) ∧
      (u ∈ degenerateTangent 3 ↔ u.2 0 = 0 ∧ u.2 1 = 0) ∧
      (u ∈ degenerateTangent 4 ↔ (u.2 0 = 0 ∧ u.2 1 = 0) ∧ u.1 = 0) :=
  ⟨trivial, .rfl, .rfl, .rfl, .rfl⟩

/-- The submersion to the line `x = y = s = 0`: the derivatives take all pairs of values on a
subspace that contains the radial vector and the direction of `z`. -/
private theorem control_submersion_four {p : ℝ × Coord 3}
    (pos : 0 < p.1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2) {A : Submodule ℝ (ℝ × Coord 3)}
    (radial : (p.1, ![p.2 0, p.2 1, 0]) ∈ A) (axis : ((0 : ℝ), ![0, 0, 1]) ∈ A) :
    A.map ((fderiv ℝ (controlProj 4) p).prod (fderiv ℝ (controlDist 4) p) :
      ℝ × Coord 3 →ₗ[ℝ] (ℝ × Coord 3) × ℝ) = (degenerateTangent 4).prod ⊤ := by
  refine control_submersion
    (control_hasFDerivAt (hasFDerivAt_const 0 p) (hasFDerivAt_const 0 p) (hasFDerivAt_const 0 p)
      (controlY 2).hasFDerivAt)
    (((control_sq controlS p).add (control_sq (controlY 0) p)).add (control_sq (controlY 1) p))
    (fun u _ ↦ ?_) fun v hv r ↦ ?_
  · simp [control_mem_tangent]
  · obtain ⟨⟨h₀, h₁⟩, h⟩ := (control_mem_tangent v).2.2.2.2.mp hv
    refine ⟨(r / (2 * (p.1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2))) • (p.1, ![p.2 0, p.2 1, 0]) +
      v.2 2 • ((0 : ℝ), ![0, 0, 1]), A.add_mem (A.smul_mem _ radial) (A.smul_mem _ axis), ?_, ?_⟩
    · refine Prod.ext (by simp [h]) (funext fun i ↦ ?_)
      fin_cases i <;> simp [h₀, h₁]
    · simp
      field_simp

/-- The submersion to the stratum `{x = y = 0, s > 0}`. -/
private theorem control_submersion_three {p : ℝ × Coord 3} (hs : p.1 ≠ 0)
    (pos : 0 < p.2 0 ^ 2 + p.2 1 ^ 2) :
    (⊤ : Submodule ℝ (ℝ × Coord 3)).map
      ((fderiv ℝ (controlProj 3) p).prod (fderiv ℝ (controlDist 3) p) :
        ℝ × Coord 3 →ₗ[ℝ] (ℝ × Coord 3) × ℝ) = (degenerateTangent 3).prod ⊤ := by
  have root := signedRoot_ne_zero hs (w := p.2 0 ^ 2 + p.2 1 ^ 2) (by positivity)
  have square := (control_sq (controlY 0) p).add (control_sq (controlY 1) p)
  refine control_submersion
    (control_hasFDerivAt (hasFDerivAt_signedRoot (t := fun q ↦ q.1)
      (w := fun q ↦ q.2 0 ^ 2 + q.2 1 ^ 2) (by fun_prop) (by fun_prop) controlS.hasFDerivAt square
        hs (by positivity)) (hasFDerivAt_const 0 p) (hasFDerivAt_const 0 p)
      (controlY 2).hasFDerivAt) square (fun u _ ↦ ?_) fun v hv r ↦ ?_
  · simp [control_mem_tangent]
  · obtain ⟨h₀, h₁⟩ := (control_mem_tangent v).2.2.2.1.mp hv
    refine ⟨((signedRoot p.1 (p.2 0 ^ 2 + p.2 1 ^ 2) * v.1 - r / 2) / p.1,
      ![r / (2 * (p.2 0 ^ 2 + p.2 1 ^ 2)) * p.2 0, r / (2 * (p.2 0 ^ 2 + p.2 1 ^ 2)) * p.2 1,
        v.2 2]), trivial, ?_, ?_⟩
    · refine Prod.ext ?_ (funext fun i ↦ ?_)
      · simp
        generalize signedRoot p.1 (p.2 0 ^ 2 + p.2 1 ^ 2) = η at root ⊢
        field_simp
        ring
      · fin_cases i <;> simp [h₀, h₁]
    · simp
      field_simp

/-- The submersion to the stratum `{x = s = 0, y ≠ 0}`: the derivatives take all pairs of values on
the whole space, and on the subspace `{x = 0}` at the points with `x = 0`. -/
private theorem control_submersion_two {p : ℝ × Coord 3} (hy : p.2 1 ≠ 0)
    (pos : 0 < p.1 ^ 2 + p.2 0 ^ 2) {A : Submodule ℝ (ℝ × Coord 3)}
    (hA : ∀ u : ℝ × Coord 3, (p.2 0 = 0 → u.2 0 = 0) → u ∈ A) :
    A.map ((fderiv ℝ (controlProj 2) p).prod (fderiv ℝ (controlDist 2) p) :
        ℝ × Coord 3 →ₗ[ℝ] (ℝ × Coord 3) × ℝ) = (degenerateTangent 2).prod ⊤ := by
  have root := signedRoot_ne_zero hy (w := p.1 ^ 2 + p.2 0 ^ 2) (by positivity)
  have square := (control_sq controlS p).add (control_sq (controlY 0) p)
  refine control_submersion
    (control_hasFDerivAt (hasFDerivAt_const 0 p) (hasFDerivAt_const 0 p)
      (hasFDerivAt_signedRoot (t := fun q ↦ q.2 1) (w := fun q ↦ q.1 ^ 2 + q.2 0 ^ 2)
        (by fun_prop) (by fun_prop) (controlY 1).hasFDerivAt square hy (by positivity))
      (controlY 2).hasFDerivAt) square (fun u _ ↦ ?_) fun v hv r ↦ ?_
  · simp [control_mem_tangent]
  · obtain ⟨h₀, h⟩ := (control_mem_tangent v).2.2.1.mp hv
    refine ⟨(r / (2 * (p.1 ^ 2 + p.2 0 ^ 2)) * p.1, ![r / (2 * (p.1 ^ 2 + p.2 0 ^ 2)) * p.2 0,
      (signedRoot (p.2 1) (p.1 ^ 2 + p.2 0 ^ 2) * v.2 1 - r / 2) / p.2 1, v.2 2]),
        hA _ fun zero ↦ by simp [zero], ?_, ?_⟩
    · refine Prod.ext (by simp [h]) (funext fun i ↦ ?_)
      fin_cases i
      · simp [h₀]
      · simp
        generalize signedRoot (p.2 1) (p.1 ^ 2 + p.2 0 ^ 2) = η at root ⊢
        field_simp
        ring
      · simp
    · simp
      field_simp

/-- The submersion to the stratum `{x = 0, s < 0}`. -/
private theorem control_submersion_one {p : ℝ × Coord 3} (hs : p.1 ≠ 0) (hx : p.2 0 ≠ 0) :
    (⊤ : Submodule ℝ (ℝ × Coord 3)).map
      ((fderiv ℝ (controlProj 1) p).prod (fderiv ℝ (controlDist 1) p) :
        ℝ × Coord 3 →ₗ[ℝ] (ℝ × Coord 3) × ℝ) = (degenerateTangent 1).prod ⊤ := by
  have root := signedRoot_ne_zero hs (w := p.2 0 ^ 2) (by positivity)
  have square := control_sq (controlY 0) p
  refine control_submersion
    (control_hasFDerivAt (hasFDerivAt_signedRoot (t := fun q ↦ q.1) (w := fun q ↦ q.2 0 ^ 2)
      (by fun_prop) (by fun_prop) controlS.hasFDerivAt square hs (by positivity))
      (hasFDerivAt_const 0 p) (controlY 1).hasFDerivAt (controlY 2).hasFDerivAt) square
        (fun u _ ↦ ?_) fun v hv r ↦ ?_
  · simp [control_mem_tangent]
  · have h₀ := (control_mem_tangent v).2.1.mp hv
    refine ⟨((signedRoot p.1 (p.2 0 ^ 2) * v.1 - r / 2) / p.1, ![r / (2 * p.2 0), v.2 1, v.2 2]),
      trivial, ?_, ?_⟩
    · refine Prod.ext ?_ (funext fun i ↦ ?_)
      · simp
        generalize signedRoot p.1 (p.2 0 ^ 2) = η at root ⊢
        field_simp
        ring
      · fin_cases i <;> simp [h₀]
    · simp
      field_simp

/-! ### The incidence of the strata and the neighborhoods -/

private theorem control_mem_tube (p : ℝ × Coord 3) :
    (p ∈ controlTube 0 ↔ p.2 0 ≠ 0 ∨ 0 < p.1 ∧ p.2 1 ≠ 0) ∧ (p ∈ controlTube 1 ↔ p.1 < 0) ∧
      (p ∈ controlTube 2 ↔ p.1 ^ 2 + p.2 0 ^ 2 < p.2 1 ^ 2) ∧
      (p ∈ controlTube 3 ↔ 0 < p.1 ∧ p.2 0 ^ 2 + p.2 1 ^ 2 < p.1 ^ 2) ∧
      (p ∈ controlTube 4 ↔ p.1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2 < 1) :=
  ⟨.rfl, .rfl, .rfl, .rfl, .rfl⟩

private theorem control_isOpen (i : Fin 5) : IsOpen (controlTube i) := by
  have ne (i : Fin 3) : IsOpen {p : ℝ × Coord 3 | p.2 i ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have pos : IsOpen {p : ℝ × Coord 3 | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have two : IsOpen {p : ℝ × Coord 3 | p.1 ^ 2 + p.2 0 ^ 2 < p.2 1 ^ 2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have three : IsOpen {p : ℝ × Coord 3 | p.2 0 ^ 2 + p.2 1 ^ 2 < p.1 ^ 2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have four : IsOpen {p : ℝ × Coord 3 | p.1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  match i with
  | 0 => exact (ne 0).union (pos.inter (ne 1))
  | 1 => exact isOpen_lt continuous_fst continuous_const
  | 2 => exact two
  | 3 => exact pos.inter three
  | 4 => exact four

private theorem control_subset (i : Fin 5) : degenerateStratum i ⊆ controlTube i := by
  intro p hp
  match i with
  | 0 => exact hp
  | 1 => exact hp.2
  | 2 =>
    obtain ⟨h₀, h, h₁⟩ := (mem_degenerateStratum p).2.2.1.mp hp
    have pos : 0 < p.2 1 ^ 2 := by positivity
    rw [(control_mem_tube p).2.2.1, h₀, h]
    simpa using pos
  | 3 =>
    obtain ⟨h₀, h₁, h⟩ := (mem_degenerateStratum p).2.2.2.1.mp hp
    have pos : 0 < p.1 ^ 2 := by positivity
    rw [(control_mem_tube p).2.2.2.1, h₀, h₁]
    exact ⟨h, by simpa using pos⟩
  | 4 =>
    obtain ⟨h₀, h₁, h⟩ := (mem_degenerateStratum p).2.2.2.2.mp hp
    rw [(control_mem_tube p).2.2.2.2, h₀, h₁, h]
    norm_num

/-- A neighborhood only meets the strata whose closure contains the stratum. -/
private theorem control_subset_closure (i j : Fin 5)
    (h : (controlTube i ∩ degenerateStratum j).Nonempty) :
    degenerateStratum i ⊆ closure (degenerateStratum j) := by
  obtain ⟨p, hi, hj⟩ := h
  rw [closure_degenerateStratum]
  intro q hq
  fin_cases i <;> fin_cases j <;> simp [controlTube, degenerateStratum] at hi hj hq ⊢ <;>
    first | grind | nlinarith [sq_nonneg p.1, sq_nonneg (p.2 0), sq_nonneg (p.2 1)]

/-- The neighborhoods of two strata are disjoint, unless one stratum is contained in the closure of
the other one. -/
private theorem control_comparable (i j : Fin 5) (h : (controlTube i ∩ controlTube j).Nonempty) :
    degenerateStratum i ⊆ closure (degenerateStratum j) ∨
      degenerateStratum j ⊆ closure (degenerateStratum i) := by
  obtain ⟨p, hi, hj⟩ := h
  simp only [closure_degenerateStratum, Set.subset_def]
  fin_cases i <;> fin_cases j <;> simp [controlTube, degenerateStratum] at hi hj ⊢ <;>
    first | grind | (exfalso; nlinarith [sq_nonneg p.1, sq_nonneg (p.2 0), sq_nonneg (p.2 1)])

/-! ### The retractions and the distances -/

/-- At the points of the second, third and fourth neighborhood, the roots in the definition of the
retractions are applied to a nonzero number, and their squares are positive. -/
theorem controlTube_ne_zero {p : ℝ × Coord 3} :
    (p ∈ controlTube 1 → p.1 ≠ 0 ∧ 0 < p.1 ^ 2 + p.2 0 ^ 2) ∧
      (p ∈ controlTube 2 → p.2 1 ≠ 0 ∧ 0 < p.2 1 ^ 2 + (p.1 ^ 2 + p.2 0 ^ 2)) ∧
      (p ∈ controlTube 3 → p.1 ≠ 0 ∧ 0 < p.1 ^ 2 + (p.2 0 ^ 2 + p.2 1 ^ 2)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have ne : p.1 ≠ 0 := ne_of_lt h
    exact ⟨ne, by positivity⟩
  · have lt : p.1 ^ 2 + p.2 0 ^ 2 < p.2 1 ^ 2 := h
    have ne : p.2 1 ≠ 0 := fun zero ↦ by
      rw [zero] at lt
      nlinarith [sq_nonneg p.1, sq_nonneg (p.2 0)]
    exact ⟨ne, by positivity⟩
  · have ne : p.1 ≠ 0 := (show 0 < p.1 from h.1).ne'
    exact ⟨ne, by positivity⟩

/-- A map is smooth if its four components are smooth. -/
private theorem control_contDiffAt {f₀ f₁ f₂ f₃ : ℝ × Coord 3 → ℝ} {p : ℝ × Coord 3}
    (h₀ : ContDiffAt ℝ ∞ f₀ p) (h₁ : ContDiffAt ℝ ∞ f₁ p) (h₂ : ContDiffAt ℝ ∞ f₂ p)
    (h₃ : ContDiffAt ℝ ∞ f₃ p) :
    ContDiffAt ℝ ∞ (fun q ↦ (f₀ q, (![f₁ q, f₂ q, f₃ q] : Coord 3))) p :=
  h₀.prodMk (contDiffAt_pi.mpr fun i ↦ by fin_cases i; exacts [h₁, h₂, h₃])

private theorem control_contDiffOn_proj (i : Fin 5) :
    ContDiffOn ℝ ∞ (controlProj i) (controlTube i) := by
  intro p hp
  have root {t w : ℝ × Coord 3 → ℝ} (ht : ContDiffAt ℝ ∞ t p) (hw : ContDiffAt ℝ ∞ w p)
      (h : t p ≠ 0 ∧ 0 < t p ^ 2 + w p) : ContDiffAt ℝ ∞ (fun q ↦ signedRoot (t q) (w q)) p :=
    contDiffAt_signedRoot ht hw h.1 h.2
  refine ContDiffAt.contDiffWithinAt ?_
  match i with
  | 0 => exact contDiffAt_id
  | 1 =>
    exact control_contDiffAt (root (t := fun q ↦ q.1) (w := fun q ↦ q.2 0 ^ 2) (by fun_prop)
      (by fun_prop) (controlTube_ne_zero.1 hp)) (by fun_prop) (by fun_prop) (by fun_prop)
  | 2 =>
    exact control_contDiffAt (by fun_prop) (by fun_prop) (root (t := fun q ↦ q.2 1)
      (w := fun q ↦ q.1 ^ 2 + q.2 0 ^ 2) (by fun_prop) (by fun_prop) (controlTube_ne_zero.2.1 hp))
        (by fun_prop)
  | 3 =>
    exact control_contDiffAt (root (t := fun q ↦ q.1) (w := fun q ↦ q.2 0 ^ 2 + q.2 1 ^ 2)
      (by fun_prop) (by fun_prop) (controlTube_ne_zero.2.2 hp)) (by fun_prop) (by fun_prop)
        (by fun_prop)
  | 4 => exact control_contDiffAt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

private theorem control_contDiff_dist (i : Fin 5) : ContDiff ℝ ∞ (controlDist i) := by
  have coordinate (i : Fin 3) : ContDiff ℝ ∞ fun p : ℝ × Coord 3 ↦ p.2 i ^ 2 := by fun_prop
  have parameter : ContDiff ℝ ∞ fun p : ℝ × Coord 3 ↦ p.1 ^ 2 := by fun_prop
  match i with
  | 0 => exact contDiff_const
  | 1 => exact coordinate 0
  | 2 => exact parameter.add (coordinate 0)
  | 3 => exact (coordinate 0).add (coordinate 1)
  | 4 => exact (parameter.add (coordinate 0)).add (coordinate 1)

private theorem control_mapsTo (i : Fin 5) :
    Set.MapsTo (controlProj i) (controlTube i) (degenerateStratum i) := by
  intro p hp
  match i with
  | 0 => exact hp
  | 1 =>
    obtain ⟨ne, pos⟩ := controlTube_ne_zero.1 hp
    exact ⟨rfl, (signedRoot_neg_iff ne pos).mpr hp⟩
  | 2 =>
    obtain ⟨ne, pos⟩ := controlTube_ne_zero.2.1 hp
    exact ⟨rfl, rfl, signedRoot_ne_zero ne pos⟩
  | 3 =>
    obtain ⟨ne, pos⟩ := controlTube_ne_zero.2.2 hp
    exact ⟨rfl, rfl, (signedRoot_pos_iff ne pos).mpr hp.1⟩
  | 4 => exact ⟨rfl, rfl, rfl⟩

private theorem control_proj_eq (i : Fin 5) (p : ℝ × Coord 3) (hp : p ∈ degenerateStratum i) :
    controlProj i p = p := by
  have ext {f₀ f₁ f₂ : ℝ} (h₀ : f₀ = p.1) (h₁ : f₁ = p.2 0) (h₂ : f₂ = p.2 1) :
      (f₀, (![f₁, f₂, p.2 2] : Coord 3)) = p :=
    Prod.ext h₀ (funext fun i ↦ by fin_cases i; exacts [h₁, h₂, rfl])
  match i with
  | 0 => rfl
  | 1 =>
    obtain ⟨h₀, -⟩ := (mem_degenerateStratum p).2.1.mp hp
    exact ext (by simp [h₀, signedRoot_zero]) h₀.symm rfl
  | 2 =>
    obtain ⟨h₀, h, -⟩ := (mem_degenerateStratum p).2.2.1.mp hp
    exact ext h.symm h₀.symm (by simp [h₀, h, signedRoot_zero])
  | 3 =>
    obtain ⟨h₀, h₁, -⟩ := (mem_degenerateStratum p).2.2.2.1.mp hp
    exact ext (by simp [h₀, h₁, signedRoot_zero]) h₀.symm h₁.symm
  | 4 =>
    obtain ⟨h₀, h₁, h⟩ := (mem_degenerateStratum p).2.2.2.2.mp hp
    exact ext h.symm h₀.symm h₁.symm

private theorem control_nonneg (i : Fin 5) (p : ℝ × Coord 3) : 0 ≤ controlDist i p := by
  match i with
  | 0 => exact le_rfl
  | 1 => exact sq_nonneg (p.2 0)
  | 2 => exact add_nonneg (sq_nonneg p.1) (sq_nonneg (p.2 0))
  | 3 => exact add_nonneg (sq_nonneg (p.2 0)) (sq_nonneg (p.2 1))
  | 4 => exact add_nonneg (add_nonneg (sq_nonneg p.1) (sq_nonneg (p.2 0))) (sq_nonneg (p.2 1))

private theorem control_dist_eq_zero_iff (i : Fin 5) (p : ℝ × Coord 3) (hp : p ∈ controlTube i) :
    controlDist i p = 0 ↔ p ∈ degenerateStratum i := by
  have sum {u v : ℝ} : u ^ 2 + v ^ 2 = 0 ↔ u = 0 ∧ v = 0 := by
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg u) (sq_nonneg v), sq_eq_zero_iff, sq_eq_zero_iff]
  match i with
  | 0 => exact ⟨fun _ ↦ hp, fun _ ↦ rfl⟩
  | 1 => exact sq_eq_zero_iff.trans ⟨fun h ↦ ⟨h, hp⟩, fun h ↦ h.1⟩
  | 2 =>
    exact sum.trans ⟨fun h ↦ ⟨h.2, h.1, (controlTube_ne_zero.2.1 hp).1⟩, fun h ↦ ⟨h.2.1, h.1⟩⟩
  | 3 => exact sum.trans ⟨fun h ↦ ⟨h.1, h.2, hp.1⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
  | 4 =>
    refine (add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg (p.2 1))).trans ?_
    rw [sum, sq_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h.1.2, h.2, h.1.1⟩, fun h ↦ ⟨⟨h.2.2, h.1⟩, h.2.1⟩⟩

/-! ### The theorem -/

/-- The maps `(controlProj i, controlDist i)` are submersions on the strata that meet the
neighborhood `controlTube i`. -/
private theorem control_isSubmersion (i j : Fin 5) (ne : i ≠ j) (p : ℝ × Coord 3)
    (hp : p ∈ controlTube i ∩ degenerateStratum j) :
    (degenerateTangent j).map ((fderiv ℝ (controlProj i) p).prod (fderiv ℝ (controlDist i) p) :
      ℝ × Coord 3 →ₗ[ℝ] (ℝ × Coord 3) × ℝ) = (degenerateTangent i).prod ⊤ := by
  obtain ⟨hi, hj⟩ := hp
  match i with
  | 0 => exact absurd hj (Set.disjoint_left.mp (degenerateStratum_partition.2.1 ne) hi)
  | 1 =>
    have neg : p.1 < 0 := hi
    match j with
    | 0 =>
      exact control_submersion_one neg.ne
        (((mem_degenerateStratum p).1.mp hj).resolve_right fun h ↦ h.1.not_gt neg)
    | 1 => exact absurd rfl ne
    | 2 => exact absurd hj.2.1 neg.ne
    | 3 => exact absurd hj.2.2 neg.not_gt
    | 4 => exact absurd hj.2.2 neg.ne
  | 2 =>
    have hy := (controlTube_ne_zero.2.1 hi).1
    match j with
    | 0 =>
      refine control_submersion_two hy ?_ fun u _ ↦ trivial
      obtain h | ⟨h, -⟩ := (mem_degenerateStratum p).1.mp hj
      · positivity
      · positivity
    | 1 =>
      have neg : p.1 ≠ 0 := ne_of_lt hj.2
      exact control_submersion_two hy (by positivity) fun u h ↦ h hj.1
    | 2 => exact absurd rfl ne
    | 3 => exact absurd hj.2.1 hy
    | 4 => exact absurd hj.2.1 hy
  | 3 =>
    have pos : 0 < p.1 := hi.1
    match j with
    | 0 =>
      refine control_submersion_three pos.ne' ?_
      obtain h | ⟨-, h⟩ := (mem_degenerateStratum p).1.mp hj
      · positivity
      · positivity
    | 1 => exact absurd hj.2 pos.not_gt
    | 2 => exact absurd hj.2.1 pos.ne'
    | 3 => exact absurd rfl ne
    | 4 => exact absurd hj.2.2 pos.ne'
  | 4 =>
    have pos : 0 < p.1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2 :=
      (control_nonneg 4 p).lt_of_ne fun zero ↦
        Set.disjoint_left.mp (degenerateStratum_partition.2.1 ne)
          ((control_dist_eq_zero_iff 4 p hi).mp zero.symm) hj
    refine control_submersion_four pos ?_ ?_
    · match j with
      | 0 => trivial
      | 1 => exact hj.1
      | 2 => exact ⟨hj.1, hj.2.1⟩
      | 3 => exact ⟨hj.1, hj.2.1⟩
      | 4 => exact absurd rfl ne
    · match j with
      | 0 => trivial
      | 1 => rfl
      | 2 => exact ⟨rfl, rfl⟩
      | 3 => exact ⟨rfl, rfl⟩
      | 4 => exact absurd rfl ne

/-- The relations between two retractions and distances. -/
private theorem control_relations (i j : Fin 5) (ne : i ≠ j) (p : ℝ × Coord 3)
    (hp : p ∈ controlTube i ∩ controlTube j) (h : controlProj j p ∈ controlTube i) :
    controlProj i (controlProj j p) = controlProj i p ∧
      controlDist i (controlProj j p) = controlDist i p := by
  have disjoint₁ : ¬(p ∈ controlTube 1 ∧ p ∈ controlTube 3) := fun h ↦
    (show p.1 < 0 from h.1).not_gt h.2.1
  have disjoint₂ : ¬(p ∈ controlTube 2 ∧ p ∈ controlTube 3) := fun h ↦ by
    have h₂ := (control_mem_tube p).2.2.1.mp h.1
    have h₃ := ((control_mem_tube p).2.2.2.1.mp h.2).2
    nlinarith [sq_nonneg (p.2 0)]
  match i with
  | 0 =>
    exact absurd (control_mapsTo j hp.2)
      (Set.disjoint_left.mp (degenerateStratum_partition.2.1 ne) h)
  | 1 =>
    match j with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact absurd rfl ne
    | 2 => exact absurd h (lt_irrefl (0 : ℝ))
    | 3 => exact absurd hp disjoint₁
    | 4 => exact absurd h (lt_irrefl (0 : ℝ))
  | 2 =>
    match j with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 =>
      have square : signedRoot p.1 (p.2 0 ^ 2) ^ 2 + 0 ^ 2 = p.1 ^ 2 + p.2 0 ^ 2 := by
        rw [signedRoot_sq (controlTube_ne_zero.1 hp.2).1 (controlTube_ne_zero.1 hp.2).2.le]
        ring
      exact ⟨congrArg (fun r ↦ ((0 : ℝ), (![0, signedRoot (p.2 1) r, p.2 2] : Coord 3))) square,
        square⟩
    | 2 => exact absurd rfl ne
    | 3 => exact absurd hp disjoint₂
    | 4 => exact absurd h (by simp [control_mem_tube, controlProj])
  | 3 =>
    match j with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact absurd hp.symm disjoint₁
    | 2 => exact absurd hp.symm disjoint₂
    | 3 => exact absurd rfl ne
    | 4 => exact absurd h.1 (lt_irrefl (0 : ℝ))
  | 4 =>
    match j with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 =>
      refine ⟨rfl, ?_⟩
      change signedRoot p.1 (p.2 0 ^ 2) ^ 2 + 0 ^ 2 + p.2 1 ^ 2 = p.1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2
      rw [signedRoot_sq (controlTube_ne_zero.1 hp.2).1 (controlTube_ne_zero.1 hp.2).2.le]
      ring
    | 2 =>
      refine ⟨rfl, ?_⟩
      change 0 ^ 2 + 0 ^ 2 + signedRoot (p.2 1) (p.1 ^ 2 + p.2 0 ^ 2) ^ 2 =
        p.1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2
      rw [signedRoot_sq (controlTube_ne_zero.2.1 hp.2).1 (controlTube_ne_zero.2.1 hp.2).2.le]
      ring
    | 3 =>
      refine ⟨rfl, ?_⟩
      change signedRoot p.1 (p.2 0 ^ 2 + p.2 1 ^ 2) ^ 2 + 0 ^ 2 + 0 ^ 2 =
        p.1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2
      rw [signedRoot_sq (controlTube_ne_zero.2.2 hp.2).1 (controlTube_ne_zero.2.2 hp.2).2.le]
      ring
    | 4 => exact absurd rfl ne

/-- **Control data for the stratification of Proposition 9.6.** The neighborhoods `controlTube i`,
the retractions `controlProj i` and the squared distances `controlDist i` are control data in the
sense of Thom and Mather for the stratification of `ℝ × ℝ³` by the five sets `degenerateStratum i`:
the complement of the set of zeros `{x = 0, s ≤ 0} ∪ {x = y = 0}` and the four strata of this set.
This is the statement in the text after the proof of Proposition 9.6. -/
theorem degenerateStratum_isControlData :
    IsControlData degenerateStratum (fun i _ ↦ degenerateTangent i) controlTube controlProj
      controlDist where
  isOpen := control_isOpen
  subset := control_subset
  contDiffOn_proj := control_contDiffOn_proj
  mapsTo := control_mapsTo
  proj_eq := control_proj_eq
  contDiffOn_dist i := (control_contDiff_dist i).contDiffOn
  nonneg i p _ := control_nonneg i p
  dist_eq_zero_iff := control_dist_eq_zero_iff
  subset_closure := control_subset_closure
  comparable := control_comparable
  submersion := control_isSubmersion
  proj_proj i j ne p hp h := (control_relations i j ne p hp h).1
  dist_proj i j ne p hp h := (control_relations i j ne p hp h).2

/-! ### The strata are semialgebraic -/

/-- **The strata are semialgebraic.** The five strata, as subsets of `ℝ⁴` with the coordinates
`(s, x, y, z)`, are semialgebraic sets. -/
theorem isSemialgebraic_degenerateStratum (i : Fin 5) :
    IsSemialgebraic
      {w : Fin 4 → ℝ | (w 0, (![w 1, w 2, w 3] : Coord 3)) ∈ degenerateStratum i} := by
  have s := isSemialgebraic_coordinate_eq_zero (0 : Fin 4)
  have pos := isSemialgebraic_coordinate_pos (0 : Fin 4)
  have neg := isSemialgebraic_coordinate_neg (0 : Fin 4)
  have x := isSemialgebraic_coordinate_eq_zero (1 : Fin 4)
  have y := isSemialgebraic_coordinate_eq_zero (2 : Fin 4)
  match i with
  | 0 => exact x.compl.union (pos.inter y.compl)
  | 1 => exact x.inter neg
  | 2 => exact x.inter (s.inter y.compl)
  | 3 => exact x.inter (y.inter pos)
  | 4 => exact x.inter (y.inter s)

/-- **Semialgebraic strata and control data for the set of zeros** (Proposition 9.6 and the text
after its proof). Let the smooth function `a` vanish exactly for `s ≤ 0`, and let `Z` be the set of
the common zeros of the fields `B(ξ, eᵢ) ∂ⱼ - B(ξ, eⱼ) ∂ᵢ` for the forms `B = x² + a(s) y²` on `ℝ³`.

* `Z` is the set `{x = 0, s ≤ 0} ∪ {x = y = 0}`, and it is semialgebraic.
* The four sets `degenerateStratum k.succ` are semialgebraic. They are a Whitney stratification
  of `Z` with strata of the dimensions `3, 2, 2, 1`.
* The neighborhoods, retractions and squared distances `controlTube k.succ`, `controlProj k.succ`
  and `controlDist k.succ` are control data in the sense of Thom and Mather for this
  stratification. The neighborhoods are tubular neighborhoods (`degenerateStratum_isTube`). -/
theorem degenerateForm_semialgebraic_controlData {a : smoothOn (⊤ : Opens ℝ)}
    (ha : ∀ s, a.1 s = 0 ↔ (s : ℝ) ≤ 0) :
    let Z := {p | ∀ i j, quadraticField (degenerateForm a) i j p = 0}
    Z = {p | p.2 0 = 0 ∧ p.1 ≤ 0} ∪ {p | p.2 0 = 0 ∧ p.2 1 = 0} ∧
      IsSemialgebraic {w : Fin 4 → ℝ | (w 0, (![w 1, w 2, w 3] : Coord 3)) ∈ Z} ∧
      (∀ k : Fin 4, IsSemialgebraic
        {w : Fin 4 → ℝ | (w 0, (![w 1, w 2, w 3] : Coord 3)) ∈ degenerateStratum k.succ}) ∧
      IsWhitneyStratification Z (fun k : Fin 4 ↦ degenerateStratum k.succ) ![3, 2, 2, 1]
        (fun k _ ↦ degenerateTangent k.succ) ∧
      IsControlData (fun k : Fin 4 ↦ degenerateStratum k.succ)
        (fun k _ ↦ degenerateTangent k.succ) (fun k ↦ controlTube k.succ)
        (fun k ↦ controlProj k.succ) fun k ↦ controlDist k.succ := by
  obtain ⟨-, eq, strata⟩ := degenerateForm_isWhitneyStratification ha
  refine ⟨Set.ext fun p ↦ (degenerateForm_zeros ha p).trans and_or_left, ?_,
    fun k ↦ isSemialgebraic_degenerateStratum k.succ, strata,
    degenerateStratum_isControlData.comp (Fin.succ_injective 4)⟩
  have zeros := (isSemialgebraic_degenerateStratum 0).compl
  rw [eq] at zeros
  exact (congrArg IsSemialgebraic (Set.ext fun w ↦ not_not)).mp zeros

end Resolution
