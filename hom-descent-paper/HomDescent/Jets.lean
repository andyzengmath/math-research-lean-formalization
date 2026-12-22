module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The finite-jet obstruction to smoothing

The coefficient vector at level `r` includes the constant coefficient and the term of degree `r`.
All gain-one maps in a family start at the same level `b`.
-/

@[expose] public section

noncomputable section

open Filter Finset Topology

namespace HomDescent.Jets

/-- Formal series, represented by their coefficients. -/
abbrev Series := ℕ → ℂ

/-- The coefficient seminorm through degree `r`. -/
def seminorm (r : ℕ) (f : Series) : ℝ := ∑ k ∈ range (r + 1), ‖f k‖

/-- Polynomials of degree at most `r` with the coefficient ℓ¹ norm. -/
abbrev Jet (r : ℕ) := PiLp 1 (fun _ : Fin (r + 1) ↦ ℂ)

/-- Retain the first `r + 1` coefficients of a series. -/
def jet (r : ℕ) : Series →ₗ[ℂ] Jet r where
  toFun f := WithLp.toLp 1 fun i ↦ f i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {b r s u : ℕ}

theorem norm_jet (r : ℕ) (f : Series) : ‖jet r f‖ = seminorm r f := by
  rw [PiLp.norm_eq_of_L1]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ ‖f k‖) (r + 1)

/-- Extend a jet by zero in higher degrees. -/
def extend (r : ℕ) : Jet r →ₗ[ℂ] Series where
  toFun x k := if h : k ≤ r then x ⟨k, Nat.lt_succ_of_le h⟩ else 0
  map_add' x y := by
    funext k
    by_cases h : k ≤ r <;> simp [h]
  map_smul' c x := by
    funext k
    by_cases h : k ≤ r <;> simp [h]

@[simp] theorem jet_extend (r : ℕ) (x : Jet r) : jet r (extend r x) = x :=
  PiLp.ext fun i ↦ dite_eq_left (Nat.le_of_lt_succ i.isLt)

theorem jet_surjective (r : ℕ) : Function.Surjective (jet r) :=
  fun x ↦ ⟨extend r x, jet_extend r x⟩

theorem seminorm_mono (h : r ≤ s) (f : Series) : seminorm r f ≤ seminorm s f :=
  sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
    fun _ _ _ ↦ norm_nonneg _

/-- The transition from level `s` to level `r` truncates coefficients. -/
def truncate (h : r ≤ s) : Jet s →L[ℂ] Jet r :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x ↦ WithLp.toLp 1 fun i : Fin (r + 1) ↦ x (i.castLE (Nat.succ_le_succ h))
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
  }

@[simp] theorem truncate_jet (h : r ≤ s) (f : Series) : truncate h (jet s f) = jet r f := rfl

@[simp] theorem truncate_self (x : Jet r) : truncate (le_refl r) x = x := rfl

@[simp] theorem truncate_truncate (h : r ≤ s) (k : s ≤ u) (x : Jet u) :
    truncate h (truncate k x) = truncate (h.trans k) x := rfl

theorem norm_truncate_le (h : r ≤ s) (x : Jet s) : ‖truncate h x‖ ≤ ‖x‖ := by
  obtain ⟨f, rfl⟩ := jet_surjective s x
  rw [truncate_jet, norm_jet, norm_jet]
  exact seminorm_mono h f

/-- Each transition has finite-dimensional range, including the transition to level zero. -/
theorem truncate_finiteRank (h : r ≤ s) : FiniteDimensional ℂ (truncate h).range :=
  inferInstance

/-- Approximability in the operator norm. -/
theorem truncate_approximable (h : r ≤ s) :
    truncate h ∈ closure {T : Jet s →L[ℂ] Jet r | FiniteDimensional ℂ T.range} :=
  subset_closure (truncate_finiteRank h)

/-- Bounded maps gaining one level, defined only from the common base onward. -/
abbrev GainOne (b : ℕ) := (r : ℕ) → b ≤ r → Jet r →L[ℂ] Jet (r + 1)

/-- Compatibility with every transition above the base. -/
def Compatible (t : GainOne b) : Prop :=
  ∀ ⦃r s : ℕ⦄ (hr : b ≤ r) (h : r ≤ s) (x : Jet s),
    truncate (Nat.succ_le_succ h) (t s (hr.trans h) x) = t r hr (truncate h x)

/-- It suffices to impose the adjacent commutative squares. -/
theorem compatible_iff_adjacent (t : GainOne b) :
    Compatible t ↔ ∀ (r : ℕ) (hr : b ≤ r) (x : Jet (r + 1)),
      truncate (Nat.le_succ (r + 1)) (t (r + 1) (Nat.le.step hr) x) =
        t r hr (truncate (Nat.le_succ r) x) := by
  constructor
  · exact fun ht r hr ↦ ht hr (Nat.le_succ r)
  · intro ht r s hr h
    induction h with
    | refl => intro x; rfl
    | @step s h ih =>
      intro x
      rw [← truncate_truncate (Nat.succ_le_succ h) (Nat.le_succ (s + 1)),
        ht s (hr.trans h), ih, truncate_truncate]

/-- The smoothing error at level `r + 1`, measured at level `r`. -/
def error (t : GainOne b) (hr : b ≤ r) : Jet (r + 1) →L[ℂ] Jet r :=
  (truncate (Nat.le_add_right r 2)).comp (t (r + 1) (Nat.le.step hr)) -
    truncate (Nat.le_succ r)

/-- Proposition 9.1. Test the operator on the unit monomial of degree `b + 1`. -/
theorem error_norm_ge_one {t : GainOne b} (ht : Compatible t) :
    1 ≤ ‖error t (Nat.le_succ b)‖ := by
  let v : Jet (b + 2) := PiLp.single 1 (Fin.last (b + 1)).castSucc 1
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  have lower : truncate (Nat.le_add_right b 2) v = 0 := by
    apply PiLp.ext
    intro i
    have hi : i.castSucc.castSucc ≠ (Fin.last (b + 1)).castSucc :=
      fun h ↦ Fin.castSucc_ne_last i (Fin.castSucc_injective _ h)
    exact PiLp.single_eq_of_ne 1 hi 1
  have upper : truncate (Nat.le_succ (b + 1)) v = PiLp.single 1 (Fin.last (b + 1)) 1 := by
    apply PiLp.ext
    intro i
    change v i.castSucc = _
    simp [v, PiLp.single_apply]
  have he : ‖error t (Nat.le_succ b) v‖ = 1 := by
    change ‖truncate (Nat.le_add_right (b + 1) 2) (t (b + 2) (Nat.le_add_right b 2) v) -
      truncate (Nat.le_succ (b + 1)) v‖ = 1
    rw [ht le_rfl (Nat.le_add_right b 2), lower, map_zero, zero_sub, norm_neg, upper]
    simp [PiLp.norm_single]
  simpa only [he, hv, mul_one] using (error t (Nat.le_succ b)).le_opNorm v

/-- Convergence as ε tends to zero through positive values fails already at level `b + 2`. -/
theorem no_smoothing (t : ℝ → GainOne b) (ht : ∀ ε > 0, Compatible (t ε)) :
    ¬ Tendsto (fun ε ↦ ‖error (t ε) (Nat.le_succ b)‖) (𝓝[>] 0) (𝓝 0) := by
  intro hlim
  have bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 ≤ ‖error (t ε) (Nat.le_succ b)‖ :=
    Eventually.mono self_mem_nhdsWithin fun ε hε ↦ error_norm_ge_one (ht ε hε)
  exact (not_le_of_gt zero_lt_one) (ge_of_tendsto hlim bound)

/-! ## Inducing operators on jets from coefficient bounds -/

variable {T : Series →ₗ[ℂ] Series} {C : ℝ}

/-- The coefficient bound forces vanishing on the kernel of the input jet. -/
theorem jet_eq_zero_of_bound (h : ∀ f, seminorm s (T f) ≤ C * seminorm r f)
    {f : Series} (hf : jet r f = 0) : jet s (T f) = 0 := by
  apply norm_le_zero_iff.mp
  rw [norm_jet]
  apply (h f).trans
  rw [← norm_jet, hf, norm_zero, mul_zero]

/-- Apply a coefficient operator to the polynomial representative of the input jet. -/
def onJets (T : Series →ₗ[ℂ] Series) (r s : ℕ) : Jet r →L[ℂ] Jet s :=
  LinearMap.toContinuousLinearMap ((jet s).comp (T.comp (extend r)))

/-- The result is independent of all coefficients beyond the input level. -/
theorem onJets_jet (h : ∀ f, seminorm s (T f) ≤ C * seminorm r f) (f : Series) :
    onJets T r s (jet r f) = jet s (T f) := by
  change jet s (T (extend r (jet r f))) = _
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  apply jet_eq_zero_of_bound h
  rw [map_sub, jet_extend, sub_self]

theorem onJets_norm_le (hC : 0 ≤ C) (h : ∀ f, seminorm s (T f) ≤ C * seminorm r f) :
    ‖onJets T r s‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  obtain ⟨f, rfl⟩ := jet_surjective r x
  rw [onJets_jet h, norm_jet, norm_jet]
  exact h f

/-- Bounds at both pairs of levels imply compatibility of the induced maps. -/
theorem truncate_onJets {v : ℕ} {D : ℝ} (hru : r ≤ u) (hsv : s ≤ v)
    (h : ∀ f, seminorm s (T f) ≤ C * seminorm r f)
    (k : ∀ f, seminorm v (T f) ≤ D * seminorm u f) (x : Jet u) :
    truncate hsv (onJets T u v x) = onJets T r s (truncate hru x) := by
  obtain ⟨f, rfl⟩ := jet_surjective u x
  rw [onJets_jet k, truncate_jet, truncate_jet, onJets_jet h]

/-- A single operator may have a different bound at each level. -/
theorem compatible_onJets (h : ∀ r ≥ b, ∃ C : ℝ, ∀ f, seminorm (r + 1) (T f) ≤ C * seminorm r f) :
    Compatible (b := b) (fun r _ ↦ onJets T r (r + 1)) := by
  intro r s hr hrs x
  obtain ⟨_, h₁⟩ := h r hr
  obtain ⟨_, h₂⟩ := h s (hr.trans hrs)
  exact truncate_onJets hrs (Nat.succ_le_succ hrs) h₁ h₂ x

/-! ## Coefficient identities and bounds for the formal de Rham algebra -/

/-- Formal differentiation in degree zero. -/
def derivative : Series →ₗ[ℂ] Series where
  toFun f k := ((k + 1 : ℕ) : ℂ) * f (k + 1)
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_left_comm _ _ _

/-- The primitive of a one-form with constant term chosen to be zero. -/
def primitive : Series →ₗ[ℂ] Series where
  toFun f := fun
    | 0 => 0
    | k + 1 => f k / ((k + 1 : ℕ) : ℂ)
  map_add' f g := by
    funext k
    cases k with
    | zero => exact (zero_add _).symm
    | succ k => exact add_div _ _ _
  map_smul' c f := by
    funext k
    cases k with
    | zero => exact (mul_zero c).symm
    | succ k => exact mul_div_assoc _ _ _

/-- Projection of a function to its constant term. -/
def constantPart : Series →ₗ[ℂ] Series where
  toFun f := fun
    | 0 => f 0
    | _ + 1 => 0
  map_add' f g := by
    funext k
    cases k with
    | zero => rfl
    | succ k => exact (zero_add _).symm
  map_smul' c f := by
    funext k
    cases k with
    | zero => rfl
    | succ k => exact (mul_zero c).symm

/-- The parametrix identity on one-forms. -/
theorem derivative_primitive (f : Series) : derivative (primitive f) = f := by
  funext k
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))

/-- The parametrix identity on functions. -/
theorem primitive_derivative (f : Series) : primitive (derivative f) = f - constantPart f := by
  funext k
  cases k with
  | zero => exact (sub_self _).symm
  | succ k =>
    change ((k + 1 : ℕ) : ℂ) * f (k + 1) / ((k + 1 : ℕ) : ℂ) = f (k + 1) - 0
    rw [sub_zero, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]

private theorem seminorm_succ (r : ℕ) (f : Series) :
    seminorm (r + 1) f = (∑ k ∈ range (r + 1), ‖f (k + 1)‖) + ‖f 0‖ :=
  sum_range_succ' (fun k ↦ ‖f k‖) (r + 1)

/-- Differentiation loses one level. -/
theorem seminorm_derivative_le (r : ℕ) (f : Series) :
    seminorm r (derivative f) ≤ ((r + 1 : ℕ) : ℝ) * seminorm (r + 1) f := by
  calc
    _ ≤ ∑ k ∈ range (r + 1), ((r + 1 : ℕ) : ℝ) * ‖f (k + 1)‖ := by
      refine sum_le_sum fun k hk ↦ ?_
      change ‖((k + 1 : ℕ) : ℂ) * f (k + 1)‖ ≤ _
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hk)) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum, seminorm_succ]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
        (Nat.cast_nonneg _)

/-- Integration gains one level with norm at most one. -/
theorem seminorm_primitive_le (r : ℕ) (f : Series) :
    seminorm (r + 1) (primitive f) ≤ seminorm r f := by
  rw [seminorm_succ]
  change (∑ k ∈ range (r + 1), ‖f k / ((k + 1 : ℕ) : ℂ)‖) + ‖(0 : ℂ)‖ ≤ _
  rw [norm_zero, add_zero]
  refine sum_le_sum fun k _ ↦ ?_
  rw [norm_div, Complex.norm_natCast]
  exact div_le_self (norm_nonneg _) (Nat.one_le_cast.mpr (Nat.succ_pos k))

/-- The constant projection gains one level with norm at most one. -/
theorem seminorm_constantPart_le (r : ℕ) (f : Series) :
    seminorm (r + 1) (constantPart f) ≤ seminorm r f := by
  rw [seminorm_succ]
  change (∑ _k ∈ range (r + 1), ‖(0 : ℂ)‖) + ‖f 0‖ ≤ _
  simp only [norm_zero, sum_const_zero, zero_add]
  exact single_le_sum (f := fun k ↦ ‖f k‖) (fun _ _ ↦ norm_nonneg _)
    (mem_range.mpr (Nat.succ_pos r))

theorem derivative_compatible (h : r ≤ s) (x : Jet (s + 1)) :
    truncate h (onJets derivative (s + 1) s x) =
      onJets derivative (r + 1) r (truncate (Nat.succ_le_succ h) x) :=
  truncate_onJets (Nat.succ_le_succ h) h (seminorm_derivative_le r) (seminorm_derivative_le s) x

theorem primitive_compatible (b : ℕ) :
    Compatible (b := b) (fun r _ ↦ onJets primitive r (r + 1)) := by
  apply compatible_onJets
  exact fun r _ ↦ ⟨1, fun f ↦ by simpa only [one_mul] using seminorm_primitive_le r f⟩

theorem constantPart_compatible (b : ℕ) :
    Compatible (b := b) (fun r _ ↦ onJets constantPart r (r + 1)) := by
  apply compatible_onJets
  exact fun r _ ↦ ⟨1, fun f ↦ by simpa only [one_mul] using seminorm_constantPart_le r f⟩

/-- Coefficients of the product of two functions or of a function and a one-form. -/
def convolution (f g : Series) : Series :=
  fun k ↦ ∑ i ∈ range (k + 1), f i * g (k - i)

theorem seminorm_convolution_le (r : ℕ) (f g : Series) :
    seminorm r (convolution f g) ≤ seminorm r f * seminorm r g := by
  calc
    _ ≤ ∑ k ∈ range (r + 1), ∑ i ∈ range (k + 1), ‖f i‖ * ‖g (k - i)‖ := by
      refine sum_le_sum fun k _ ↦ ?_
      calc
        _ ≤ ∑ i ∈ range (k + 1), ‖f i * g (k - i)‖ := norm_sum_le _ _
        _ = _ := by simp only [norm_mul]
    _ = ∑ i ∈ range (r + 1), ∑ j ∈ range (r + 1 - i), ‖f i‖ * ‖g j‖ :=
      sum_range_diag_flip (r + 1) (fun i j ↦ ‖f i‖ * ‖g j‖)
    _ ≤ _ := by
      unfold seminorm
      rw [sum_mul]
      refine sum_le_sum fun i _ ↦ ?_
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
        fun _ _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)

end HomDescent.Jets
