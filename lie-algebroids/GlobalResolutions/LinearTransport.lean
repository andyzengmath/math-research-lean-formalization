module

public import GlobalResolutions.Dyson
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Global linear transport on a compact real interval

The Volterra operator for a continuous linear equation is defined on the
complete space of all continuous paths. Its iterates satisfy a factorial
bound, so some iterate is a contraction on the full time interval.

Applying this to left and right multiplication produces inverse paths in a
real Banach algebra. The result supplies the degree-zero transport used by
the filtered Dyson construction of Section 6.
-/

open Function MeasureTheory Set
open scoped Interval NNReal Topology ContDiff

noncomputable section

namespace GlobalResolutions.Cohesive

variable {a b t : ℝ}

namespace Volterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : ℝ → E →L[ℝ] E} {x y : ℝ → E}

private def extend (h0 : (0 : ℝ) ∈ Icc a b) (u : C(Icc a b, E)) : ℝ → E :=
  IccExtend (h0.1.trans h0.2) u

omit [NormedSpace ℝ E] in
private theorem extend_apply (h0 : (0 : ℝ) ∈ Icc a b) (u : C(Icc a b, E))
    {z : ℝ} (hz : z ∈ Icc a b) : extend h0 u z = u ⟨z, hz⟩ :=
  IccExtend_of_mem _ _ hz

private theorem integrand (h0 : (0 : ℝ) ∈ Icc a b) (hL : ContinuousOn L (Icc a b))
    (u : C(Icc a b, E)) : ContinuousOn (fun z => L z (extend h0 u z)) (Icc a b) :=
  hL.clm_apply (show Continuous (extend h0 u) from continuous_IccExtend_iff.mpr u.continuous).continuousOn

private theorem constant_of_zero_deriv (h0 : (0 : ℝ) ∈ Icc a b)
    (hx : ∀ z ∈ Icc a b, HasDerivWithinAt x 0 (Icc a b) z) (ht : t ∈ Icc a b) :
    x t = x 0 := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : E)) (C := 0) hx (by simp) h0 ht
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

private theorem integrate_bound (M d t : ℝ) (n : ℕ) :
    (∫ z in Ι (0 : ℝ) t, (M ^ (n + 1) * d / n.factorial) * |z - 0| ^ n) =
      (M * |t|) ^ (n + 1) / (n + 1).factorial * d := by
  rw [MeasureTheory.integral_const_mul, integral_pow_abs_sub_uIoc, sub_zero,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

variable [CompleteSpace E]

/-- One integral iteration on paths, starting at `v`. -/
private def step (h0 : (0 : ℝ) ∈ Icc a b) (hL : ContinuousOn L (Icc a b)) (v : E)
    (u : C(Icc a b, E)) : C(Icc a b, E) :=
  let f := fun t => v + primitive 0 (fun z => L z (extend h0 u z)) t
  have hf : ContinuousOn f (Icc a b) := continuousOn_const.add
    (fun _ ht => (primitive_hasDerivWithinAt (integrand h0 hL u) h0 ht).continuousWithinAt)
  ⟨fun t => f t, hf.domRestrict⟩

private theorem iterate_bound (h0 : (0 : ℝ) ∈ Icc a b) (hL : ContinuousOn L (Icc a b))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z ∈ Icc a b, ‖L z‖ ≤ M)
    (v : E) (x y : C(Icc a b, E)) (n : ℕ) (t : Icc a b) :
    dist ((step h0 hL v)^[n] x t) ((step h0 hL v)^[n] y t) ≤
      (M * |t.val|) ^ n / n.factorial * dist x y := by
  induction n generalizing t with
  | zero => simpa using ContinuousMap.dist_apply_le_dist (f := x) (g := y) t
  | succ n ih =>
    let u := (step h0 hL v)^[n] x
    let w := (step h0 hL v)^[n] y
    have hsub := uIcc_subset_Icc h0 t.property
    rw [iterate_succ_apply', iterate_succ_apply']
    change dist (v + primitive 0 (fun z => L z (extend h0 u z)) t)
      (v + primitive 0 (fun z => L z (extend h0 w z)) t) ≤ _
    rw [dist_eq_norm, add_sub_add_left_eq_sub, primitive, primitive,
      ← intervalIntegral.integral_sub ((integrand h0 hL u).mono hsub).intervalIntegrable
        ((integrand h0 hL w).mono hsub).intervalIntegrable]
    rw [← integrate_bound M (dist x y) t n, intervalIntegral.norm_intervalIntegral_eq]
    apply MeasureTheory.norm_integral_le_of_norm_le (Continuous.integrableOn_uIoc (by fun_prop))
    apply (ae_restrict_mem measurableSet_Ioc).mono
    intro z hz
    have hz' := hsub (uIoc_subset_uIcc hz)
    rw [extend_apply h0 u hz', extend_apply h0 w hz', ← map_sub]
    calc
      _ ≤ ‖L z‖ * ‖u ⟨z, hz'⟩ - w ⟨z, hz'⟩‖ := (L z).le_opNorm _
      _ ≤ M * ((M * |z|) ^ n / n.factorial * dist x y) := by
        apply mul_le_mul (hbound z hz') _ (norm_nonneg _) hM
        rw [← dist_eq_norm]
        exact ih ⟨z, hz'⟩
      _ = _ := by
        rw [sub_zero, mul_pow, pow_succ']
        ring

/-- The factorial dominates the power of the norm bound times the interval radius. -/
private theorem contracting_iterate (h0 : (0 : ℝ) ∈ Icc a b) (hL : ContinuousOn L (Icc a b))
    (v : E) : ∃ (n : ℕ) (c : ℝ≥0), ContractingWith c (step h0 hL v)^[n] := by
  obtain ⟨M, hbound⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  have hM := (norm_nonneg _).trans (hbound 0 h0)
  let R := max (-a) b
  have hR : 0 ≤ R := h0.2.trans (le_max_right _ _)
  obtain ⟨n, hn⟩ := ((Real.summable_pow_div_factorial (M * R)).tendsto_atTop_zero.eventually
    (gt_mem_nhds zero_lt_one)).exists
  let c : ℝ≥0 := ⟨(M * R) ^ n / n.factorial, by positivity⟩
  refine ⟨n, c, NNReal.coe_lt_one.mp hn, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  have ht : |t.val| ≤ R := by
    have hl : -R ≤ a := by simpa using neg_le_neg (le_max_left (-a) b)
    exact abs_le.mpr ⟨hl.trans t.property.1, t.property.2.trans (le_max_right _ _)⟩
  refine (iterate_bound h0 hL hM hbound v x y n t).trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg hM (abs_nonneg _)) (mul_le_mul_of_nonneg_left ht hM) _)
      (Nat.cast_nonneg _)) dist_nonneg

/-- Existence for a continuous family of bounded linear maps on the entire interval. -/
theorem exists_solution (h0 : (0 : ℝ) ∈ Icc a b) (hL : ContinuousOn L (Icc a b)) (v : E) :
    ∃ x : ℝ → E, x 0 = v ∧ ∀ z ∈ Icc a b, HasDerivWithinAt x (L z (x z)) (Icc a b) z := by
  obtain ⟨n, c, hc⟩ := contracting_iterate h0 hL v
  let u := hc.fixedPoint (step h0 hL v)^[n]
  have hu : step h0 hL v u = u := hc.isFixedPt_fixedPoint_iterate
  have he : ∀ z ∈ Icc a b, extend h0 u z = v + primitive 0 (fun s => L s (extend h0 u s)) z := by
    intro z hz
    rw [extend_apply h0 u hz]
    exact (congrArg (fun p : C(Icc a b, E) => p ⟨z, hz⟩) hu).symm
  refine ⟨extend h0 u, by rw [he 0 h0, primitive_base, add_zero], ?_⟩
  intro z hz
  exact ((primitive_hasDerivWithinAt (integrand h0 hL u) h0 hz).const_add v).congr he (he z hz)

private def restrict (x : ℝ → E) (hx : ContinuousOn x (Icc a b)) : C(Icc a b, E) :=
  ⟨fun z => x z, hx.domRestrict⟩

private theorem fixed_of_solution (h0 : (0 : ℝ) ∈ Icc a b) (hL : ContinuousOn L (Icc a b))
    {v : E} (hx0 : x 0 = v) (hx : ∀ z ∈ Icc a b, HasDerivWithinAt x (L z (x z)) (Icc a b) z) :
    IsFixedPt (step h0 hL v) (restrict x (HasDerivWithinAt.continuousOn hx)) := by
  let u := restrict x (HasDerivWithinAt.continuousOn hx)
  let f := fun z => L z (extend h0 u z)
  have hd : ∀ z ∈ Icc a b, HasDerivWithinAt (fun s => x s - primitive 0 f s) 0 (Icc a b) z := by
    intro z hz
    have hp := primitive_hasDerivWithinAt (integrand h0 hL u) h0 hz
    have he : extend h0 u z = x z := extend_apply h0 u hz
    rw [he] at hp
    simpa only [sub_self] using (hx z hz).fun_sub hp
  change step h0 hL v u = u
  ext t
  have he := constant_of_zero_deriv h0 hd t.property
  rw [primitive_base, sub_zero, hx0] at he
  exact (sub_eq_iff_eq_add.mp he).symm

/-- The same contraction proves uniqueness in both time directions. -/
theorem solution_unique (h0 : (0 : ℝ) ∈ Icc a b) (hL : ContinuousOn L (Icc a b))
    (he : x 0 = y 0) (hx : ∀ z ∈ Icc a b, HasDerivWithinAt x (L z (x z)) (Icc a b) z)
    (hy : ∀ z ∈ Icc a b, HasDerivWithinAt y (L z (y z)) (Icc a b) z) :
    EqOn x y (Icc a b) := by
  obtain ⟨n, c, hc⟩ := contracting_iterate h0 hL (y 0)
  have h := hc.fixedPoint_unique' ((fixed_of_solution h0 hL he hx).iterate n)
    ((fixed_of_solution h0 hL rfl hy).iterate n)
  intro z hz
  exact congrArg (fun p : C(Icc a b, E) => p ⟨z, hz⟩) h

end Volterra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {K K₀ D : ℝ → A}

/-- Solve `U' = -K U` and `W' = W K` in a real Banach algebra. The product `W U`
has zero derivative. The product `U W` solves the commutator equation with
initial value one, hence it too is the identity. -/
theorem exists_transport (h0 : (0 : ℝ) ∈ Icc a b) (hK : ContinuousOn K (Icc a b)) :
    ∃ U, TransportOn (Icc a b) K U := by
  let L := fun t => -(ContinuousLinearMap.mul ℝ A (K t))
  let R := fun t => (ContinuousLinearMap.mul ℝ A).flip (K t)
  have hL : ContinuousOn L (Icc a b) :=
    ((ContinuousLinearMap.mul ℝ A).continuous.comp_continuousOn hK).neg
  have hR : ContinuousOn R (Icc a b) :=
    (ContinuousLinearMap.mul ℝ A).flip.continuous.comp_continuousOn hK
  obtain ⟨U, hu0, hu⟩ := Volterra.exists_solution h0 hL 1
  obtain ⟨W, hw0, hw⟩ := Volterra.exists_solution h0 hR 1
  change ∀ t ∈ Icc a b, HasDerivWithinAt U (-(K t * U t)) (Icc a b) t at hu
  change ∀ t ∈ Icc a b, HasDerivWithinAt W (W t * K t) (Icc a b) t at hw
  have left : ∀ t ∈ Icc a b, W t * U t = 1 := by
    have hz : ∀ t ∈ Icc a b, HasDerivWithinAt (fun z => W z * U z) 0 (Icc a b) t := by
      intro t ht
      have h := (hw t ht).fun_mul (hu t ht)
      rw [mul_assoc, mul_neg, add_neg_cancel] at h
      exact h
    intro t ht
    simpa only [hw0, hu0, one_mul] using Volterra.constant_of_zero_deriv h0 hz ht
  have right : EqOn (fun t => U t * W t) (fun _ => (1 : A)) (Icc a b) := by
    apply Volterra.solution_unique h0 (hR.add hL) (by rw [hu0, hw0, one_mul])
    · intro t ht
      change HasDerivWithinAt _ (U t * W t * K t + -(K t * (U t * W t))) _ _
      convert (hu t ht).fun_mul (hw t ht) using 1
      noncomm_ring
    · intro t ht
      change HasDerivWithinAt _ (1 * K t + -(K t * 1)) _ _
      rw [one_mul, mul_one, add_neg_cancel]
      exact hasDerivWithinAt_const _ _ _
  exact ⟨U, hu0, fun t ht => ⟨⟨U t, W t, right ht, left t ht⟩, rfl⟩, hu⟩

/-- The filtered construction with the degree-zero transport obtained from its
coefficient. Smoothness in time follows directly from the transport equation. -/
theorem ClosedFiltration.exists_smooth_transport (F : ClosedFiltration A)
    (hab : a < b) (h0 : (0 : ℝ) ∈ Icc a b) (hK : ContDiffOn ℝ ∞ K (Icc a b))
    (hK₀ : ContinuousOn K₀ (Icc a b)) (hpos : ∀ z ∈ Icc a b, K z - K₀ z ∈ F.level 1)
    (hD : ∀ z ∈ Icc a b, HasDerivWithinAt D (D z * K z - K z * D z) (Icc a b) z) :
    ∃ U₀, TransportOn (Icc a b) K₀ U₀ ∧
      TransportOn (Icc a b) K (F.transport K K₀ U₀) ∧
      ContDiffOn ℝ ∞ (F.transport K K₀ U₀) (Icc a b) ∧
      ∀ z ∈ Icc a b, D z * F.transport K K₀ U₀ z = F.transport K K₀ U₀ z * D 0 := by
  obtain ⟨U₀, hu⟩ := exists_transport h0 hK₀
  have ht := F.transportOn h0 hu hK.continuousOn hK₀ hpos
  exact ⟨U₀, hu, ht, ht.smooth hab hK, ht.intertwine (convex_Icc _ _) h0 hD⟩

end GlobalResolutions.Cohesive
