import GlobalResolutions

/-!
# Transport with noncommuting factors across the singular point

Take L = R + T on 0 ≤ T ≤ R ≤ 1. The base is (r exp L, 0), the
two-form is 2 dR ∧ dT and the one-forms are dL and x u. At r = 0
the whole base lies at the origin. Along (1,0) to (1,1), the corrected
potential has scales exp 1 and exp 2 at the endpoints. The intervening
translation by r must be multiplied in the correct order.
-/

open Set MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Manifold
open GlobalResolutions.Kernel GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Affine.HolonomyExamples

private abbrev Triangle := Times 2

private def L : Triangle →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0 : Triangle →L[ℝ] ℝ) + (ContinuousLinearMap.proj 1 : Triangle →L[ℝ] ℝ)

private def Ω : Triangle [⋀^Fin 2]→L[ℝ] ℝ :=
  let dR : Triangle →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let dT : Triangle →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  (2 : ℝ) • alternatizeUncurryFin
    (dR.smulRight (ofSubsingleton ℝ Triangle ℝ (0 : Fin 1) dT))

theorem area_value (v w : Triangle) : Ω ![v, w] = 2 * (v 0 * w 1 - w 0 * v 1) := by
  unfold Ω
  rw [_root_.smul_apply, alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
  exact congrArg ((2 : ℝ) * ·) (sub_eq_add_neg _ _).symm

private def B : ℝ × Triangle → Triangle [⋀^Fin 2]→L[ℝ] ℝ := fun _ => Ω

private theorem closed (r : ℝ) (z : Triangle) :
    extDerivWithin (B.curry r) (ordered 2) z = 0 := by
  change extDerivWithin (Function.const Triangle Ω) _ z = 0
  apply ContinuousAlternatingMap.ext
  intro v
  simp [extDerivWithin, alternatizeUncurryFin_apply]

private def X (p : ℝ × Triangle) := p.1 * Real.exp (L p.2)
private def U := relativePrimitive (0 : Triangle) B

private theorem smooth_input {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × Triangle → F} (h : ContDiff ℝ ∞ f) : SmoothFamily ℝ (ordered 2) f := by
  apply smoothFamily_of_charts
  intro c
  exact ⟨univ, f, isOpen_univ, subset_univ _, h.contDiffOn, fun _ _ => rfl⟩

private theorem atOrigin : (0 : Triangle) ∈ ordered 2 :=
  ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ _ _ => le_rfl⟩

private theorem smooth_B : SmoothFamily ℝ (ordered 2) B := smooth_input contDiff_const

private theorem smooth_X : SmoothFamily ℝ (ordered 2) X :=
  smooth_input (contDiff_fst.mul (L.contDiff.comp contDiff_snd).exp)

private theorem smooth_U : SmoothFamily ℝ (ordered 2) U :=
  relativePrimitive_smooth (convex_ordered 2) atOrigin smooth_B

private theorem dx (r : ℝ) (z : Triangle) :
    HasFDerivWithinAt (X.curry r) (X (r, z) • L) (ordered 2) z := by
  have h := (L.hasFDerivAt (x := z)).exp.const_mul r
  rw [smul_smul] at h
  exact h.hasFDerivWithinAt

def moving : MCSimplex ℝ ℝ 2 where
  x := X
  y := 0
  a := fun _ => L
  b := X • U
  β := B
  smooth_x := smooth_X
  smooth_y := smooth_input contDiff_const
  smooth_a := smooth_input contDiff_const
  smooth_b := by
    apply smoothFamily_of_charts
    intro c
    exact extends_scale (smoothFamily_iff_charts.mp smooth_X c)
      (smoothFamily_iff_charts.mp smooth_U c)
  smooth_β := smooth_B
  base := by
    intro r
    constructor
    · intro z _
      change HasFDerivWithinAt (X.curry r) (X (r, z) • L + (0 : ℝ) • _) _ _
      rw [zero_smul, add_zero]
      exact dx r z
    · intro z _
      exact hasFDerivWithinAt_const (0 : ℝ) z (ordered 2)
  da := by
    intro r z hz v w
    change curl (ordered 2) (Function.const Triangle L) z v w = -(0 : ℝ) * _
    simp [curl]
  db := by
    intro r z hz v w
    have hu := extends_differentiable (smooth_U.slice r) z hz
    have du := (radialTwo_derivative (β := B.curry r) (convex_ordered 2)
      (uniqueDiffOn_ordered 2) atOrigin (smooth_B.slice r) (fun t _ => closed r t) hz).2 v w
    change curl (ordered 2) (U.curry r) z v w = B (r, z) ![v, w] at du
    change curl (ordered 2) (fun t => X.curry r t • U.curry r t) z v w =
      L v * (X (r, z) * U (r, z) w) - L w * (X (r, z) * U (r, z) v) +
        X (r, z) * B (r, z) ![v, w]
    rw [curl_scale (uniqueDiffOn_ordered 2 z hz) (dx r z) (a := U.curry r) hu, du]
    simp [Function.curry]
    ring
  closed := fun r z _ => closed r z

theorem moving_potential (r : ℝ) (z : Triangle) :
    moving.normalized 0 r z = ⟨Real.exp (L z), 0, Real.exp_pos _⟩ := by
  have ea : moving.scaleForm 0 = fun _ => L := by
    change (fun _ : ℝ × Triangle => L) + (0 : ℝ × Triangle → ℝ) • U = _
    simp
  have eb : moving.shiftForm 0 = 0 := sub_self (X • U)
  rw [MCSimplex.normalized, MCSimplex.solution, ea, eb]
  ext <;> simp [familyPotential, potential, radial, weighted, Function.curry]

private def p : Triangle := vertex 1
private def q : Triangle := vertex 2

theorem period (r : ℝ) : edgeIntegral p q ((moving.primitive 0).curry r) 1 = 1 := by
  have h (s : ℝ) : U (r, edgePoint p q s) (q - p) = 1 := by
    let z := edgePoint p q s
    have hc : Continuous (twoDensity 0 (B.curry r) z) := by
      change Continuous (fun s : ℝ => s • twoSlots Ω (z - 0))
      exact continuous_id.smul continuous_const
    have step (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun x : ℝ => x ^ 2) (twoDensity 0 (B.curry r) z t (q - p)) t := by
      convert (hasDerivAt_id' t).pow 2 using 1
      change t * twoSlots Ω (z - 0) (q - p) = _
      rw [twoSlots_apply, area_value]
      norm_num [z, edgePoint, q, p, vertex]
      ring
    change radialTwo 0 (B.curry r) z (q - p) = _
    rw [radialTwo, ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]
    have hi : IntervalIntegrable (fun t => twoDensity 0 (B.curry r) z t (q - p)) volume 0 1 :=
      (hc.clm_apply continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt step hi]
    simp
  change (∫ s in (0 : ℝ)..1, U (r, edgePoint p q s) (q - p)) = _
  simp [h]

theorem moving_holonomy (r : ℝ) :
    moving.holonomy r p q = ⟨Real.exp 1, Real.exp 2 * r, Real.exp_pos _⟩ := by
  have h₁ : L p = 1 := by norm_num [L, p, vertex]
  have h₂ : L q = 2 := by norm_num [L, q, vertex]
  have hm : moving.point r 0 = (r, 0) := by
    change (r * Real.exp (L 0), (0 : ℝ)) = _
    simp
  rw [moving.gauged_holonomy atOrigin (show p ∈ ordered 2 from vertex_mem_ordered _)
    (show q ∈ ordered 2 from vertex_mem_ordered _), period, hm, moving_potential, moving_potential,
    h₁, h₂]
  ext
  · simp [boundary]
    rw [← div_eq_mul_inv, ← Real.exp_sub]
    norm_num
  · simp [boundary]

theorem singular_transport :
    moving.point 0 p = 0 ∧ moving.holonomy 0 p q ≠ 1 ∧
      moving.β (0, p) ![p, q - p] = 2 := by
  rw [moving_holonomy]
  refine ⟨?_, ?_, ?_⟩
  · change ((0 : ℝ) * Real.exp (L p), (0 : ℝ)) = _
    simp
  · intro he
    have h : Real.exp 1 = 1 := congrArg PosAff.a he
    rw [Real.exp_eq_one_iff] at h
    exact one_ne_zero h
  · change Ω ![p, q - p] = _
    rw [area_value]
    norm_num [p, q, vertex]

#print axioms area_value
#print axioms moving
#print axioms moving_potential
#print axioms period
#print axioms moving_holonomy
#print axioms singular_transport

end GlobalResolutions.Affine.HolonomyExamples
