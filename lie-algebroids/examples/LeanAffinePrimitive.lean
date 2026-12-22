import GlobalResolutions

/-!
# A nonconstant two-form on the ordered triangle

For coordinates 0 ≤ T ≤ R ≤ 1 and a real coefficient k, the form is
3kR dR ∧ dT. The primitive from (0,0) has zero tangential component on
both incident edges. Its integral on the opposite edge is k.
-/

open Set MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Manifold
open GlobalResolutions.Kernel GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Affine.PrimitiveExamples

private abbrev Triangle := Times 2

private def area : Triangle [⋀^Fin 2]→L[ℝ] ℝ :=
  let dR : Triangle →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let dT : Triangle →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  alternatizeUncurryFin (dR.smulRight (ofSubsingleton ℝ Triangle ℝ (0 : Fin 1) dT))

theorem area_eval (v w : Triangle) : area ![v, w] = v 0 * w 1 - w 0 * v 1 := by
  unfold area
  rw [alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
  exact (sub_eq_add_neg _ _).symm

def triangleForm (k : ℝ) : TwoForm Triangle := fun z => (3 * k * z 0) • area

theorem triangle_closed (k : ℝ) (z : Triangle) :
    extDerivWithin (triangleForm k) (ordered 2) z = 0 := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply (Pi.basisFun ℝ (Fin 2)).ext_alternating
  intro v hv
  have h := Fintype.card_le_of_injective v hv
  simp at h

theorem triangle_primitive (k : ℝ) (z v : Triangle) :
    radialTwo 0 (triangleForm k) z v =
      k * z 0 * (z 0 * v 1 - v 0 * z 1) := by
  have h (t : ℝ) : twoDensity 0 (triangleForm k) z t =
      (3 * t ^ 2 * k * z 0) • twoSlots area z := by
    ext w
    simp [twoDensity, triangleForm, twoSlots_apply]
    ring
  have hc : Continuous (twoDensity 0 (triangleForm k) z) := by
    rw [funext h]
    fun_prop
  have hi : IntervalIntegrable (twoDensity 0 (triangleForm k) z) volume 0 1 :=
    hc.intervalIntegrable _ _
  let c := k * z 0 * (z 0 * v 1 - v 0 * z 1)
  have step (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => s ^ 3 * c) (twoDensity 0 (triangleForm k) z t v) t := by
    convert ((hasDerivAt_id' t).pow 3).mul_const c using 1
    rw [h]
    change (3 * t ^ 2 * k * z 0) * twoSlots area z v = _
    rw [twoSlots_apply, area_eval]
    dsimp [c]
    ring
  rw [radialTwo, ContinuousLinearMap.intervalIntegral_apply hi]
  have he : IntervalIntegrable (fun t => twoDensity 0 (triangleForm k) z t v) volume 0 1 := by
    exact (hc.clm_apply continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt step he]
  simp [c]

theorem opposite_period (k : ℝ) :
    (∫ s in (0 : ℝ)..1, radialTwo 0 (triangleForm k) ![1, s] ![0, 1]) = k := by
  simp [triangle_primitive]

private theorem smooth_input {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × Triangle → F} (h : ContDiff ℝ ∞ f) : SmoothFamily ℝ (ordered 2) f := by
  apply smoothFamily_of_charts
  intro c
  exact ⟨univ, f, isOpen_univ, subset_univ _, h.contDiffOn, fun _ _ => rfl⟩

private theorem atOrigin : (0 : Triangle) ∈ ordered 2 :=
  ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ _ _ => le_rfl⟩

private def B (p : ℝ × Triangle) := triangleForm (1 + p.1 ^ 2) p.2

private theorem smooth_B : SmoothFamily ℝ (ordered 2) B := by
  apply smooth_input
  unfold B triangleForm
  fun_prop

private def X (p : ℝ × Triangle) := p.1

private theorem smooth_X : SmoothFamily ℝ (ordered 2) X :=
  smooth_input contDiff_fst

private def U := relativePrimitive (0 : Triangle) B

private theorem smooth_U : SmoothFamily ℝ (ordered 2) U :=
  relativePrimitive_smooth (convex_ordered 2) atOrigin smooth_B

/-- The base (r,0) crosses the origin. Its two-form is nonzero on
the opposite edge even at r = 0. -/
def crossing : MCSimplex ℝ ℝ 2 where
  x := X
  y := 0
  a := 0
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
    change BaseEquation (ordered 2) (fun _ => r) (fun _ => 0) 0 _
    constructor
    · intro z _
      simpa using hasFDerivWithinAt_const r z (ordered 2) (𝕜 := ℝ)
    · intro z _
      exact hasFDerivWithinAt_const (0 : ℝ) z (ordered 2)
  da := by
    intro r z hz v w
    change curl (ordered 2) 0 z v w = -(0 : ℝ) * _
    simp [curl]
  db := by
    intro r z hz v w
    have hd := (extends_differentiable (smooth_U.slice r)) z hz
    have du := (radialTwo_derivative (β := B.curry r) (convex_ordered 2)
      (uniqueDiffOn_ordered 2) atOrigin (smooth_B.slice r)
      (fun t _ => triangle_closed _ t) hz).2 v w
    change curl (ordered 2) (U.curry r) z v w = B (r, z) ![v, w] at du
    change curl (ordered 2) (fun t => r • (U.curry r) t) z v w =
      wedge 0 _ z v w + r * B (r, z) ![v, w]
    rw [curl_scale (uniqueDiffOn_ordered 2 z hz) (hasFDerivWithinAt_const r z (ordered 2))
      (a := U.curry r) hd, du]
    simp [wedge]
  closed := fun r z _ => triangle_closed (1 + r ^ 2) z

theorem axis_value (r : ℝ) :
    crossing.β (r, ![1, 0]) ![![1, 0], ![0, 1]] = 3 * (1 + r ^ 2) := by
  simp [crossing, B, triangleForm, area_eval]

theorem crossing_solution :
    let g := crossing.solution 0 (fun _ => 1)
    SmoothFamily ℝ (ordered 2) (fun p => (g p).b) ∧
      ∀ p, g p = 1 := by
  obtain ⟨_, _, _, _, _, _, hs, _⟩ := crossing.flat_solution atOrigin (fun _ => 1)
    contMDiff_const contMDiff_const
  refine ⟨hs, fun p => ?_⟩
  have ea : crossing.scaleForm 0 = 0 := by
    change (0 : ℝ × Triangle → Triangle →L[ℝ] ℝ) + (0 : ℝ × Triangle → ℝ) • U = 0
    simp
  have eb : crossing.shiftForm 0 = 0 := by
    change X • U - X • U = 0
    exact sub_self _
  rw [MCSimplex.solution, ea, eb]
  ext <;> simp [familyPotential, potential, radial, weighted, Function.curry]

#print axioms area_eval
#print axioms triangle_closed
#print axioms triangle_primitive
#print axioms opposite_period
#print axioms crossing
#print axioms axis_value
#print axioms crossing_solution

end GlobalResolutions.Affine.PrimitiveExamples