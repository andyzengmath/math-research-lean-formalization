module

public import GlobalResolutions.StokesTime

@[expose] public section

/-!
# Stokes on the ordered time simplex times a cube

Integrate the omitted-axis coefficients, using each collision tangent once.
The same formula applies to the relative exterior derivative at corners.
-/

open Set MeasureTheory

noncomputable section

namespace GlobalResolutions.Kernel.Stokes

variable {N n m : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The omitted-axis formula for the exterior derivative on the time-first basis. -/
def coordinateDerivative
    (W : Times N × Times (m + 1) → (Fin (N + m) → Times N × Times (m + 1)) → A)
    (x : Times N × Times (m + 1)) : A :=
  ∑ i : Fin (N + m + 1), (-1 : ℝ) ^ i.val •
    fderivWithin ℝ (fun y => W y (i.removeNth (axes N (m + 1))))
      (cube N ×ˢ cube (m + 1)) x (axes N (m + 1) i)

variable {W : Times N × Times (m + 1) →
    (Fin (N + m) → Times N × Times (m + 1)) → A}
    (hW : ∀ v, ContDiffOn ℝ 1 (fun x => W x v) (cube N ×ˢ cube (m + 1)))

include hW

private theorem integrable_term (i : Fin (N + m + 1)) :
    Integrable (fun x => (-1 : ℝ) ^ i.val •
      fderivWithin ℝ (fun y => W y (i.removeNth (axes N (m + 1))))
        (cube N ×ˢ cube (m + 1)) x (axes N (m + 1) i)) (measure N (m + 1)) := by
  apply ContinuousOn.integrableOn_compact (isCompact_domain _ _)
  exact ((continuousOn_partial (hW _) _).const_smul _).mono fun _ h => ⟨h.1.1, h.2⟩

theorem integrable_coordinateDerivative :
    Integrable (coordinateDerivative W) (measure N (m + 1)) :=
  integrable_finsetSum _ (fun i _ => integrable_term hW i)

omit hW

variable [CompleteSpace A]

/-- Stokes on the ordered time simplex times the cube. Only additivity in
each argument and relative C¹ regularity for each fixed tuple are needed. -/
theorem integral_coordinateDerivative
    {F : Times (n + 1) × Times (m + 1) →
      (Fin (n + 1 + m) → Times (n + 1) × Times (m + 1)) → A}
    (hF : ∀ v, ContDiffOn ℝ 1 (fun x => F x v) (cube (n + 1) ×ˢ cube (m + 1)))
    (ha : ∀ x ∈ domain (n + 1) (m + 1), Adds (F x)) :
    (∫ x, coordinateDerivative F x ∂measure (n + 1) (m + 1)) = boundary F := by
  unfold coordinateDerivative boundary
  rw [integral_finsetSum _ (fun i _ => integrable_term hF i)]
  erw [Fin.sum_univ_add (a := n + 1) (b := m + 1)]
  congr 1
  · simpa only [integral_smul, Fin.val_castAdd, axes_time, omitTime] using
      integral_time_sum hF ha
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul, Fin.val_natAdd]
    simp only [axes_height, heightTrace, heightTangent_axes]
    exact congrArg ((-1 : ℝ) ^ (n + 1 + j.val) • ·)
      (integral_height_partial j (hF (omitHeight (n + 1) j)))

/-- Stokes for the exterior derivative of a continuous alternating form field.
Both integrals use the standard volume in their own parameters. -/
theorem integral_extDerivWithin
    {ω : Times (n + 1) × Times (m + 1) →
      (Times (n + 1) × Times (m + 1)) [⋀^Fin (n + 1 + m)]→L[ℝ] A}
    (hω : ContDiffOn ℝ 1 ω (cube (n + 1) ×ˢ cube (m + 1))) :
    (∫ x, extDerivWithin ω (cube (n + 1) ×ˢ cube (m + 1)) x (axes (n + 1) (m + 1))
        ∂measure (n + 1) (m + 1)) =
      boundary (n := n) (m := m) (fun x v => ω x v) := by
  have hc (v : Fin (n + 1 + m) → Times (n + 1) × Times (m + 1)) :
      ContDiffOn ℝ 1 (fun x => ω x v) (cube (n + 1) ×ˢ cube (m + 1)) :=
    (ContinuousAlternatingMap.cpolynomialOn_apply (s := univ)).contDiffOn.comp
      (hω.prodMk contDiffOn_const) (mapsTo_univ _ _)
  refine Eq.trans ?_ (integral_coordinateDerivative (F := fun x v => ω x v) hc
    (fun x _ v i a b => (ω x).map_update_add v i a b))
  apply setIntegral_congr_fun ((measurable_ordered _).prod (measurable_cube _))
  intro x hx
  have h : x ∈ cube (n + 1) ×ˢ cube (m + 1) := ⟨hx.1.1, hx.2⟩
  simpa only [coordinateDerivative, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg,
    Int.cast_one] using extDerivWithin_apply (hω.differentiableOn one_ne_zero x h)
    (uniqueDiffOn_box _ _ x h) (axes (n + 1) (m + 1))

end GlobalResolutions.Kernel.Stokes
