import Hopf.Riemann

/-!
# Transport under a linear coordinate involution

Pulling back a field of bilinear forms by a fixed linear map transports its first two
derivatives by the chain rule. If the map is an involution, lowering a Christoffel symbol
identifies the transformed vector, and the coordinate curvature numerator is invariant.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient

local instance : NormedAddCommGroup MetricDerivative := inferInstance
local instance : NormedSpace ℝ MetricDerivative := inferInstance

private theorem component_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K : E → F} (R : E →L[ℝ] E) (l m : F →L[ℝ] ℝ)
    (h : ∀ y, l (K (R y)) = m (H y)) {z : E}
    (hdH : DifferentiableAt ℝ H z) (hdK : DifferentiableAt ℝ K (R z)) (w : E) :
    l (fderiv ℝ K (R z) (R w)) = m (fderiv ℝ H z w) := by
  have he : l ∘ K ∘ R = m ∘ H := funext h
  have dl := l.hasFDerivAt.comp z (hdK.hasFDerivAt.comp z R.hasFDerivAt)
  rw [he] at dl
  exact DFunLike.congr_fun (dl.unique (m.hasFDerivAt.comp z hdH.hasFDerivAt)) w

private def formComponent (u v : E) : Form →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ Covector u)

private theorem invertible_pullback {A B : Form} (R : E →L[ℝ] E) (hR : ∀ w, R (R w) = w)
    (hAB : ∀ u v, B (R u) (R v) = A u v) (hi : B.IsInvertible) : A.IsInvertible := by
  have hid : R.comp R = ContinuousLinearMap.id ℝ E := ContinuousLinearMap.ext hR
  let e := ContinuousLinearEquiv.ofContinuousLinearMap R R hid hid
  obtain ⟨k, hk⟩ := hi
  refine ⟨(e.trans k).trans (e.arrowCongr (.refl ℝ ℝ)), ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change k.toContinuousLinearMap (R u) (R v) = A u v
  rw [hk]
  exact hAB u v

variable {H K : E → Form} (R : E →L[ℝ] E)
  (h : ∀ z u v, K (R z) (R u) (R v) = H z u v)
  (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K)

include h hH hK

private theorem deriv_pullback (z w u v : E) :
    fderiv ℝ K (R z) (R w) (R u) (R v) = fderiv ℝ H z w u v :=
  component_deriv R (formComponent (R u) (R v)) (formComponent u v) (fun y ↦ h y u v)
    (hH.differentiable (by simp) z) (hK.differentiable (by simp) (R z)) w

/-- At the origin, the metric derivative transforms in all three vector slots. -/
theorem fderiv_linear_pullback (w u v : E) :
    fderiv ℝ K 0 (R w) (R u) (R v) = fderiv ℝ H 0 w u v := by
  simpa only [map_zero] using deriv_pullback R h hH hK 0 w u v

private theorem second_deriv_pullback (z a b u v : E) :
    fderiv ℝ (fderiv ℝ K) (R z) (R a) (R b) (R u) (R v) =
      fderiv ℝ (fderiv ℝ H) z a b u v := by
  let c (x y t : E) : MetricDerivative →L[ℝ] ℝ :=
    (formComponent y t).comp (ContinuousLinearMap.apply ℝ Form x)
  exact component_deriv R (c (R b) (R u) (R v)) (c b u v)
    (fun y ↦ deriv_pullback R h hH hK y b u v)
    ((hH.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)
    ((hK.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (R z)) a

/-- Raising the lowered Christoffel covector commutes with the coordinate involution. -/
theorem gamma_linear_pullback (hR : ∀ w, R (R w) = w) (hi : (K 0).IsInvertible) (u v : E) :
    gamma K 0 (R u) (R v) = R (gamma H 0 u v) := by
  have h0 (a b : E) : K 0 (R a) (R b) = H 0 a b := by simpa only [map_zero] using h 0 a b
  have hiH := invertible_pullback R hR h0 hi
  apply hi.injective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨b, rfl⟩ : ∃ b, R b = w := ⟨R w, hR w⟩
  rw [gamma, christoffel_lower hi, h0, gamma, christoffel_lower hiH]
  simp only [lower_apply, fderiv_linear_pullback R h hH hK]

/-- The coordinate curvature numerator is unchanged after transporting both generators. -/
theorem curvNum_linear_pullback (hR : ∀ w, R (R w) = w) (hi : (K 0).IsInvertible) (u v : E) :
    curvNum (K 0) (fderiv ℝ (fderiv ℝ K) 0) (gamma K 0) (R u) (R v) =
      curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0) u v := by
  have h0 (a b : E) : K 0 (R a) (R b) = H 0 a b := by simpa only [map_zero] using h 0 a b
  have h2 (a b c d : E) : fderiv ℝ (fderiv ℝ K) 0 (R a) (R b) (R c) (R d) =
      fderiv ℝ (fderiv ℝ H) 0 a b c d := by
    simpa only [map_zero] using second_deriv_pullback R h hH hK 0 a b c d
  simp only [curvNum, h2, gamma_linear_pullback R h hH hK hR hi, h0]

end Hopf.Ambient
