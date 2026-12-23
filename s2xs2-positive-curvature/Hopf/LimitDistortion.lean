import Hopf.LimitUniform
import Hopf.LimitBounds

/-!
# Distance distortion under relative metric comparison
-/

open Filter
open scoped ContDiff

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

/-- Relative tensor bounds and an exact pullback relation control intrinsic distances. -/
theorem distortion {G H A B : E → Form} {a b c K δ : ℝ} {f : E → E}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hK : 0 < K)
    (hδ : 0 ≤ δ) (hd : δ < 1) (he : 1 + δ ≤ K ^ 2 * (1 - δ))
    (hG : Joined G) (hA : Near (a • G) A δ) (hB : Near (b • H) B δ)
    (hm : ∀ p, unitSphereProduct p → unitSphereProduct (f p))
    (hf : ∀ p, unitSphereProduct p → ContDiffAt ℝ ∞ f p)
    (hp : ∀ p, unitSphereProduct p → ∀ v, tangentAt p v →
      B (f p) (fderiv ℝ f p v) (fderiv ℝ f p v) = c * A p v v)
    (x y : E) (hx : unitSphereProduct x) (hy : unitSphereProduct y) :
    distance H (f x) (f y) ≤ K * (Real.sqrt (c * a / b) * distance G x y) := by
  have hpos : 0 < c * a / b := div_pos (mul_pos hc ha) hb
  have hscale := mul_pos hK (Real.sqrt_pos.2 hpos)
  rw [← mul_assoc]
  refine hG.compare hscale f ?_ hx hy
  intro x' y' r piece
  obtain ⟨hr, q, rfl, rfl, hq, dq, hbound⟩ := piece
  have hmap (s : ℝ) : unitSphereProduct ((f ∘ q) s) := hm _ (hq s)
  have dmap (s : ℝ) : HasDerivAt (f ∘ q) (fderiv ℝ f (q s) (deriv q s)) s :=
    ((hf _ (hq s)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (dq s).hasDerivAt
  refine ⟨mul_nonneg hscale.le hr, f ∘ q, rfl, rfl, hmap,
    fun s ↦ (dmap s).differentiableAt, ?_⟩
  intro s hs
  let p := q s
  let v := deriv q s
  let w := fderiv ℝ f p v
  have hv : tangentAt p v := curve_tangent (Eventually.of_forall hq) (dq s).hasDerivAt
  have hw : tangentAt (f p) w := curve_tangent (Eventually.of_forall hmap) (dmap s)
  have lower : (1 - δ) * (b * H (f p) w w) ≤ B (f p) w w := (hB _ (hmap s) _ hw).1
  have upper : A p v v ≤ (1 + δ) * (a * G p v v) := (hA p (hq s) v hv).2
  rw [show B (f p) w w = c * A p v v from hp p (hq s) v hv] at lower
  rw [(dmap s).deriv]
  change H (f p) w w ≤ _
  apply le_of_mul_le_mul_left _ (mul_pos (sub_pos.mpr hd) hb)
  calc
    ((1 - δ) * b) * H (f p) w w ≤ c * ((1 + δ) * (a * G p v v)) := by
      rw [mul_assoc]
      exact lower.trans (mul_le_mul_of_nonneg_left upper hc.le)
    _ ≤ c * ((1 + δ) * (a * r ^ 2)) := by
      gcongr
      exact hbound s hs
    _ ≤ c * ((K ^ 2 * (1 - δ)) * (a * r ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (by positivity)) hc.le
    _ = ((1 - δ) * b) * (K * Real.sqrt (c * a / b) * r) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hpos.le]
      field_simp [hb.ne']

end Hopf.Ambient.Cheeger.Parametric.Comparison
