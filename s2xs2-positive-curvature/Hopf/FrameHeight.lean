import Hopf.HeightComparison

/-!
# Height comparison for arbitrary frames

Euclidean squared lengths control how much the vertical coordinates grow when an
orthonormal basis is replaced by the two original frame columns.
-/

noncomputable section

namespace Hopf.Ambient.Deformation

open Cheeger

/-- One plus the sum of the Euclidean squared lengths of the two tangent columns. -/
def frameMass (p : Columns) : ℝ := 1 + dot6 p.2.1 p.2.1 + dot6 p.2.2 p.2.2

private theorem length_nonneg (u : E) : 0 ≤ dot6 u u :=
  add_nonneg (dot_self_nonneg u.1) (dot_self_nonneg u.2)

theorem frameMass_pos (p : Columns) : 0 < frameMass p := by
  unfold frameMass
  linarith only [length_nonneg p.2.1, length_nonneg p.2.2]

theorem frameMass_continuous : Continuous frameMass := by
  unfold frameMass dot6 dot
  fun_prop

private theorem vertical_nonneg (u : E) : 0 ≤ verticalSq u :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Bound the height of any vector in the span of an orthonormal pair. -/
private theorem vertical_of_span {u v w : E} (hu : dot6 u u = 1) (huv : dot6 u v = 0)
    (hv : dot6 v v = 1) (c d : ℝ) (hw : w = c • u + d • v) :
    verticalSq w ≤ dot6 w w * (verticalSq u + verticalSq v) := by
  subst w
  have pair (x : E) : dot6 x (c • u + d • v) = c * dot6 x u + d * dot6 x v := by
    change dot6 x (add6 (scale6 c u) (scale6 d v)) = _
    rw [dot6_add_right, dot6_scale_right, dot6_scale_right]
  have norm : dot6 (c • u + d • v) (c • u + d • v) = c^2 + d^2 := by
    rw [pair, dot6_comm _ u, dot6_comm _ v, pair, pair, dot6_comm v u, hu, huv, hv]
    ring
  have coord (a b : ℝ) : (c*a + d*b)^2 ≤ (c^2 + d^2) * (a^2 + b^2) := by
    linarith only [sq_nonneg (c*b - d*a)]
  have hs : zs (c • u + d • v) = c * zs u + d * zs v := by simp [zs, eC, dot]
  have ht : zt (c • u + d • v) = c * zt u + d * zt v := by simp [zt, eC, dot]
  rw [norm]
  unfold verticalSq
  rw [hs, ht]
  linarith only [coord (zs u) (zs v), coord (zt u) (zt v)]

attribute [local irreducible] sectionValue

/-- Transfer a normalized height estimate to every independent tangent pair at fixed time. -/
theorem height_unnormalized {t β : ℝ} (hb : 0 < β)
    (h : ∀ y : Frame ℝ, columns y ∈ normalFrames → heightBound t β y) (x : Frame ℝ) :
    β * t^4 * heightSq (columns x) ≤ frameMass (columns x) * (18 * sec t 0 x) := by
  obtain ⟨a, b, c, ha, hc, hq⟩ := normalize_frame x
  let q : Columns := (x.p, a • x.u, b • x.u + c • x.v)
  let y : Frame ℝ := ⟨q.1, q.2.1, q.2.2, hq.1, hq.2.1, hq.2.2.1, normal_frame q hq⟩
  have boundCol (w : E) (s r : ℝ) (hw : w = s • y.u + r • y.v) :
      verticalSq w ≤ dot6 w w * (verticalSq y.u + verticalSq y.v) :=
    vertical_of_span hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2 s r hw
  have hu := boundCol x.u a⁻¹ 0 (by
    change x.u = a⁻¹ • (a • x.u) + (0 : ℝ) • _
    simp [smul_smul, ha])
  have hv := boundCol x.v (-(c⁻¹*b) * a⁻¹) c⁻¹ (by
    change x.v = (-(c⁻¹*b) * a⁻¹) • (a • x.u) + c⁻¹ • (b • x.u + c • x.v)
    rw [smul_add, smul_smul, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ ha,
      mul_one, inv_mul_cancel₀ hc, one_smul, neg_smul, neg_add_cancel_left])
  have height : heightSq (columns x) ≤ frameMass (columns x) * heightSq (columns y) := by
    change verticalSq x.p + verticalSq x.u + verticalSq x.v ≤
      (1 + dot6 x.u x.u + dot6 x.v x.v) * (verticalSq x.p + verticalSq y.u + verticalSq y.v)
    linarith only [hu, hv, vertical_nonneg y.u, vertical_nonneg y.v,
      mul_nonneg (length_nonneg x.u) (vertical_nonneg x.p),
      mul_nonneg (length_nonneg x.v) (vertical_nonneg x.p)]
  have curvature : sec t 0 y = sec t 0 x := by
    simpa only [sec, y, q, zero_smul, add_zero] using
      sectionValue_basis t 0 x.hp x.u x.v a 0 b c (by simpa using mul_ne_zero ha hc)
  have bound := h y hq
  unfold heightBound at bound
  rw [curvature] at bound
  have hy : β * t^4 * heightSq (columns y) ≤ 18 * sec t 0 x := by
    linarith only [bound, background_nonneg y]
  calc
    β * t^4 * heightSq (columns x) ≤ β * t^4 * (frameMass (columns x) * heightSq (columns y)) :=
      mul_le_mul_of_nonneg_left height (mul_nonneg hb.le (by positivity))
    _ = frameMass (columns x) * (β * t^4 * heightSq (columns y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hy (frameMass_pos _).le

end Hopf.Ambient.Deformation
