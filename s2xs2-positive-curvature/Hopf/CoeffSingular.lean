import Hopf.CoeffTheorem

/-!
# Loss of a graph direction at either collinear locus
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

private theorem collinear_block (a b X Y Z W : ℝ) :
    slopeBlock (-1) 0 a X Y + slopeBlock 1 0 b Z W =
      a^2 * wulleWeight (-1) + b^2 * wulleWeight 1 + a^2/48 +
      (X-Y)^2/3 + (Z-13/3*W)^2 + 20/9 * W^2 := by
  unfold slopeBlock slopeCenter slopeLinear slopeQuad wulleWeight
  ring

private theorem collinear_minimum (a b : ℝ) (swap : Four → Four)
    (h : Function.Surjective swap) :
    IsLeast (Set.range (fun v ↦ twoBlocks (-1) 0 a b (swap v)))
      (a^2*wulleWeight (-1) + b^2*wulleWeight 1 + a^2/48) := by
  obtain ⟨v,hv⟩ := h 0
  simp only [twoBlocks,neg_zero,neg_neg,collinear_block]
  refine ⟨⟨v,?_⟩,?_⟩
  · simp [hv]
  · rintro _ ⟨w,rfl⟩
    exact ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))

/-- At either collinear locus the fixed-base graphs can miss the transverse
minimum. The exact excess explains the interior hypothesis in ray_minimum. -/
theorem collinear_gap {b : ℝ} (hb : Window directions b) (z : Axes)
    (hc : |cAxis z.val| = 1) :
    let c := cAxis z.val
    let x := dot eA z.val.2
    let y := dot eB z.val.2
    IsLeast (Set.range (rayCoeff (fixedArea wulle) z))
      (schur (normal hb (fixedArea wulle)) z + ((1-c)*x^2 + (1+c)*y^2)/96) := by
  have hs : sAxis z.val = 0 := by
    have h := sAxis_sq z.property
    rw [← sq_abs, hc] at h
    nlinarith
  dsimp only
  rw [wulle_ray,hs,(auxiliary_coefficients hb z).1,paired]
  let a := dot eA z.val.2
  let d := dot eB z.val.2
  change IsLeast (Set.range (twoBlocks (cAxis z.val) 0 a d))
    (a^2*wulleWeight (cAxis z.val) + d^2*wulleWeight (-cAxis z.val) +
      ((1-cAxis z.val)*a^2 + (1+cAxis z.val)*d^2)/96)
  rcases eq_or_eq_neg_of_abs_eq hc with h|h
  · let swap (v : Four) : Four := (v.2.2.1,v.2.2.2,v.1,v.2.1)
    have hu : Function.Surjective swap := fun w ↦ ⟨swap w,rfl⟩
    have he : twoBlocks 1 0 a d = fun v ↦ twoBlocks (-1) 0 d a (swap v) := by
      funext v
      simp only [twoBlocks,neg_zero,neg_neg,swap,add_comm]
    rw [h,he]
    convert collinear_minimum d a swap hu using 1
    ring
  · rw [h,neg_neg]
    convert collinear_minimum a d id Function.surjective_id using 1
    · rfl
    · ring

end Hopf.Ambient.Reduction.Auxiliary
