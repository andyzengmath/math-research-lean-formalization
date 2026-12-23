import Hopf.ArticleDiskJets

/-!
# Moving the shear estimates away from the minimizing section
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

open Reduction Slope

/-- Combine the change in the transverse disk with the estimates at its true
minimum. The distance d measures tilt and w measures displacement from the minimum. -/
theorem combine_disk {A H C t x y f g l i d w : ℝ}
    (ha : 0 < A) (hh : 0 < H) (hc : 0 < C) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hx : x ≤ 2*d) (hy : y ≤ C*t^2)
    (hf : |f| ≤ A*(t^4*d + d^2)) (hg : |g-16*t^3| ≤ A*(t^4+d))
    (hl : |l-f| ≤ H*((t^2+x+y)*w + w^2)) (hi : |i-g| ≤ H*w) :
    let M := A + H*(C+2)
    |l| ≤ M*(t^2*w + t^4*d + w^2 + d^2) ∧ |i-16*t^3| ≤ M*(t^4+w+d) := by
  have hy' : (t^2+x+y)*w + w^2 ≤ (C+2)*(t^2*w + t^4*d + w^2 + d^2) := by
    calc
      _ ≤ (t^2+2*d+C*t^2)*w + w^2 := by gcongr
      _ ≤ _ := by
        linarith only [sq_nonneg (w-d),show 0 ≤ t^2*w by positivity,
          show 0 ≤ (C+2)*t^4*d by positivity,show 0 ≤ C*w^2 by positivity,
          show 0 ≤ (C+1)*d^2 by positivity]
  constructor
  · calc
      |l| ≤ |l-f| + |f| := by simpa using abs_add_le (l-f) f
      _ ≤ H*((t^2+x+y)*w + w^2) + A*(t^4*d + d^2) := add_le_add hl hf
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left hy' hh.le,
          show 0 ≤ A*t^2*w by positivity,show 0 ≤ A*w^2 by positivity]
  · calc
      |i-16*t^3| ≤ |i-g| + |g-16*t^3| := abs_sub_le _ _ _
      _ ≤ H*w + A*(t^4+d) := add_le_add hi hg
      _ ≤ _ := by
        linarith only [show 0 ≤ A*w by positivity,show 0 ≤ H*(C+1)*w by positivity,
          show 0 ≤ H*(C+2)*(t^4+d) by positivity]

def tilt (z : Axes) : ℝ := Real.sqrt (tiltSq z.val)

theorem tilt_sq (z : Axes) : tilt z ^ 2 = tiltSq z.val :=
  Real.sq_sqrt (tilt_nonneg _)

theorem tilt_near (z : Axes) :
    ∃ q ∈ anchors, tiltSq q = 0 ∧ ‖z.val-q‖ ≤ 2 * tilt z := by
  obtain ⟨q,hq,he,hl⟩ := equator_anchor z.property
  refine ⟨q,hq,he,?_⟩
  have hp : 0 ≤ tilt z := Real.sqrt_nonneg _
  nlinarith only [hp,hl,tilt_sq z]

theorem compact_marked : IsCompact {z ∈ anchors | tiltSq z = 0} := by
  have hc : Continuous tiltSq :=
    continuous_iff_continuousAt.mpr fun z ↦ (tilt_smooth z).continuousAt
  exact compact_anchors.inter_right (isClosed_eq hc continuous_const)

theorem disk_values {b : ℝ} (hb : Reduction.Window directions b) (t : ℝ)
    (z : Axes) {v : Four} (hv : ‖v‖ < b) :
    linearDisk t (z.val,v) = firstCoeff t (normalFrame hb (z,v)) ∧
    quadraticDisk t (z.val,v) = secondCoeff t (normalFrame hb (z,v)) := by
  change linearValue t (displaced directions (z,v)) =
      linearValue t (columns (normalFrame hb (z,v))) ∧
    quadraticValue t (displaced directions (z,v)) =
      quadraticValue t (columns (normalFrame hb (z,v)))
  rw [frame_eq hb (p := (z,v)) hv]
  exact ⟨rfl,rfl⟩

end Hopf.Ambient.Article
