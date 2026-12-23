import Hopf.FrameDifferentials
import Hopf.SegmentTaylor

/-!
# Scaling all eighteen displacements at a flat frame

In the difference between the first deformation and 1/2048 of the
background, scale time by h and every displacement by h². The contribution
of the original flat plane has a known fourth-order factor. The remaining
terms involve a background Hessian and a differential of the response,
evaluated at possibly different points along the displacement.
-/

noncomputable section
open Set
open scoped ContDiff
namespace Hopf.Ambient.Deformation
open Cheeger

def timeSquare : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

def movingExcess (q : Columns) (h k : ℝ) (b : Columns) (r : ℝ × ℝ) : ℝ :=
  2047/2048 * (backgroundHess q ((r.1*h^2) • b) b b / 2) +
    k^2 * responseDiff (h*k) q ((r.2*h^2) • b) b

def goodSegment (q w : Columns) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, usable q (s • w)

attribute [local irreducible] sec frameBackground frameResponse fixedFactor displace

private theorem comparison_identity {F B H G A D h k : ℝ}
    (a : F = B + (h*k)^2 * H) (b : B = (h^2)^2 * (A / 2))
    (c : H = G + h^2 * D) {V : ℝ} (d : (h*k)^2 * G = (h*k)^4 * V) :
    F - B / 2048 = h^4 * (2047/2048 * (A/2) + k^2 * D + k^4 * V) := by
  rw [a, b, c]
  linear_combination d

theorem transverse_exact {x y : Frame ℝ} {m : Vec} (hm : dot m m = 1)
    (hp : aligned m x.p) (hu : aligned m x.u) (hv : aligned m x.v)
    {h k : ℝ} (ht : Admissible (h*k) 0) (b : Columns)
    (hs : goodSegment (columns x) (h^2 • b))
    (he : displace (columns x) (h^2 • b) = columns y) :
    ∃ r ∈ timeSquare, 18 * sec (h*k) 0 y - 18 * sec 0 0 y / 2048 =
      h^4 * (movingExcess (columns x) h k b r + k^4 * fixedFactor (h*k) (x.p,m)) := by
  have ok (s) (hs' : s ∈ Icc (0 : ℝ) 1) : usable (columns x) ((s*h^2) • b) := by
    rw [← smul_smul]
    exact hs s hs'
  obtain ⟨f, df⟩ := background_minimum (x := x) ⟨m,hm,hp,hu,hv⟩
  obtain ⟨u, a, A⟩ := segment_second (h^2) b
    (fun s hs' ↦ smooth_frameBackground contDiffAt_const contDiffAt_id x.hp (ok s hs')) f df
  obtain ⟨v, d, D⟩ := segment_first (f := frameResponse (h*k) (columns x)) (h^2) b
    (fun s hs' ↦ smooth_frameResponse contDiffAt_const contDiffAt_const contDiffAt_id
      ht x.hp (ok s hs'))
  refine ⟨(u,v), ⟨a,d⟩, ?_⟩
  rw [← frameBackground_at he]
  exact comparison_identity (displace_time he ht) A D (center_response hm hp hu hv ht)

attribute [local irreducible] responseDiff backgroundHess

theorem movingExcess_zero (q : Columns) (k : ℝ) (b : Columns) (r : ℝ × ℝ) :
    movingExcess q 0 k b r = movingExcess q 0 k b 0 := by
  simp only [movingExcess, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_smul]

theorem smooth_movingExcess {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {q b : X → Columns} {h k : X → ℝ} {r : X → ℝ × ℝ}
    (hq : ContDiffAt ℝ ∞ q x) (hh : ContDiffAt ℝ ∞ h x) (hk : ContDiffAt ℝ ∞ k x)
    (hb : ContDiffAt ℝ ∞ b x) (hr : ContDiffAt ℝ ∞ r x)
    (hp : unitSphereProduct (q x).1) (hu : usable (q x) 0) (ha : Admissible (h x*k x) 0)
    (he : h x = 0) :
    ContDiffAt ℝ ∞ (fun y ↦ movingExcess (q y) (h y) (k y) (b y) (r y)) x := by
  have ok (a : ℝ) : usable (q x) ((a*h x^2) • b x) := by simpa [he] using hu
  have d := smooth_backgroundHess hq ((hr.fst.mul (hh.pow 2)).smul hb) hp (ok _)
  have e := smooth_responseDiff (hh.mul hk) hq ((hr.snd.mul (hh.pow 2)).smul hb) ha hp (ok _)
  exact (contDiffAt_const.mul (((d.clm_apply hb).clm_apply hb).div_const 2)).add
    ((hk.pow 2).mul (e.clm_apply hb))

end Hopf.Ambient.Deformation
