import Hopf.ProfileQuotient

/-!
# Joint smoothness and all base derivatives of the reduced curvature
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Tube
open Cheeger.Parametric hiding curvature curvature_continuous

variable {b r d t : ℝ} {hb : Window directions b} {s : Motion}
  {e : OpenPartialHomeomorph Axes Four}

theorem motion_smooth (hm : Minimizer (data directions_normal hb) r d s)
    (he : AxisChart e) {x : Four} (hx : x ∈ e.target) (ht : |t| < d) :
    ContDiffAt ℝ ∞ (fun p : Four × ℝ ↦ s (e.symm p.1) p.2) (x,t) :=
  hm.smooth _ (axis_member directions_normal hb he) x hx t ht

/-- Smooth representatives of the moving planes in every oriented base chart. -/
theorem minimizingPlane_smooth (hm : Minimizer (data directions_normal hb) r d s)
    (he : AxisChart e) {x : Four} (hx : x ∈ e.target) (ht : |t| < d) :
    ∃ y : Four × ℝ → Frame ℝ, ContDiffAt ℝ ∞ (columns ∘ y) (x,t) ∧
      ∀ᶠ p in 𝓝 (x,t), plane (y p) = minimizingPlane hb s (onFlat (e.symm p.1)) p.2 := by
  let q (p : Four × ℝ) := (e.symm p.1, s (e.symm p.1) p.2)
  let y := normalFrame hb ∘ q
  have htime : ∀ᶠ p : Four × ℝ in 𝓝 (x,t), |p.2| < d :=
    continuousAt_snd.abs.eventually (Iio_mem_nhds ht)
  have hw (p : Four × ℝ) (hp : |p.2| < d) : ‖(q p).2‖ < b :=
    (hm.tube (e.symm p.1) hp (hm.root (e.symm p.1) p.2 hp).1).2
  refine ⟨y,?_,htime.mono fun p hp ↦ (minimizingPlane_eq hm hp (e.symm p.1)).symm⟩
  have ha : ContDiffAt ℝ ∞ (fun p : Four × ℝ ↦ (e.symm p.1).val) (x,t) :=
    (he.1 x hx).comp (x,t) (f := fun p : Four × ℝ ↦ p.1) contDiffAt_fst
  have hs := directions_normal.shift_smooth ha (motion_smooth hm he hx ht)
    (e.symm x).property (hb.valid (e.symm x) _ (hw (x,t) ht))
  exact hs.congr_of_eventuallyEq (htime.mono fun p hp ↦ frame_eq hb (p := q p) (hw p hp))

def remainderOn (hb : Window directions b) (s : Motion) (P : FlatLocus) (t : ℝ) : ℝ :=
  curvature (minimizingPlane hb s P t) t - t^4 * coefficientOn P

theorem actual_derivatives (hm : Minimizer (data directions_normal hb) r d s)
    (he : AxisChart e) {K : Set Four} (hk : IsCompact K) (hs : K ⊆ e.target) :
    BaseEstimate (fun p ↦ remainderOn hb s (onFlat (e.symm p.1)) p.2) 5 K (d/2) := by
  intro k
  obtain ⟨C,hC,hk'⟩ := reduced_derivatives hm he hk hs k
  refine ⟨C,hC,fun x hx t ht j hj ↦ ?_⟩
  have eq : (fun y ↦ remainderOn hb s (onFlat (e.symm y)) t) =
      (fun y ↦ error directions s (e.symm y) t) :=
    funext fun y ↦ reduced_eq hm (ht.trans_lt (half_lt_self hm.time)) _
  rw [eq]
  exact hk' x hx t ht j hj

end Hopf.Ambient.Reduction
