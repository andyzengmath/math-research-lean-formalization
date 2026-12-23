import Hopf.RemarkSmooth
import Hopf.RemarkBackground
import Hopf.CheegerProposition
import Hopf.ProfileDisk

/-!
# Normal minimization from the scaled Cheeger background
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Tube Cheeger Deformation Slope
open Cheeger.Parametric

/-- This structure specifies the initial function on all unoriented planes.
No variation estimates enter the definition. -/
structure Start (K : Path) (b : ℝ) : Prop where
  smooth : Smooth K b
  initial : ∃ c : ℝ, 0 < c ∧ ∀ P, K P 0 = c * Parametric.curvature 1 P

variable {b : ℝ} {K : Path} {hb : Window directions b}

theorem Start.background (h : Start K b) (P : Plane) :
    0 ≤ K P 0 ∧ (K P 0 = 0 ↔ Flat P) := by
  obtain ⟨c,hc,he⟩ := h.initial
  obtain ⟨hle,hzero⟩ := (proposition21 zero_lt_one).1 P
  rw [he]
  exact ⟨mul_nonneg hc.le hle,by rwa [mul_eq_zero,or_iff_right hc.ne']⟩

def bundle (hb : Window directions b) (h : Start K b) :
    TubeData Four Four (fun _ : Axes ↦ Four) (normal hb K) where
  charts := axisCharts
  cover := axis_cover
  domain := fun _ ↦ window b
  center := fun _ ↦ ⟨by simpa using hb.size,by simpa using hb.size⟩
  isOpen := fun c _ ↦ open_patch b c
  smooth := h.smooth.chart hb
  zero := by
    intro z
    rw [normal,project_zero]
    exact (h.background _).2.mpr ((anchorPlane_iff _).mpr ⟨z,rfl⟩)
  nonneg := fun _ _ _ ↦ (h.background _).1
  positive := by
    intro z
    obtain ⟨c,hc,he⟩ := h.initial
    have eq : normal hb K z 0 = fun v ↦ c * Parametric.curvature 1 (project hb (z,v)) :=
      funext fun _ ↦ he _
    rw [eq]
    exact initial_positive hb z hc

theorem Start.exterior (h : Start K b) {r : ℝ} (hd : NormalDisk hb r) :
    ∃ a : ℝ, 0 < a ∧ ∀ P ∉ domainTube hb r, ∀ t : ℝ, |t| < a → a ≤ K P t := by
  let : CompactSpace Plane := ⟨plane_compact⟩
  apply exterior_lower_bound (Φ := fun z v ↦ project hb (z,v))
    (G := fun q ↦ K q.1 q.2) hd.size (h.smooth.continuous (by simpa using hb.size))
    (fun P ↦ (h.background P).1) _ hd.open_image
  intro P hp
  obtain ⟨z,hz⟩ := (anchorPlane_iff _).mp ((h.background P).2.mp hp)
  exact ⟨z,(project_zero hb z).trans hz⟩

/-- Restrict the same critical section to the common geometric disk. -/
theorem Start.minimum (h : Start K b) (hb : Window directions b) :
    ∃ r d s, NormalDisk hb r ∧ Minimizer (bundle hb h) r d s := by
  let : CompactSpace Axes := axes_compact
  obtain ⟨r,d,s,hm⟩ := (bundle hb h).minimizing_section
  obtain ⟨w,hw,hc⟩ := disk_radius directions_normal hb
  obtain ⟨a,ha,ho,hi⟩ := normal_tube hb
  let ρ := min (min r b) (min w a)
  have hρ : 0 < ρ := lt_min (lt_min (hm.time.trans_le hm.size) hb.size) (lt_min hw ha)
  have hr : ρ ≤ r ∧ ρ ≤ b := le_min_iff.mp (min_le_left _ _)
  have hv : ρ ≤ w ∧ ρ ≤ a := le_min_iff.mp (min_le_right _ _)
  have hd : NormalDisk hb ρ :=
    ⟨hρ,hr.2,fun p hp ↦ hc p (hp.trans_le hv.1),ho ρ hv.2,fun _ ↦ flat_inside hb hρ,
      fun p q hp hq ↦ hi p q (hp.trans_le hv.2) (hq.trans_le hv.2)⟩
  obtain ⟨c,hc',he⟩ := (bundle hb h).uniform_roots hρ
  refine ⟨ρ,min d (min ρ c),s,hd,lt_min hm.time (lt_min hρ hc'),
    (min_le_right _ _).trans (min_le_left _ _),fun z ↦ (hm.control z).shrink hr.1,
    ?_,hm.center,fun e h₁ x h₂ t ht ↦ hm.smooth e h₁ x h₂ t (lt_min_iff.mp ht).1⟩
  intro z t ht
  obtain ⟨htd,ht'⟩ := lt_min_iff.mp ht
  obtain ⟨v,hv⟩ := he z t (lt_min_iff.mp ht').2
  have eq := hm.unique z htd (w := v) ⟨hv.1.trans_le hr.1,hv.2⟩
  exact eq ▸ hv

end Hopf.Ambient.Reduction.Auxiliary
