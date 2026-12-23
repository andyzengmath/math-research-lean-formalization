import Hopf.RemarkEstimate
import Hopf.RemarkHessian

/-!
# From the two normalizations to sectional curvature
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Tube Cheeger Deformation Slope
open Cheeger.Parametric

variable {K : Path} {b r d t a : ℝ} {hb : Window directions b}
  {Q : Axes → ℝ} {s : Motion} {e : OpenPartialHomeomorph Axes Four} {x : Four}

/-- The factor is the ratio of squared areas, or the constant one third. -/
structure Scale (b : ℝ) (S D K : Path) : Prop where
  smooth : Smooth S b
  continuous : ∀ P, ContinuousAt (fun q : Plane × ℝ ↦ D q.1 q.2) (P,0)
  initial : ∀ P, 0 < D P 0 ∧ D P 0 < 2
  identity : ∀ P t, |t| < b → K P t = D P t * S P t

variable {S D : Path}

theorem Scale.bound (h : Scale b S D K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → ∀ P, 0 < D P t ∧ D P t < 2 := by
  have local_bound (P : Plane) (_ : P ∈ Set.univ) :
      ∀ᶠ q : ℝ × Plane in 𝓝 (0,P), 0 < D q.2 q.1 ∧ D q.2 q.1 < 2 := by
    have hu : ContinuousAt (fun q : ℝ × Plane ↦ D q.2 q.1) (0,P) :=
      (h.continuous P).comp (f := fun q : ℝ × Plane ↦ (q.2,q.1)) (x := (0,P))
        (continuousAt_snd.prodMk continuousAt_fst)
    exact hu.eventually (isOpen_Ioo.eventually_mem (h.initial P))
  have hu := plane_compact.eventually_forall_of_forall_eventually
    (P := fun t P ↦ 0 < D P t ∧ D P t < 2) local_bound
  obtain ⟨ε,hε,hi⟩ := Metric.eventually_nhds_iff.mp hu
  exact ⟨ε,hε,fun t ht P ↦ hi (y := t) (by simpa using ht) P (mem_univ _)⟩

/-- One normal disk and a common interval for both the reduced expansion
and the six positive normal directions of the actual sectional curvature. -/
def Conclusion (hb : Window directions b) (S K : Path) (Q : Axes → ℝ) (a : ℝ) : Prop :=
  ∃ r d C β s, Estimate hb K Q a r d C β s ∧
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ d ∧ ∀ t, |t| < δ → t ≠ 0 →
      (∀ P, 0 ≤ S P t ∧ (S P t = 0 ↔ Equatorial P)) ∧
      (∀ P ∉ domainTube hb r, β/2 ≤ S P t) ∧
      (∀ (z : Axes) (v : Four), ‖v‖ < r →
        min r (a/2) / 2 * (‖v - s z t‖^2 + t^2 * tiltSq z.val) ≤ S (project hb (z,v)) t) ∧
      SixPositive (fun P ↦ S P t)

theorem Data.conclusion (h : Data hb K Q a) (hs : Scale b S D K) :
    Conclusion hb S K Q a := by
  obtain ⟨r,d,C,β,s,hm⟩ := h.estimate
  obtain ⟨ε,hε,hu⟩ := hs.bound
  refine ⟨r,d,C,β,s,hm,min d ε,lt_min hm.time hε,min_le_left _ _,?_⟩
  intro t ht hne
  obtain ⟨htd,hte⟩ := lt_min_iff.mp ht
  have hi := hm.inside htd.le
  have hb' := hi.trans_le (hm.section_min.size.trans hm.disk.bound)
  have hg (P : Plane) : 0 ≤ S P t ∧ (S P t = 0 ↔ Equatorial P) := by
    have hp := hm.global htd.le hne P
    have hD := (hu t hte P).1
    rw [hs.identity P t hb',mul_eq_zero,or_iff_right hD.ne'] at hp
    exact ⟨nonneg_of_mul_nonneg_right hp.1 hD,hp.2⟩
  have two (P : Plane) : K P t ≤ 2*S P t := by
    rw [hs.identity P t hb']
    exact mul_le_mul_of_nonneg_right (hu _ hte P).2.le (hg _).1
  have hl (z : Axes) (v : Four) (hv : ‖v‖ < r) :
      min r (a/2) / 2 * (‖v - s z t‖^2 + t^2 * tiltSq z.val) ≤ S (project hb (z,v)) t := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀' (two_pos : (0 : ℝ) < 2)).mpr ((hm.lower htd.le z hv).trans (two _))
  have hc : 0 < min r (a/2) / 2 := half_pos (lt_min hm.disk.size (half_pos h.pos))
  refine ⟨hg,fun P hp ↦ ?_,hl,?_⟩
  · exact (div_le_iff₀' (two_pos : (0 : ℝ) < 2)).mpr
      ((hm.exterior P hp t htd.le).trans (two P))
  · exact six_positive hb s (fun P ↦ S P t) hm.disk.size hc hne (hs.smooth.slice hb')
      (fun _ he _ hx ↦ h.slice hm.section_min hi he hx)
      (fun z hz ↦ (h.origin_min hm.section_min hi z hz).1) hg hl

end Hopf.Ambient.Reduction.Auxiliary
