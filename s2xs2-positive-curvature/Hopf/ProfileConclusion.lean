import Hopf.ProfileSix

/-!
# The lower bound and equality case in the proof of Theorem II
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Tube
open Cheeger.Parametric hiding curvature curvature_continuous

variable {b r δ C t : ℝ} {hb : Window directions b} {s : Motion}

namespace ProfileLaw

attribute [local irreducible] curvature project

theorem global (h : ProfileLaw hb r δ C s) (ht : |t| ≤ δ) (hne : t ≠ 0) (P : Plane) :
    0 ≤ curvature P t ∧ (curvature P t = 0 ↔ Equatorial P) := by
  by_cases hp : P ∈ domainTube hb r
  · obtain ⟨z,v,hv,rfl⟩ := hp
    have hr := h.disk.size
    have hn := tilt_nonneg z.val
    have hn' : 0 ≤ min r (4/63) * (‖v - s z t‖^2 + t^4 * tiltSq z.val) := by positivity
    exact ⟨hn'.trans (h.lower ht z hv), (h.zero ht hne z hv).2⟩
  have hC := h.constant
  have hg : 0 < curvature P t :=
    lt_of_lt_of_le (by positivity) ((h.bounds t ht).exterior P hp)
  exact ⟨hg.le,fun he ↦ (hg.ne' he).elim,equatorial_curvature (h.bounds t ht).metric⟩

/-- In the coordinates (u,v,μ,ν,w-wₜ) the last six ordinary coordinate squares have
a positive common coefficient for each fixed small nonzero time. -/
theorem six_normal (h : ProfileLaw hb r δ C s) (ht : |t| ≤ δ) (hne : t ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ P : Plane, Equatorial P →
      ∃ (u v : ℝ) (f : Parameters → Plane) (l : Probe) (R : Columns → Parameters),
        let a : Parameters := ((u,v,0,0),0)
        f a = P ∧ Recovered f a l R ∧
        ∀ᶠ q in 𝓝 a, k * sixSquares q ≤ curvature (f q) t ∧
          (Equatorial (f q) ↔ q.1.2.2 = 0 ∧ q.2 = 0) := by
  have hr := h.disk.size
  let k := min r (4/63) * min (1/4) (t^4)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k,hk,fun P hp ↦ ?_⟩
  obtain ⟨z,e,u,v,hz,he,hs,heq,hc⟩ := angular_chart hp
  let x : Four := (u,v,0,0)
  have hx : x ∈ e.target := by simpa only [x,heq] using e.map_source hs
  have hi : e.symm x = z := by change e.symm (u,v,0,0) = z; rw [← heq, e.left_inv hs]
  have h₀ : tiltSq (e.symm x).val = 0 := by
    simpa [x] using hc.self_of_nhds.2.1
  obtain ⟨hf,l,R,hR⟩ := h.center_chart ht he hx h₀
  rw [hi,hz] at hf
  refine ⟨u,v,centeredMap hb e s t,l,R,hf,hR,?_⟩
  filter_upwards [h.shifted_lower ht he hx,continuousAt_fst.eventually hc] with q hq ha
  have hq' := hq.1
  rw [ha.2.1] at hq'
  have hbnd : k * sixSquares q ≤ curvature (centeredMap hb e s t q) t := by
    unfold k
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (sixSquares_le q t) (by positivity)).trans hq'
  refine ⟨hbnd,?_⟩
  rw [← (h.global ht hne (centeredMap hb e s t q)).2]
  constructor
  · intro hzero
    have hn : 0 ≤ sixSquares q := by unfold sixSquares; positivity
    exact (sixSquares_zero _).mp (le_antisymm
      (nonpos_of_mul_nonpos_right (hbnd.trans_eq hzero) hk) hn)
  · rintro ⟨hη,hw⟩
    apply hq.2 hw
    rw [ha.2.1,hη]
    simp

end ProfileLaw

end Hopf.Ambient.Reduction
