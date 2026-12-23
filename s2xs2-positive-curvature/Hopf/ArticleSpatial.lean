import Hopf.ArticleDisplacement
import Hopf.ArticleVertical
import Hopf.ArticleCenter

/-!
# Spatial estimates in the recentered coordinates of Section 6
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

open Reduction Slope

variable {b r δ C : ℝ} {hb : Reduction.Window directions b} {s : Reduction.Motion}

attribute [local irreducible] firstCoeff secondCoeff linearDisk quadraticDisk

/-- Both inequalities on the actual stationary disk, still in units of 18 sec.
The tilt norm and displacement from s are independent. -/
theorem spatial_coefficients (law : ProfileLaw hb r δ C s) :
    ∃ A ε ρ : ℝ, 0 < A ∧ 0 < ε ∧ 0 < ρ ∧ ρ ≤ r ∧
      ∀ t : ℝ, 0 < t → t < ε → ∀ z : Axes, tilt z < ρ → ∀ v : Four, ‖v‖ < ρ →
        let x := normalFrame hb (z,v)
        let w := ‖v-s z t‖
        let d := tilt z
        |firstCoeff t x| ≤ A*(t^2*w + t^4*d + w^2 + d^2) ∧
        |secondCoeff t x - 16*t^3| ≤ A*(t^4 + w + d) := by
  obtain ⟨A,a,ha,hd,center⟩ := center_control law
  obtain ⟨H,e,hh,he,move⟩ := vertical_estimate compact_marked linearDisk quadraticDisk
    (fun _ hz ↦ (disk_smooth hz.1).1) (fun _ hz ↦ (disk_smooth hz.1).2)
    (fun _ hz ↦ disk_jets hz.1 hz.2)
  have hc := law.constant
  let ρ := min r (e/2)
  have hρ : 0 < ρ := lt_min law.disk.size (half_pos he)
  have hρr : ρ ≤ r := min_le_left _ _
  have hρe : ρ ≤ e/2 := min_le_right _ _
  have hρb := hρr.trans law.disk.bound
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, C*t^2 < ρ :=
    (continuousAt_const.mul (continuousAt_id.pow 2)).eventually_lt continuousAt_const
      (by simpa using hρ)
  obtain ⟨a',hd',near⟩ := Metric.eventually_nhds_iff.mp hsmall
  refine ⟨A + H*(C+2),min (min a a') (min δ e),ρ,by positivity,
    lt_min (lt_min hd hd') (lt_min law.time he),hρ,hρr,?_⟩
  intro t ht ht' z hz v hv
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht'
  obtain ⟨hta,hta'⟩ := lt_min_iff.mp h₁
  obtain ⟨htδ,hte⟩ := lt_min_iff.mp h₂
  have order := (law.bounds t ((abs_of_pos ht).trans_le htδ.le)).order z
  rw [abs_of_pos ht] at order
  have hs : ‖s z t‖ < ρ :=
    order.trans_lt (near (y := t) (by simpa [Real.dist_eq,abs_of_pos ht] using hta'))
  obtain ⟨q,hq,heq,hzq⟩ := tilt_near z
  obtain ⟨hl,hi⟩ := move q ⟨hq,heq⟩ z.val (s z t) v t ht hte
    (by linarith only [hzq,hz,hρe]) (by linarith only [hs,hρe,he])
    (by linarith only [hv,hρe,he])
  obtain ⟨ls,is'⟩ := disk_values hb t z (hs.trans_le hρb)
  obtain ⟨lv,iv⟩ := disk_values hb t z (hv.trans_le hρb)
  rw [ls,lv] at hl
  rw [is',iv] at hi
  obtain ⟨hA,hB⟩ := center t ht hta z
  exact combine_disk ha hh hc (Real.sqrt_nonneg _) (norm_nonneg _) hzq order hA hB hl hi

end Hopf.Ambient.Article
