import Hopf.ProfileHessian
import Hopf.ProfileConclusion
import Hopf.ProfileSmoothValue

/-!
# Hessian at the zero planes in the six normal coordinates
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Tube
open Cheeger.Parametric hiding curvature curvature_continuous

theorem sixSquares_line (u v a : ℝ) (w : Parameters) :
    sixSquares (((u,v,0,0),0) + a • w) = a^2 * sixSquares w := by
  simp [sixSquares]
  ring

theorem six_hessian {f : Parameters → ℝ} {k u v : ℝ} (hk : 0 < k)
    (hf : ContDiffAt ℝ ∞ f ((u,v,0,0),0)) (hn : ∀ x, 0 ≤ f x)
    (hg : ∀ᶠ q in 𝓝 ((u,v,0,0),(0 : Four)), k * sixSquares q ≤ f q ∧
      (f q = 0 ↔ q.1.2.2 = 0 ∧ q.2 = 0)) (w : Parameters) :
    let H := hess f ((u,v,0,0),0)
    2*k * sixSquares w ≤ H w w ∧ (H w = 0 ↔ w.1.2.2 = 0 ∧ w.2 = 0) := by
  let x : Parameters := ((u,v,0,0),0)
  let line (a : ℝ) := x + a • w
  have hl : Tendsto line (𝓝 0) (𝓝 x) := by
    have hc : Continuous line := by unfold line; fun_prop
    simpa [line] using hc.tendsto (0 : ℝ)
  have h₀ : f x = 0 := hg.self_of_nhds.2.mpr ⟨rfl,rfl⟩
  have hm : IsLocalMin f x := Eventually.of_forall fun y ↦ h₀.trans_le (hn y)
  have hline : ∀ᶠ a : ℝ in 𝓝 0, (k * sixSquares w) * a^2 ≤ f (line a) := by
    filter_upwards [hl.eventually hg] with a ha
    refine le_trans (le_of_eq ?_) ha.1
    rw [show sixSquares (line a) = _ from sixSquares_line u v a w]
    ring
  have hb := line_lower hf hm h₀ w (k * sixSquares w) hline
  rw [← mul_assoc] at hb
  refine ⟨hb,?_,?_⟩
  · intro hz
    change hess f x w = 0 at hz
    rw [hz] at hb
    change 2*k * sixSquares w ≤ 0 at hb
    have hs : 0 ≤ sixSquares w := by unfold sixSquares; positivity
    exact (sixSquares_zero w).mp
      (le_antisymm (nonpos_of_mul_nonpos_right hb (by positivity)) hs)
  · rintro ⟨hη,hw⟩
    apply line_kernel hf
    filter_upwards [hl.eventually hg] with a ha
    have he : f (line a) = 0 := ha.2.mpr (by simp [line,x,hη,hw])
    exact Eventually.of_forall fun y ↦ he.trans_le (hn y)

attribute [local irreducible] curvature

/-- The reduced estimate gives the two tangent directions and all six transverse
directions of the curvature Hessian, in smooth coordinates of the plane bundle. -/
theorem ProfileLaw.hessian {b r δ C t : ℝ} {hb : Window directions b} {s : Motion}
    (h : ProfileLaw hb r δ C s) (ht : |t| ≤ δ) (hne : t ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ P : Plane, Equatorial P →
      ∃ (u v : ℝ) (f : Parameters → Plane) (l : Probe) (R : Columns → Parameters),
        let a : Parameters := ((u,v,0,0),0)
        let G := fun q ↦ curvature (f q) t
        f a = P ∧ Recovered f a l R ∧ ContDiffAt ℝ ∞ G a ∧ fderiv ℝ G a = 0 ∧
        ∀ w : Parameters, 2*k * sixSquares w ≤ hess G a w w ∧
          (hess G a w = 0 ↔ w.1.2.2 = 0 ∧ w.2 = 0) := by
  obtain ⟨k,hk,ha⟩ := h.six_normal ht hne
  refine ⟨k,hk,fun P hp ↦ ?_⟩
  obtain ⟨u,v,f,l,R,hf,hr,hg⟩ := ha P hp
  let G (q : Parameters) := curvature (f q) t
  let a : Parameters := ((u,v,0,0),0)
  have hs : ContDiffAt ℝ ∞ G a := hr.curvature_smooth (h.bounds _ ht).metric
  have hn (q) : 0 ≤ G q := (h.global ht hne _).1
  have hz : G a = 0 := (h.global ht hne _).2.mpr (hf.symm ▸ hp)
  have hm : IsLocalMin G a := Eventually.of_forall fun q ↦ hz.trans_le (hn q)
  refine ⟨u,v,f,l,R,hf,hr,hs,hm.fderiv_eq_zero,six_hessian hk hs hn ?_⟩
  filter_upwards [hg] with q hq
  exact ⟨hq.1,(h.global ht hne _).2.trans hq.2⟩

end Hopf.Ambient.Reduction
