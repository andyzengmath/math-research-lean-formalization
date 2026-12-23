import Hopf.FrameRebase
import Hopf.JetCriterion

/-!
# Tests on the two angular generators alone

Changes of generators transport each of the two velocity tests
by means of actual curves. Hence the shear hypotheses can all be
evaluated at time zero on a single frame at each equatorial point.
-/

noncomputable section
open Filter
open scoped Topology
namespace Hopf.Ambient.Deformation
open Cheeger

attribute [local irreducible] heightSq linearValue quadraticValue sheared shearSlope

theorem SamePlane.quadratic_eq {x y : Frame ℝ} (h : SamePlane x y) (t : ℝ) :
    quadraticValue t (columns x) = quadraticValue t (columns y) := by
  unfold quadraticValue
  rw [funext (h.sheared_eq t)]

/-- The finite derivative conditions are invariant under every invertible change of basis. -/
theorem shearJets_rebase {y z : Frame ℝ} (hy : heightSq (columns y) = 0)
    (hz : heightSq (columns z) = 0) (h : SamePlane y z) (jets : ShearJets y) :
    ShearJets z := by
  refine ⟨?_,?_,?_⟩
  · intro r
    obtain ⟨x,hx,ex,v⟩ := mem_frameSpace.mp (lift_in_frame hz r)
    obtain ⟨u,hu,eu,k⟩ := rebase_curve hx (z := y) (by rwa [ex])
    have e := slope_rebase hx hu k
    rw [ex,eu,v] at e
    have w : frameSpeed u ∈ frameSpace y := mem_frameSpace.mpr ⟨u,hu,eu,rfl⟩
    intro n hn
    rw [e.iteratedDeriv_eq n]
    exact frame_jets hy jets w n hn
  · intro r hr
    obtain ⟨x,hx,ex,v,hf⟩ := (mem_torusSpace (equatorial_torus hz) (liftHeights r)).mp hr
    obtain ⟨u,hu,eu,k⟩ := rebase_curve hx (z := y) (by rwa [ex])
    have e := slope_rebase hx hu k
    rw [ex,eu,v] at e
    have w : frameSpeed u ∈ torusSpace y := (mem_torusSpace (equatorial_torus hy) _).mpr
      ⟨u,hu,eu,rfl,fun s ↦ (k s).onTorus (hf s)⟩
    intro n hn
    rw [e.iteratedDeriv_eq n]
    exact torus_jets hy jets w n hn
  · simpa only [h.quadratic_eq] using jets.2.2

theorem angular_height (p : E) (hp : unitSphereProduct p) (hs : zs p = 0) (ht : zt p = 0) :
    heightSq (columns (equatorFrame p hp hs ht)) = 0 := by
  rw [heightSq_zero]
  exact ⟨⟨hs,ht⟩, (mirror_fixed_iff _).mp (mirror_Eu p), (mirror_fixed_iff _).mp (mirror_Ev p)⟩

def AngularJets : Prop :=
  ∀ p : E, ∀ hp : unitSphereProduct p, ∀ hs : zs p = 0, ∀ ht : zt p = 0,
    ShearJets (equatorFrame p hp hs ht)

theorem angular_jets_iff : AngularJets ↔ EquatorialJets := by
  constructor
  · intro j z hz
    obtain ⟨p,u,v⟩ := (heightSq_zero _).mp hz
    have hc : dot (eC : Vec) eC = 1 := by norm_num [dot, eC]
    obtain ⟨a,b,c,d,h,k,ne⟩ := angular_basis (x := z) hc p u v
    have same : SamePlane z (equatorFrame z.p z.hp p.1 p.2) :=
      ⟨rfl,a,b,c,d,ne,h,k⟩
    exact shearJets_rebase (angular_height _ _ _ _) hz same.symm (j _ _ _ _)
  · exact fun j p hp hs ht ↦ j _ (angular_height p hp hs ht)

/-- At the fixed comparison point the residual of the quadratic coefficient
vanishes to every order. -/
theorem axis_quadratic_jet (n : ℕ) :
    jetZero n (fun t ↦ quadraticValue t (columns axisFrame) - 16*t^3) := by
  obtain ⟨d,hd,A⟩ := admissible_box
  have e : (fun t ↦ quadraticValue t (columns axisFrame) - 16*t^3) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with t h
    unfold quadraticValue
    exact sub_eq_zero.mpr (axis_coefficients
      (A t 0 (by simpa [Metric.mem_ball] using h) (by rwa [abs_zero]))).2
  intro k _
  rw [e.iteratedDeriv_eq k]
  simp

/-- Theorem I conditional only on pointwise derivatives on the angular frames. -/
theorem theoremI_of_angular_jets (h : AngularJets) : CurvatureConclusion :=
  theoremI_of_equatorial_jets (angular_jets_iff.mp h)

end Hopf.Ambient.Deformation
