import Hopf.RemarkEndpoints
import Hopf.RemarkDisplacement

/-!
# The pointwise inputs from the two auxiliary paths
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

/-- Only the open cosine interval is used from the external calculation.
The window merely specifies the total extension of our transverse disk. -/
def InteriorFormula (K : Path) (A : Axes → ℝ) : Prop :=
  ∃ (b : ℝ) (hb : Window directions b), ∀ z : Axes, |dot z.val.1.1 z.val.1.2| < 1 →
    schur (normal hb K) z = A z

private theorem project_germ {b c : ℝ} (hb : Window directions b)
    (hc : Window directions c) (z : Axes) :
    ∀ᶠ v : Four in 𝓝 0, project hb (z,v) = project hc (z,v) := by
  have hn : ∀ᶠ v : Four in 𝓝 0, ‖v‖ < min b c :=
    continuousAt_id.norm.eventually_lt continuousAt_const
      (by simpa using lt_min hb.size hc.size)
  filter_upwards [hn] with v hv
  have eq := (frame_eq hb (p := (z,v)) (lt_min_iff.mp hv).1).trans
    (frame_eq hc (p := (z,v)) (lt_min_iff.mp hv).2).symm
  exact congrArg plane (Frame.ext (congrArg Prod.fst eq)
    (congrArg (fun q : Columns ↦ q.2.1) eq) (congrArg (fun q : Columns ↦ q.2.2) eq))

theorem schur_window {b c : ℝ} (hb : Window directions b) (hc : Window directions c)
    (K : Path) (z : Axes) : schur (normal hb K) z = schur (normal hc K) z := by
  have hp := project_germ hb hc z
  have ht (v : Four) (hv : project hb (z,v) = project hc (z,v)) :
      (fun t ↦ normal hb K z t v) = fun t ↦ normal hc K z t v :=
    congrArg K hv
  have h₀ : normal hb K z 0 =ᶠ[𝓝 0] normal hc K z 0 :=
    hp.mono fun v e ↦ congrFun (ht v e) 0
  have h₁ : firstTime (normal hb K) z =ᶠ[𝓝 0] firstTime (normal hc K) z :=
    hp.mono fun v e ↦ congrArg (fun f ↦ deriv f 0) (ht v e)
  have h₂ : secondTime (normal hb K) z 0 = secondTime (normal hc K) z 0 :=
    congrArg (fun f ↦ deriv (deriv f) 0 / 2) (ht _ hp.self_of_nhds)
  rw [schur,schur,Tube.coefficient,Tube.coefficient,Tube.hess,Tube.hess,
    (h₀.fderiv (𝕜 := ℝ)).fderiv_eq,h₁.fderiv_eq,h₂]

theorem InteriorFormula.on_window {K : Path} {A : Axes → ℝ} (h : InteriorFormula K A)
    {b : ℝ} (hb : Window directions b) (z : Axes) (hi : |dot z.val.1.1 z.val.1.2| < 1) :
    schur (normal hb K) z = A z := by
  obtain ⟨_,hc,he⟩ := h
  exact (schur_window hb hc K z).trans (he z hi)

/-- Wulle, Proposition 5.8, with the fixed background squared area as divisor. -/
def WulleFormula : Prop :=
  InteriorFormula (fixedArea wulle) fun z ↦
    let C := dot z.val.1.1 z.val.1.2
    wulleWeight C * ‖euclideanVector (axisProjection eA z.val.2)‖^2 +
      wulleWeight (-C) * ‖euclideanVector (axisProjection eB z.val.2)‖^2

/-- Li–Petersen, (4.2) for the direct path (5.1) at ε = 0. -/
def LiPetersenFormula : Prop :=
  InteriorFormula (third direct) fun z ↦ paired directWeight z.val

/-- The angular hypotheses in the application of Li–Petersen's bending estimate. -/
theorem direct_restriction (z : Axes) :
    (∀ s i j, direct s z.val.1 (angularVector z.val i) (angularVector z.val j) =
      angularBase i j + s^2 * directTensor z.val i j) ∧
    (∀ t, directTensor ((advance z.val.2 z.val.1.1 t,advance z.val.2 z.val.1.2 t),z.val.2) =
      directTensor z.val) ∧
    directTensor z.val (1,1) (1,1) = paired directCorrection z.val :=
  ⟨direct_angular z.property,directTensor_along_U z.property,directTensor_UU _⟩

end Hopf.Ambient.Reduction.Auxiliary
