import Hopf.SlopeFrame
import Hopf.QuarticFactor
import Hopf.TorusBound

/-!
# Four-slope graphs in the ordered angular basis

The half-difference and half-sum of the graph columns give a frame whose two angular
components are the original coordinate vectors on the great-circle torus.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger Slope

/-- Axial velocity of the first angular column. -/
def stepU (m : Vec) (α β γ δ : ℝ) : E :=
  axial m ((β + δ - α - γ) / 2) ((β - δ - γ + α) / 2)

/-- Axial velocity of the second angular column. -/
def stepV (m : Vec) (α β γ δ : ℝ) : E :=
  axial m ((β + δ + α + γ) / 2) ((β - δ + γ - α) / 2)

private theorem angular_columns {z : Anchor} (hz : z ∈ anchors) (α β γ δ s : ℝ) :
    let f := graph z hz (s*α) (s*β) (s*γ) (s*δ)
    torusU z.1 z.2 + s • stepU z.2 α β γ δ = (-1/2 : ℝ) • f.u + (1/2 : ℝ) • f.v ∧
    torusV z.1 z.2 + s • stepV z.2 α β γ δ = (1/2 : ℝ) • f.u + (1/2 : ℝ) • f.v := by
  constructor <;> ext <;>
    simp [graph, dColumn, eColumn, stepU, stepV, torusVector, torusU, torusV, axial, scale3,
      zero3] <;> ring

private theorem combination_tangent (f : Frame ℝ) (a b : ℝ) :
    tangentAt f.p (a • f.u + b • f.v) := by
  change tangentAt f.p (add6 (scale6 a f.u) (scale6 b f.v))
  simp [tangentAt, add6, scale6, dot_add_right, dot_scale_right, f.hu.1, f.hu.2, f.hv.1, f.hv.2]

private theorem angular_independent (f : Frame ℝ) :
    Independent ((-1/2 : ℝ) • f.u + (1/2 : ℝ) • f.v)
      ((1/2 : ℝ) • f.u + (1/2 : ℝ) • f.v) := by
  intro a b hab
  have eqn : (a*(-1/2) + b*(1/2)) • f.u + (a*(1/2) + b*(1/2)) • f.v =
      a • ((-1/2 : ℝ) • f.u + (1/2 : ℝ) • f.v) +
      b • ((1/2 : ℝ) • f.u + (1/2 : ℝ) • f.v) := by
    simp only [add_smul, smul_add, smul_smul]
    ac_rfl
  obtain ⟨hu, hv⟩ := f.independent _ _ (eqn.trans hab)
  constructor <;> linarith only [hu, hv]

/-- At each slope parameter, give the graph plane its ordered angular generators. -/
def angleGraph (z : Anchor) (hz : z ∈ anchors) (α β γ δ s : ℝ) : Frame ℝ where
  p := z.1
  u := torusU z.1 z.2 + s • stepU z.2 α β γ δ
  v := torusV z.1 z.2 + s • stepV z.2 α β γ δ
  hp := hz.1
  hu := by
    rw [(angular_columns hz α β γ δ s).1]
    exact combination_tangent (graph z hz (s*α) (s*β) (s*γ) (s*δ)) _ _
  hv := by
    rw [(angular_columns hz α β γ δ s).2]
    exact combination_tangent (graph z hz (s*α) (s*β) (s*γ) (s*δ)) _ _
  independent := by
    rw [(angular_columns hz α β γ δ s).1, (angular_columns hz α β γ δ s).2]
    exact angular_independent _

theorem angleGraph_curve {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    FrameCurve (angleGraph z hz α β γ δ) := by
  refine ⟨contDiffAt_const, ?_, ?_⟩ <;> dsimp only [angleGraph] <;> fun_prop

theorem angleGraph_zero {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    angleGraph z hz α β γ δ 0 = angularFrame z hz := by
  apply Frame.ext <;> simp [angleGraph, angularFrame, torusFrame]

theorem angleGraph_sec {z : Anchor} (hz : z ∈ anchors) (α β γ δ s t r : ℝ) :
    sec t r (graph z hz (s*α) (s*β) (s*γ) (s*δ)) =
      sec t r (angleGraph z hz α β γ δ s) := by
  let f := graph z hz (s*α) (s*β) (s*γ) (s*δ)
  change sectionValue t r z.1 f.u f.v = sectionValue t r z.1
    (torusU z.1 z.2 + s • stepU z.2 α β γ δ) (torusV z.1 z.2 + s • stepV z.2 α β γ δ)
  rw [(angular_columns hz α β γ δ s).1, (angular_columns hz α β γ δ s).2]
  exact (sectionValue_basis t r hz.1 f.u f.v (-1/2) (1/2) (1/2) (1/2) (by norm_num)).symm

end Hopf.Ambient.Deformation
