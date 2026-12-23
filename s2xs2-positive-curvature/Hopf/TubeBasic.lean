import Hopf.Analysis

/-!
# Fiber derivatives in tubular coordinates
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

variable {P V Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

abbrev Dual (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ

abbrev Form (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] Dual V

def SmoothNear (f : V → Y) (x : V) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

def hess (f : V → ℝ) (w : V) : Form V := fderiv ℝ (fderiv ℝ f) w

def PosHess (f : V → ℝ) (w : V) : Prop :=
  ∀ v : V, v ≠ 0 → 0 < hess f w v v

def StrongBall (r b : ℝ) (f : V → ℝ) : Prop :=
  ∀ w : V, ‖w‖ < r → ContDiffAt ℝ ∞ f w ∧ ∀ v : V, 2 * b * ‖v‖ ^ 2 ≤ hess f w v v

def RootIn (r : ℝ) (f : V → ℝ) (w : V) : Prop :=
  ‖w‖ < r ∧ fderiv ℝ f w = 0

def gradient (f : P × V → ℝ) (q : P × V) : Dual V :=
  fderiv ℝ (fun w ↦ f (q.1, w)) q.2

def fiberHessian (f : P × V → ℝ) (q : P × V) : Form V :=
  hess (fun w ↦ f (q.1, w)) q.2

end Hopf.Tube
