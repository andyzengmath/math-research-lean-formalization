import Hopf.Moving

/-!
# Gauss identity for a presentation by lifted fields

A constant multiple of the moving pairing represents each component of the metric
up to a chart-independent term. Paired torsion and the tangential metric identity
give the orthogonal splitting used in the curvature formula.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient.Cheeger.Parametric

local instance : NormedAddCommGroup MetricDerivative := inferInstance
local instance : NormedSpace ℝ MetricDerivative := inferInstance

structure Presentation (H : E → Form) (Y : E → E → Total) (k : ℝ) : Prop where
  nonzero : k ≠ 0
  smooth : ContDiff ℝ ∞ H
  symm : ∀ z, Symmetric (H z)
  inv : (H 0).IsInvertible
  fields : ∀ u, ContDiff ℝ ∞ (Y u)
  metric : ∀ v w, ∃ c : ℝ, ∀ z, H z v w = k * pair (Y v z) (Y w z) + c
  torsion : ∀ u v w z, pair (second Y u v z) (Y w z) = pair (second Y v u z) (Y w z)
  tangential : ∀ u v w, H 0 (gamma H 0 u v) w = k * pair (Y (gamma H 0 u v) 0) (Y w 0)

def remainder (H : E → Form) (Y : E → E → Total) (u v : E) : Total :=
  second Y u v 0 - Y (gamma H 0 u v) 0

def commutator (Y : E → E → Total) (u v : E) : Total :=
  D (omega Y u) (second Y v v) u 0 - D (omega Y v) (second Y u v) v 0

namespace Presentation

variable {H : E → Form} {Y : E → E → Total} {k : ℝ}

private theorem weighted_derivative {X W : E → Total} {z : E}
    (hx : ContDiffAt ℝ ∞ X z) (hw : ContDiffAt ℝ ∞ W z) (a : E → Vec) (u : E)
    (f : E → ℝ) (c : ℝ) (hf : ∀ y, f y = k * pair (X y) (W y) + c) :
    fderiv ℝ f z u = k * (pair (D a X u z) (W z) + pair (X z) (D a W u z)) := by
  have hp : ContDiffAt ℝ ∞ (fun y ↦ pair (X y) (W y)) z :=
    ((smooth_dot hx.fst.fst hw.fst.fst).add (smooth_dot hx.fst.snd hw.fst.snd)).add
      (contDiffAt_const.mul (smooth_dot hx.snd hw.snd))
  have hd := ((hp.differentiableAt (by simp)).hasFDerivAt.const_mul k).add_const c
  rw [funext hf, hd.fderiv, ← pair_derivative hx hw a]
  simp

private theorem first_metric (h : Presentation H Y k) (z a v w : E) :
    fderiv ℝ H z a v w =
      k * (pair (second Y a v z) (Y w z) + pair (second Y a w z) (Y v z)) := by
  obtain ⟨c, hc⟩ := h.metric v w
  rw [← form_derivative (h.smooth.differentiable (by simp) z), pair_symm (second Y a w z)]
  exact weighted_derivative (h.fields v).contDiffAt (h.fields w).contDiffAt (omega Y a) a _ c hc

theorem lower (h : Presentation H Y k) (z u v w : E) :
    Ambient.lower (fderiv ℝ H z) u v w = k * pair (second Y u v z) (Y w z) := by
  rw [lower_apply, first_metric h, first_metric h, first_metric h,
    h.torsion v u w z, h.torsion w u v z, h.torsion w v u z]
  ring

private theorem lower_d (h : Presentation H Y k) (z a u v w : E) :
    Ambient.lower (fderiv ℝ (fderiv ℝ H) z a) u v w =
      k * (pair (D (omega Y a) (second Y u v) a z) (Y w z) +
        pair (second Y u v z) (second Y a w z)) := by
  have hb : ContDiffAt ℝ ∞ (second Y u v) z :=
    D_smooth (h.fields u).contDiffAt.snd (h.fields v).contDiffAt u
  rw [← fderiv_lower h.smooth.contDiffAt]
  exact weighted_derivative hb (h.fields w).contDiffAt (omega Y a) a _ 0
    (fun y ↦ (h.lower y u v w).trans (add_zero _).symm)

theorem symmetry (h : Presentation H Y k) (u v : E) :
    gamma H 0 u v = gamma H 0 v u :=
  christoffel_symm _ (derivative_symm (h.smooth.differentiable (by simp) 0) h.symm) u v

theorem orthogonal (h : Presentation H Y k) (u v w : E) :
    pair (remainder H Y u v) (Y w 0) = 0 := by
  rw [remainder, pair_sub, sub_eq_zero]
  apply mul_left_cancel₀ h.nonzero
  calc
    _ = Ambient.lower (fderiv ℝ H 0) u v w := (h.lower 0 u v w).symm
    _ = H 0 (gamma H 0 u v) w := by rw [gamma, christoffel_lower h.inv]
    _ = _ := h.tangential u v w

private theorem split_pair (h : Presentation H Y k) (u v a b : E) :
    k * pair (second Y u v 0) (second Y a b 0) =
      k * pair (remainder H Y u v) (remainder H Y a b) + H 0 (gamma H 0 u v) (gamma H 0 a b) := by
  have split (x y : E) : second Y x y 0 = remainder H Y x y + Y (gamma H 0 x y) 0 :=
    (sub_add_cancel _ _).symm
  rw [h.tangential, split u v, split a b, pair_add, pair_add_right, pair_add_right,
    h.orthogonal, pair_symm (Y _ _) (remainder H Y a b), h.orthogonal]
  ring

private theorem lower_difference (h : ContDiff ℝ ∞ H) (u v : E) :
    let F := fderiv ℝ (fderiv ℝ H) 0
    (F u v v u + F v u u v - F u u v v - F v v u u)/2 =
      Ambient.lower (F u) v v u - Ambient.lower (F v) u v u := by
  have hs := (h.contDiffAt (x := 0)).isSymmSndFDerivAt (by simp) u v
  simp only [lower_apply, hs]
  ring

theorem gauss (h : Presentation H Y k) (u v : E) :
    curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0) u v =
      k * (pair (commutator Y u v) (Y u 0) +
        pair (remainder H Y v v) (remainder H Y u u) -
        pair (remainder H Y u v) (remainder H Y v u)) := by
  let F := fderiv ℝ (fderiv ℝ H) 0
  change (F u v v u + F v u u v - F u u v v - F v v u u)/2 +
    H 0 (gamma H 0 u v) (gamma H 0 u v) - H 0 (gamma H 0 u u) (gamma H 0 v v) = _
  rw [lower_difference h.smooth, h.lower_d, h.lower_d, commutator, pair_sub]
  have h₁ := split_pair h v v u u
  have h₂ := split_pair h u v v u
  rw [h.symm 0 (gamma H 0 v v)] at h₁
  rw [h.symmetry v u] at h₂
  linear_combination h₁ - h₂

end Presentation

end Hopf.Ambient.Cheeger.Parametric
