import Hopf.CoeffRay

/-!
# Changing the sectional-curvature divisor along a slope ray
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope Surface
open Cheeger.Parametric

private theorem ray_pair_smooth {K : Path} {b : ℝ} (h : Smooth K b) (hb : 0 < b)
    (z : Axes) (v : Four) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ K (plane (slopeRay z v p.1)) p.2) (0,0) := by
  let x := slopeRay z v
  obtain ⟨G,hG,he⟩ := h (x 0) 0 (by simpa using hb)
  have hx := (columns_smooth_iff x).mpr (slopeRay_curve z v)
  have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ (columns (x p.1),p.2)) (0,0) :=
    (hx.comp (0,0) (f := Prod.fst) contDiffAt_fst).prodMk contDiffAt_snd
  apply (hG.comp (0,0) hc).congr_of_eventuallyEq
  exact Eventually.of_forall fun p ↦ (he (x p.1) p.2).symm

private theorem pair_deriv {f g : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f a 0)
    (hg : HasDerivAt g b 0) : HasDerivAt (fun t ↦ (f t,g t)) (a,b) 0 := by
  simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

private theorem deriv_diagonal {F : ℝ × ℝ → ℝ} (h : DifferentiableAt ℝ F (0,0)) :
    deriv (fun t ↦ F (t,t)) 0 =
      deriv (fun t ↦ F (t,0)) 0 + deriv (fun t ↦ F (0,t)) 0 := by
  have hi := hasDerivAt_id (0 : ℝ)
  have h0 := hasDerivAt_const (0 : ℝ) (0 : ℝ)
  change deriv (F ∘ fun t ↦ (t,t)) 0 =
    deriv (F ∘ fun t ↦ (t,0)) 0 + deriv (F ∘ fun t ↦ (0,t)) 0
  rw [(h.hasFDerivAt.comp_hasDerivAt (f := fun t ↦ (t,t)) 0 (pair_deriv hi hi)).deriv,
    (h.hasFDerivAt.comp_hasDerivAt (f := fun t ↦ (t,0)) 0 (pair_deriv hi h0)).deriv,
    (h.hasFDerivAt.comp_hasDerivAt (f := fun t ↦ (0,t)) 0 (pair_deriv h0 hi)).deriv,← map_add]
  simp

/-- The initial-area normalization preserves the quadratic coefficient on every joint ray. -/
theorem TorusPath.ray_fixed {g : Field} (h : TorusPath g) (z : Axes) (v : Four) :
    rayCoeff (fixedArea g) z v = rayCoeff (secOf g) z v := by
  obtain ⟨b,hb,hv⟩ := h.regular.radius
  let P (t : ℝ) := plane (slopeRay z v t)
  let F (p : ℝ × ℝ) := secOf g (P p.1) p.2
  let A (t : ℝ) := areaRatio g (P t) t
  let K (t : ℝ) := F (t,t)
  have hF : ContDiffAt ℝ ∞ F (0,0) :=
    ray_pair_smooth (h.regular.smooth_sec hv) hb.size z v
  have hd : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (t,t)) 0 := contDiffAt_id.prodMk contDiffAt_id
  have hK : ContDiffAt ℝ 2 K 0 := (hF.comp 0 (f := fun t ↦ (t,t)) hd).of_le (by simp)
  have hA : ContDiffAt ℝ 2 A 0 :=
    ((ray_pair_smooth (h.regular.smooth_scale b) hb.size z v).comp 0
      (f := fun t ↦ (t,t)) hd).of_le (by simp)
  have hP : P 0 = anchorPlane z := congrArg plane (slopeRay_zero z v)
  have hf := h.first_sec hv hb.size z
  rw [← hP] at hf
  have hz : K 0 = 0 := hf.1
  have hm : IsLocalMin (fun t ↦ F (t,0)) 0 := by
    apply Eventually.of_forall
    intro t
    change K 0 ≤ secOf g (P t) 0
    rw [hz,h.regular.initial_sec]
    exact plane_nonneg zero_lt_one (P t)
  have hk : deriv K 0 = 0 := by
    change deriv (fun t ↦ F (t,t)) 0 = 0
    rw [deriv_diagonal (hF.differentiableAt (by simp)),
      hm.deriv_eq_zero,hf.2.deriv,add_zero]
  have ha : A 0 = 1 := h.regular.initial_scale _
  have he := iteratedDeriv_fun_mul hA hK
  simp [Finset.sum_range_succ,Nat.choose,hz,hk,ha] at he
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at he
  exact congrArg (· / 2) he

/-- Dividing sectional curvature by three divides its quadratic coefficient by three. -/
theorem ray_third (g : Field) (z : Axes) (v : Four) :
    rayCoeff (third g) z v = rayCoeff (secOf g) z v / 3 := by
  let K (t : ℝ) := secOf g (plane (slopeRay z v t)) t
  have eq : deriv (fun t ↦ K t / 3) = fun t ↦ deriv K t / 3 :=
    funext fun _ ↦ deriv_div_const 3
  change deriv (deriv (fun t ↦ K t / 3)) 0 / 2 = deriv (deriv K) 0 / 2 / 3
  rw [eq,deriv_div_const]
  ring

end Hopf.Ambient.Reduction.Auxiliary
