import Hopf.CoeffBackEnergy
import Hopf.CoeffBlock

/-! Exact numerator and the initial Gram determinant along the slope ray. -/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Reduction.Auxiliary
open Cheeger Deformation Slope
open Cheeger.Parametric

namespace CoeffBack

def block (c h a : ℝ) : ℝ := 2*h^2 + 2/9*(1-c)*a^2 + 6*(1-c)/(2+c)*(h+a/3)^2

private theorem block_formula {c : ℝ} (lo : -1 ≤ c) (hi : c ≤ 1) (α β : ℝ) :
    let A := α/(2-c)
    let B := β/(2+c)
    3/2 * block c (A/3+B) A = slopeQuad (-c) (-α) β := by
  have hp : 2+c ≠ 0 := by linarith
  have hm : 2-c ≠ 0 := by linarith
  simp only [block, slopeQuad, sub_neg_eq_add, ← sub_eq_add_neg]
  field_simp [hp, hm]
  ring

def residue (c s α β γ δ : ℝ) : ℝ :=
  2*(α/(2-c)*(β/(2+c))-γ/(2+c)*(δ/(2-c)))*s

theorem graph_num {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    let c := dot z.1.1 z.1.2
    let s := dot z.2 (cross z.1.1 z.1.2)
    3/2 * curvatureNum 1 z.1 (dColumn z α γ) (eColumn z β δ) =
      slopeQuad c (-γ) δ + slopeQuad (-c) (-α) β + 3/4*(residue c s α β γ δ)^2 := by
  let c := dot z.1.1 z.1.2
  let A := α/(2-c)
  let B := β/(2+c)
  let G := γ/(2+c)
  let H := δ/(2-c)
  let s := dot z.2 (cross z.1.1 z.1.2)
  let r := residue c s α β γ δ
  let x := graph z hz α β γ δ
  obtain ⟨hu,hv⟩ := graph_primal hz α β γ δ
  obtain ⟨hx,hy,hr⟩ := graph_areas (x := x) hz rfl A B G H hu hv
  have he := channel_energy hz (x := x) rfl _ _ _ _ _ hx hy hr
  change curvatureNum 1 z.1 (dColumn z α γ) (eColumn z β δ) =
    block c (A/3+B) A + block (-c) (G/3+H) G + r^2/2 at he
  obtain ⟨lo,hi⟩ := bounds hz
  have low : -1 ≤ -c := by dsimp only [c]; linarith
  have high : -c ≤ 1 := by dsimp only [c]; linarith
  have h₁ := block_formula lo hi α β
  have h₂ := block_formula low high γ δ
  simp only [sub_neg_eq_add, ← sub_eq_add_neg, neg_neg] at h₂
  change 3/2 * block c (A/3+B) A = slopeQuad (-c) (-α) β at h₁
  change 3/2 * block (-c) (G/3+H) G = slopeQuad c (-γ) δ at h₂
  change 3/2 * curvatureNum 1 z.1 (dColumn z α γ) (eColumn z β δ) =
    slopeQuad c (-γ) δ + slopeQuad (-c) (-α) β + 3/4*r^2
  rw [he, ← h₁, ← h₂]
  ring

def rayGram (z : Axes) (v : Four) (t : ℝ) : ℝ :=
  areaSq (centered 1 z.val.1 0) (slopeRay z v t).u (slopeRay z v t).v

theorem rayGram_zero (z : Axes) (v : Four) : rayGram z v 0 = 4/3 := by
  let x := center z.val z.property
  have hu : x.u = torusVector z.val.1 z.val.2 (-1) 1 := by
    simp [x, center, graph, dColumn, axial]
  have hv : x.v = torusVector z.val.1 z.val.2 1 1 := by
    simp [x, center, graph, eColumn, axial]
  unfold rayGram
  rw [slopeRay_zero]
  change areaSq (centered 1 x.p 0) x.u x.v = _
  rw [areaSq, centered_at 1 x.hu x.hu, centered_at 1 x.hv x.hv, centered_at 1 x.hu x.hv]
  change metric 1 z.val.1 x.u x.u * metric 1 z.val.1 x.v x.v - (metric 1 z.val.1 x.u x.v)^2
    = 4/3
  rw [hu, hv]
  norm_num [metric_torusVector (by norm_num : 0 ≤ (1:ℝ)) z.property.1
    z.property.2.1 z.property.2.2]

theorem rayGram_smooth (z : Axes) (v : Four) : ContDiffAt ℝ 2 (rayGram z v) 0 := by
  obtain ⟨_,hu,hv⟩ := slopeRay_curve z v
  unfold rayGram areaSq
  apply ContDiffAt.of_le (n := ∞) _ (by simp)
  fun_prop

end CoeffBack
end Hopf.Ambient.Reduction.Auxiliary
