import Hopf.ArticleExpansion
import Hopf.ArticleAbsorb

/-!
# The retained transverse term in the curvature lower bound
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

open Reduction Slope

attribute [local irreducible] familySection sharpValue firstTerm secondTerm

private theorem wedge {t r c : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hc : c ≤ 1)
    (hr : |r| ≤ c*t^4) : |r| ≤ t^4 ∧ |r| ≤ t := by
  have h := hr.trans (mul_le_of_le_one_left (pow_pos ht 4).le hc)
  exact ⟨h,h.trans (pow_le_of_le_one ht.le ht₁ (by decide))⟩

/-- Equation (6.7) on the same normal disk as the profile. The first inequality
retains the three errors separately, the second combines them on the signed wedge. -/
theorem recentered_lower {b R δ C : ℝ} {hb : Reduction.Window directions b}
    {s : Reduction.Motion} (law : ProfileLaw hb R δ C s) :
    ∃ ε ρ c a K : ℝ, 0 < ε ∧ 0 < ρ ∧ ρ ≤ R ∧ 0 < c ∧ 0 < a ∧ 0 < K ∧
      ∀ t r : ℝ, 0 < t → t < ε → |r| ≤ c*t^4 →
      ∀ z : Axes, tilt z < ρ → ∀ v : Four, ‖v‖ < ρ →
        let P := project hb (z,v)
        let cost := ‖v-s z t‖^2 + t^4 * tilt z ^ 2
        a*cost + (16/9)*r^2*t^3 - K*(r^2*t^4 + r^4/t^4 + |r|^3) ≤ sharpValue t P r ∧
        a*cost + (16/9-3*K*t)*r^2*t^3 ≤ sharpValue t P r := by
  obtain ⟨A,d,ρ,hA,hd,hρ,hR,coeff⟩ := recentered_bounds law
  obtain ⟨B,e,hB,he,error⟩ := sharp_expansion
  let a := min R (4/63)
  have ha : 0 < a := lt_min law.disk.size (by norm_num)
  obtain ⟨c,K,hc,hc₁,hK,bound⟩ :=
    absorb_recentered ha (hA.trans_le (le_max_left A B))
  let ε := min (min d e) (min δ 1)
  refine ⟨ε,ρ,c,a/4,K,lt_min (lt_min hd he) (lt_min law.time one_pos),
    hρ,hR,hc,by positivity,hK,?_⟩
  intro t r ht hε hr z hz v hv
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hε
  obtain ⟨htd,hte⟩ := lt_min_iff.mp h₁
  obtain ⟨htδ,ht₁⟩ := lt_min_iff.mp h₂
  obtain ⟨hs,hrt⟩ := wedge ht ht₁.le hc₁ hr
  let P := project hb (z,v)
  let w := ‖v-s z t‖
  have hw : 0 ≤ w := norm_nonneg _
  have hz₀ : 0 ≤ tilt z := Real.sqrt_nonneg _
  have hb₀ : a*(w^2 + t^4*tilt z ^ 2) ≤ 2*familySection t 0 P := by
    rw [tilt_sq]
    exact law.lower ((abs_of_pos ht).trans_le htδ.le) z (hv.trans_le hR)
  obtain ⟨hl,hi⟩ := coeff t ht htd z hz v hv
  have hE := error t r ((abs_of_pos ht).trans_lt hte) (hrt.trans_lt hte) P
  have low := bound t r _ _ _ _ w (tilt z) ht ht₁.le hr hw hz₀ hb₀
    (hl.trans (mul_le_mul_of_nonneg_right (le_max_left A B) (by positivity)))
    (hi.trans (mul_le_mul_of_nonneg_right (le_max_left A B) (by positivity)))
    (hE.trans (mul_le_mul_of_nonneg_right (le_max_right A B) (by positivity)))
  refine ⟨low,?_⟩
  change a/4 * (w^2 + t^4*tilt z ^ 2) + (16/9-3*K*t)*r^2*t^3 ≤ sharpValue t P r
  linarith only [low,mul_le_mul_of_nonneg_left (recentered_error_le ht hs) hK.le]

end Hopf.Ambient.Article
