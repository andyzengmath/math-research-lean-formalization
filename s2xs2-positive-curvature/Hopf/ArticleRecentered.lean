import Hopf.ArticleNear
import Hopf.ArticleExterior
import Hopf.ArticleRange

/-!
# Comparison on and off the recentered tube
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

attribute [local irreducible] familySection planeShear sec

private theorem exterior_dominates {b k t r : ℝ} (hk : 0 < k) (ht : 0 < t)
    (ht₁ : t ≤ 1) (hb : t < b/4) (hr : |r| ≤ t^4) :
    (16/9-k*t)*r^2*t^3 ≤ b*t^4/2 := by
  have sqr : r^2 ≤ (t^4)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hr 2
  calc
    _ ≤ (16/9)*r^2*t^3 := by gcongr; exact sub_le_self _ (by positivity)
    _ ≤ (16/9)*(t^4)^2*t^3 := by gcongr
    _ = (16/9)*t^7*t^4 := by ring
    _ ≤ (16/9)*t*t^4 := by
      gcongr
      exact pow_le_of_le_one ht.le ht₁ (by decide)
    _ ≤ _ := by
      linarith only [mul_lt_mul_of_pos_right hb (pow_pos ht 4),pow_pos ht 5]

/-- Proposition 3.1 and the coefficient estimates give a global lower bound
on the original planes, using the bijection of the unoriented plane bundle. -/
theorem recentered_global :
    ∃ ε c k : ℝ, 0 < ε ∧ 0 < c ∧ 0 < k ∧
      ∀ t r : ℝ, 0 < t → t < ε → |r| ≤ c*t^4 →
        Admissible t 0 ∧ Admissible t r ∧ 0 < 8/9-k*t ∧
        ∀ P : Plane, (8/9-k*t)*r^2*t^3 ≤ familySection t r P := by
  obtain ⟨_,_,_,_,_,_,_,law,_⟩ := Reduction.proposition31
  obtain ⟨U,d,c,k,hU,hQ,hd,hc,hk,inside⟩ := tube_lower law
  obtain ⟨b,e,a,hb,he,ha,outside⟩ := exterior_gap hU hQ
  obtain ⟨δ,hδ,adm⟩ := admissible_box
  let ε := min (min (min d e) (min δ 1)) (min (b/4) (1/k))
  have hε : 0 < ε :=
    lt_min (lt_min (lt_min hd he) (lt_min hδ one_pos)) (lt_min (by positivity) (by positivity))
  refine ⟨ε,min (min c a) 1,k/2,hε,lt_min (lt_min hc ha) one_pos,half_pos hk,?_⟩
  intro t r ht htε hr
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp htε
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₁
  obtain ⟨htd,hte⟩ := lt_min_iff.mp h₃
  obtain ⟨htδ,ht₁⟩ := lt_min_iff.mp h₄
  obtain ⟨htb,htk⟩ := lt_min_iff.mp h₂
  have ht₄ := (pow_pos ht 4).le
  have hr₀ : |r| ≤ t^4 := hr.trans (mul_le_of_le_one_left ht₄ (min_le_right _ _))
  have hrt := hr₀.trans (pow_le_of_le_one ht.le ht₁.le (by decide))
  have hp : 0 < 8/9-k/2*t := by
    linarith only [(lt_div_iff₀ hk).mp htk]
  have hs := (abs_of_pos ht).trans_lt htδ
  refine ⟨adm _ _ hs (by simpa using hδ),adm _ _ hs (hrt.trans_lt htδ),hp,?_⟩
  intro P
  obtain ⟨Q,rfl⟩ := (planeShearEquiv r (hrt.trans_lt ht₁)).surjective P
  have hsmall := hr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht₄)
  have bound : (16/9-k*t)*r^2*t^3 ≤ sharpValue t Q r := by
    by_cases h : Q ∈ U
    · exact inside t r ht htd
        (hsmall.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht₄)) Q h
    exact (exterior_dominates hk ht ht₁.le htb hr₀).trans
      (outside t r ht hte (hsmall.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht₄)) Q h).2
  change (16/9-k*t)*r^2*t^3 ≤ 2 * familySection t r (planeShear r Q) at bound
  change (8/9-k/2*t)*r^2*t^3 ≤ familySection t r (planeShear r Q)
  linarith only [bound]

end Hopf.Ambient.Article
