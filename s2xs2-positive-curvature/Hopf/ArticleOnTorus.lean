import Hopf.ArticleExpansion

/-!
# The upper estimate at every point of the equatorial torus
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

open Reduction Slope

attribute [local irreducible] sharpValue firstTerm secondTerm familySection

theorem equatorial_terms :
    ∃ A ε : ℝ, 0 < A ∧ 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
      ∀ P, Equatorial P → familySection t 0 P = 0 ∧ firstTerm t P = 0 ∧
        |secondTerm t P - (16/9)*t^3| ≤ A*t^4 := by
  obtain ⟨_,_,hb,_,δ,_,_,law,_⟩ := proposition31
  obtain ⟨A,d,ρ,hA,hd,hρ,hr,coeff⟩ := recentered_bounds law
  refine ⟨A,min d δ,hA,lt_min hd law.time,?_⟩
  intro t ht he P hp
  obtain ⟨hd',hδ⟩ := lt_min_iff.mp he
  have h₀ := (abs_of_pos ht).trans_le hδ.le
  obtain ⟨z,rfl,hz⟩ := north_axis hp
  have hz₀ : tiltSq z.val = 0 := by norm_num [tiltSq,hz,eC,eA,eB,dot]
  have hq : tilt z = 0 := by simp [tilt,hz₀]
  have hs := (centered_minimum law.section_min (law.inside h₀) hz₀).1
  have hdisk : ‖(0 : Four)‖ < ρ := by simpa using hρ
  have hm := (law.zero h₀ ht.ne' z (hdisk.trans_le hr)).2
  rw [project_zero] at hm
  have hx := hm.mpr hp
  have h := coeff t ht hd' z (by rwa [hq]) 0 hdisk
  refine ⟨(mul_eq_zero.mp hx).resolve_left two_ne_zero,?_⟩
  simpa [hs,hq,project_zero] using h

/-- The comparison may be made at any equatorial plane before applying the shear. -/
theorem equatorial_upper :
    ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ t r, 0 < t → t < ε → |r| ≤ t^4 →
      ∀ P, Equatorial P → |sharpValue t P r - (16/9)*r^2*t^3| ≤ K*r^2*t^4 := by
  obtain ⟨A,d,hA,hd,term⟩ := equatorial_terms
  obtain ⟨B,e,hB,he,error⟩ := sharp_expansion
  refine ⟨A+B,min d (min e 1),add_pos hA hB,lt_min hd (lt_min he one_pos),?_⟩
  intro t r ht ht' hr P hp
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht'
  obtain ⟨hte,ht₁⟩ := lt_min_iff.mp h₂
  have hrt := hr.trans (pow_le_of_le_one ht.le ht₁.le (by decide))
  have E := error t r ((abs_of_pos ht).trans_lt hte) (hrt.trans_lt hte) P
  obtain ⟨h₀,hl,hi⟩ := term t ht h₁ P hp
  rw [h₀,hl,mul_zero,mul_zero,zero_add,zero_add,abs_le] at E
  have cost : B*|r|^3 ≤ B*r^2*t^4 := by
    rw [pow_succ, sq_abs,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  obtain ⟨lo,up⟩ := abs_le.mp hi
  rw [abs_le]
  constructor <;> linarith only [E,cost,mul_le_mul_of_nonneg_left lo (sq_nonneg r),
    mul_le_mul_of_nonneg_left up (sq_nonneg r)]

end Hopf.Ambient.Article
