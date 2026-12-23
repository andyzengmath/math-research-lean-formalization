import Hopf.ArticleChart

/-!
# The attained minimum on the unoriented plane bundle
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

/-- The infimum is taken over all base points and all two-dimensional tangent subspaces. -/
def minimum (t r : ℝ) : ℝ := sInf (Set.range (familySection t r))

/-- One error constant gives the absolute estimate and the normalized estimate
even when the second parameter is arbitrarily small relative to the first. -/
structure Sharp (k t r : ℝ) : Prop where
  admissible : Admissible t r
  metric : PositiveMetric (gForm t r)
  positive : ∀ P, 0 < familySection t r P
  attained : IsLeast (Set.range (familySection t r)) (minimum t r)
  lower : (8/9 - k*t)*r^2*t^3 ≤ minimum t r
  upper : minimum t r ≤ (8/9)*r^2*t^3
  estimate : |minimum t r - (8/9)*r^2*t^3| ≤ k*r^2*t^4
  normalized : |minimum t r / (r^2*t^3) - 8/9| ≤ k*t

attribute [local irreducible] gForm familySection

private theorem errors {m k r t : ℝ} (ht : 0 < t) (hr : 0 < |r|)
    (lo : (8/9 - k*t)*r^2*t^3 ≤ m) (hi : m ≤ (8/9)*r^2*t^3) :
    |m - (8/9)*r^2*t^3| ≤ k*r^2*t^4 ∧ |m / (r^2*t^3) - 8/9| ≤ k*t := by
  have h : 0 < r^2*t^3 := mul_pos (sq_pos_of_ne_zero (abs_pos.mp hr)) (pow_pos ht 3)
  have e : |m - (8/9)*r^2*t^3| ≤ k*r^2*t^4 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hi)]
    linarith only [lo]
  refine ⟨e,?_⟩
  rw [div_sub' h.ne', abs_div, abs_of_pos h, div_le_iff₀ h]
  rw [show r^2*t^3*(8/9) = (8/9)*r^2*t^3 by ring, show k*t*(r^2*t^3) = k*r^2*t^4 by ring]
  exact e

/-- A plane realizing the minimum gives its exact infimum and both error formulations. -/
theorem sharp_window :
    ∃ ε c k : ℝ, 0 < ε ∧ 0 < c ∧ 0 < k ∧
      ∀ t r : ℝ, 0 < t → t < ε → 0 < |r| → |r| ≤ c*t^4 → Sharp k t r := by
  obtain ⟨ε,c,k,he,hc,hk,h⟩ := plane_theoremI
  refine ⟨ε,c,k,he,hc,hk,?_⟩
  intro t r ht hd hr hb
  obtain ⟨ha,hp,P,hP,lo,hi⟩ := h t r ht hd hr hb
  have hm : IsLeast (Set.range (familySection t r)) (familySection t r P) := by
    refine ⟨⟨P,rfl⟩,?_⟩
    rintro _ ⟨Q,rfl⟩
    exact hP Q
  have eq : minimum t r = familySection t r P := hm.csInf_eq
  rw [← eq] at hm lo hi
  obtain ⟨estimate,normalized⟩ := errors ht hr lo hi
  exact ⟨ha,positive_of_planes ha hp,hp,hm,lo,hi,estimate,normalized⟩

end Hopf.Ambient.Article
