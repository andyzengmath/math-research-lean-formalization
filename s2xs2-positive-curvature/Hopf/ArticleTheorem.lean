import Hopf.ArticleLocus
import Hopf.ArticlePolynomial

/-!
# The two curvature theorems on the standard smooth product
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

attribute [local irreducible] familySection gForm minimum

/-- The same interval works in Theorems I and II and in both examples.
All curvatures here are ordinary sectional curvatures. The minimum is attained
in the standard product atlas and the normalized estimate is uniform down to
arbitrarily small nonzero second parameters. -/
theorem rotation_commutator :
    ∃ ε c k : ℝ, 0 < ε ∧ 0 < c ∧ 0 < k ∧
    (∃ (n : ℕ) (P : MvPolynomial Var ℚ), ∀ i : Rationality.Input,
      g i.t i.r i.p.val i.u i.v =
        MvPolynomial.aeval (assignment i) P / (9 - dot i.p.val.1 i.p.val.2 ^ 2) ^ n ∧
        (8 : ℝ) ^ n ≤ (9 - dot i.p.val.1 i.p.val.2 ^ 2) ^ n) ∧
    (∀ t r : ℝ, 0 < t → t < ε → 0 < |r| → |r| ≤ c*t^4 →
      StandardPositive (gForm t r ∘ readProduct) ∧
      IsLeast (sectionValues (gForm t r ∘ readProduct)) (minimum t r) ∧
      0 < minimum t r ∧
      (8/9 - k*t)*r^2*t^3 ≤ minimum t r ∧ minimum t r ≤ (8/9)*r^2*t^3 ∧
      |minimum t r - (8/9)*r^2*t^3| ≤ k*r^2*t^4 ∧
      |minimum t r / (r^2*t^3) - 8/9| ≤ k*t) ∧
    (∀ t : ℝ, 0 < |t| → |t| < ε →
      MetricOnProduct (gForm t 0) ∧
      (∀ a ∈ sectionValues (gForm t 0 ∘ readProduct), 0 ≤ a) ∧
      (∀ p, unitSphereProduct p → aligned eC p → FlatGeodesic t p) ∧
      (∀ P : Plane, familySection t 0 P = 0 ↔
        aligned eC P.p ∧ P.W = Submodule.span ℝ {Eu P.p,Ev P.p}) ∧ SixDirections t) ∧
    (∀ t : ℝ, 0 < t → t < ε →
      (∀ r, |r| = t^15 → Sharp k t r ∧ |minimum t r - (8/9)*t^33| ≤ k*t^34) ∧
      (∀ r, |r| = t^5 → Sharp k t r ∧ |minimum t r - (8/9)*t^13| ≤ k*t^14)) ∧
    (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ t r : ℝ,
      0 < t → t < δ → 0 < |r| → |r| ≤ c*t^4 →
        |minimum t r / (r^2*t^3) - 8/9| < η) := by
  obtain ⟨ε,c,k,h⟩ := common_interval
  refine ⟨ε,c,k,h.time,h.time.trans_le h.small,h.error,?_,?_,?_,
    fun _ ↦ h.examples,fun _ ↦ h.uniform⟩
  · obtain ⟨n,P,hP⟩ := g_polynomial
    exact ⟨n,P,fun i ↦ ⟨hP i,denominator_power_lower_bound _ i.p.property n⟩⟩
  · intro t r ht he hr hb
    have s := h.positive t r ht he hr hb
    obtain ⟨P,hP⟩ := s.attained.1
    exact ⟨s.standard.1,s.standard.2.1,(s.positive P).trans_eq hP,
      s.lower,s.upper,s.estimate,s.normalized⟩
  · intro t ht he
    have s := h.first t ht he
    obtain ⟨hn,hz,hh⟩ := s.standard
    exact ⟨s.2.1,hn,s.2.2.1,hz,hh⟩

end Hopf.Ambient.Article
