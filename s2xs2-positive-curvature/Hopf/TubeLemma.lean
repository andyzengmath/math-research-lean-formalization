import Hopf.TubeEstimates
import Hopf.TubeOriginal
import Hopf.TubeIndependence
import Hopf.TubeExterior

/-!
# Uniform minimization in the normal directions

The chart and fiber statements share one minimizing section. The companion results
`complement_independence` and `minimizing_on_ambient` compare vertical coordinates
and give exterior positivity for an ambient family on a compact space.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

open Set

variable {Z B V : Type} [TopologicalSpace Z]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Z → Type} [∀ z, NormedAddCommGroup (E z)] [∀ z, NormedSpace ℝ (E z)]
  {F : Family E} {A : TubeData B V E F} {c : BundleChart B V E}
  {a b k : Scalar E} {s : Section E} {r d : ℝ}

theorem Minimizer.zero_of_critical (h : Minimizer A r d s) {z : Z} {t : ℝ}
    (ht : |t| < d) (hg : fderiv ℝ (F z t) 0 = 0) : s z t = 0 := by
  have hr := h.time.trans_le h.size
  exact (h.unique z ht ⟨by simpa using hr,hg⟩).symm

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [CompactSpace Z]

theorem Minimizer.uniform_bounds (h : Minimizer A r d s) (ht : TaylorData A a b k) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ∀ t : ℝ, |t| ≤ d/2 →
      ‖s z t‖ ≤ C * |t|^2 ∧
      ‖s z t - t^2 • displacement F a z‖ ≤ C * |t|^3 ∧
      |reduced F s z t - t^4 * fourth F a k z| ≤ C * |t|^5 := by
  obtain ⟨C,hC,h₁⟩ := h.norm_bound ht
  obtain ⟨D,_,h₂⟩ := h.displacement_bound ht
  obtain ⟨L,_,h₃⟩ := h.reduced_bound ht
  refine ⟨max C (max D L),hC.trans_le (le_max_left _ _),?_⟩
  intro z t htime
  refine ⟨(h₁ z t htime).trans ?_,(h₂ z t htime).trans ?_,(h₃ z t htime).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · exact mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  · exact mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)

/-- Lemma 2.2 in a chosen normal bundle. The section and both radii precede the
Taylor hypothesis. All orders of differentiation use the same half-radius interval. -/
theorem lemma22 (A : TubeData B V E F) :
    ∃ (r d : ℝ) (s : Section E), Minimizer A r d s ∧
      (∀ z t, |t| < d → ∀ w : E z, ‖w‖ < r →
        reduced F s z t + r * ‖w - s z t‖ ^ 2 ≤ F z t w) ∧
      ∀ a b k, TaylorData A a b k →
        (∃ C : ℝ, 0 < C ∧ ∀ z, ∀ t : ℝ, |t| ≤ d/2 →
          ‖s z t‖ ≤ C * |t|^2 ∧
          ‖s z t - t^2 • displacement F a z‖ ≤ C * |t|^3 ∧
          |reduced F s z t - t^4 * fourth F a k z| ≤ C * |t|^5) ∧
        ∀ c ∈ A.charts, ∀ K : Set B, IsCompact K → K ⊆ c.base.target →
          ChartBounds c F s a k K (d/2) ∧
          BaseEstimate (c.originalError F a b k) 5
            (K ×ˢ Metric.closedBall (0 : V) (r/2)) (d/2) := by
  obtain ⟨r,d,s,h⟩ := A.minimizing_section
  refine ⟨r,d,s,h,fun z _ ht _ hw ↦ h.growth z ht hw,?_⟩
  intro a b k ht
  exact ⟨h.uniform_bounds ht,fun _ hc _ hK hs ↦
    ⟨h.chart_bounds ht hc hK hs,h.original_bounds ht hc hK hs⟩⟩

end Hopf.Tube
