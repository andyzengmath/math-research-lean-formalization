import Hopf.ArticleValues
import Hopf.LimitTheorem

/-!
# A positive metric separated from the half-scaled time-one Cheeger background

A single neighborhood works for the whole sufficiently small fifth-power path.
We evaluate the sectional quotient in every standard product chart.
-/

noncomputable section
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Cheeger.Parametric.Comparison
open Normal (Space)

theorem ordinary_section (A : Normal.Tensor) (z u v : Space) :
    localSection A z u v =
      A z (Normal.riemann A z u v v) u / (A z u u * A z v v - A z u v ^ 2) := rfl

/-- The determinant is the squared area of the pushed-forward frame. -/
theorem standard_gram_pos {G : E → Form} (hG : MetricOnProduct G)
    (p : ProductSphere) (D : Coordinates) (z u v : Space)
    (hi : LinearIndependent ℝ ![u,v]) :
    let A := standardPullback (G ∘ readProduct) p D
    0 < A z u u * A z v v - A z u v ^ 2 := by
  obtain ⟨B,_,he⟩ := standardPullback_eq G p D
  obtain ⟨x,hx,hu,hv⟩ := chart_frame (readProduct_unit p) B z u v hi
  dsimp only
  rw [he]
  simp only [chartForm_apply,hx,hu,hv]
  exact areaSq_pos _ (hG.symmetric _ x.hp) (hG.positive _ x.hp) _ _ x.independent

attribute [local irreducible] gForm familySection standardPullback

private theorem chart_section {G : E → Form} (h : PositiveMetric G)
    (p : ProductSphere) (D : Coordinates) :
    let A := standardPullback (G ∘ readProduct) p D
    ContDiff ℝ ∞ A ∧
    (∀ z, Normal.sym (A z) ∧ ∀ u, u ≠ 0 → 0 < A z u u) ∧
    ∀ z u v, LinearIndependent ℝ ![u,v] →
      0 < A z u u * A z v v - A z u v ^ 2 ∧
      0 < A z (Normal.riemann A z u v v) u / (A z u u * A z v v - A z u v ^ 2) := by
  obtain ⟨hs,hp,hK⟩ := (h.standard.2 p).2 D
  refine ⟨hs,hp,fun z u v hi ↦ ⟨standard_gram_pos h.1 p D z u v hi,?_⟩⟩
  exact (hK z u v hi).trans_eq (ordinary_section _ z u v)

private theorem product_nonempty : Nonempty ProductSphere := by
  obtain ⟨p,_⟩ := readProduct_bijective.2
    ⟨(eA,eA),by norm_num [unitSphereProduct,dot,eA]⟩
  exact ⟨p⟩

/-- The same positive metric works at every point and on every plane. It admits
no homothety to any member of a fixed open neighborhood of (1/2) G₁. -/
theorem positive_separated :
    ∃ (U : Set {G : E → Form // MetricOnProduct G}) (ε : ℝ),
      IsOpen[metricC0Topology] U ∧
      ⟨(1/2 : ℝ) • metric 1,scaled_metric (by norm_num : (0 : ℝ) < 1/2) zero_le_one⟩ ∈ U ∧
      0 < ε ∧ Nonempty ProductSphere ∧ Nonempty Coordinates ∧
      ∀ t : ℝ, 0 < t → t < ε →
        let G := gForm t (t^5)
        MetricOnProduct G ∧ (∀ P, 0 < familySection t (t^5) P) ∧
        (∀ (p : ProductSphere) (D : Coordinates),
          let A := standardPullback (G ∘ readProduct) p D
          ContDiff ℝ ∞ A ∧
          (∀ z, Normal.sym (A z) ∧ ∀ u, u ≠ 0 → 0 < A z u u) ∧
          ∀ z u v, LinearIndependent ℝ ![u,v] →
            0 < A z u u * A z v v - A z u v ^ 2 ∧
            0 < A z (Normal.riemann A z u v v) u / (A z u u * A z v v - A z u v ^ 2)) ∧
        ∀ H ∈ U, ∀ (f g : E → E) (c : ℝ),
          MapPair f g → ChartMap f → ChartMap g → 0 < c → ¬ChartPull G H.val c f := by
  obtain ⟨U,d,ho,hb,hd,sep⟩ := proposition71_charts (by norm_num : (0 : ℝ) < 1/2)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
  obtain ⟨ε,c,k,h⟩ := common_interval
  refine ⟨U,min ε d,ho,hb,lt_min h.time hd,product_nonempty,coordinates_exist,?_⟩
  intro t ht ht'
  obtain ⟨he,hd'⟩ := lt_min_iff.mp ht'
  have hr := pow_pos ht 5
  have hm := ((h.examples ht he).2 _ (abs_of_pos hr)).1
  have hsmall : |t^5| < d := by
    rw [abs_of_pos hr]
    have hle := pow_le_pow_of_le_one ht.le (he.le.trans h.unit) (by decide : 1 ≤ 5)
    rw [pow_one] at hle
    exact hle.trans_lt hd'
  have habs : |t| < d := by rwa [abs_of_pos ht]
  exact ⟨hm.metric.1,hm.positive,chart_section hm.metric,
    fun H hH ↦ (sep H hH t (t^5) habs hsmall).2⟩

end Hopf.Ambient.Article
