import Hopf.LimitSeparation
import Hopf.LimitDiffeo
import Hopf.LimitTopology

/-!
# Proposition 7.1 in the uniform topology
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

variable {α t : ℝ}

private theorem bound_difference {x y δ η : ℝ} (hl : (1-δ)*y ≤ x) (hu : x ≤ (1+δ)*y)
    (h : δ*y < η) : |x-y| < η := by
  apply abs_lt.mpr
  constructor <;> linarith only [hl,hu,h]

/-- Both signed parameters tend to zero independently. -/
theorem family_limit :
    UniformLimit (𝓝 ((0,0) : ℝ × ℝ)) (fun z ↦ gForm z.1 z.2)
      ((3/2 : ℝ) • metric (1/2)) := by
  apply uniformLimit_iff.mpr
  intro η hη
  obtain ⟨a,b,_,hb,h⟩ := metric_bounds (by norm_num : 0 ≤ (1/2 : ℝ))
  let δ := η / (3*b)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ * (3/2 * b) < η := by unfold δ; field_simp; linarith
  obtain ⟨ε,hε,hf⟩ := family_near hδ
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨ε,hε,?_⟩
  rintro ⟨τ,r⟩ ht z ⟨hp,hv,hn⟩
  rw [Prod.dist_eq,max_lt_iff] at ht
  have h₁ : |τ| < ε ∧ |r| < ε := by simpa [Real.dist_eq] using ht
  obtain ⟨hl,hu⟩ := hf τ r h₁.1 h₁.2 _ hp _ hv
  have hm := (h z.1 hp z.2).2
  rw [hn,one_pow,mul_one] at hm
  have le : ((3/2 : ℝ) • metric (1/2)) z.1 z.2 z.2 ≤ 3/2 * b :=
    mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 3/2)
  have e := (mul_le_mul_of_nonneg_left le hδ.le).trans_lt he
  exact bound_difference hl hu e

/-- Proposition 7.1. The test is uniform over unit tangent vectors and allows
any comparison tensor in this ball. -/
theorem proposition71 (hα : 0 < α) (ht : 0 ≤ t) (hne : t ≠ 1/2) :
    ∃ η ε : ℝ, 0 < η ∧ 0 < ε ∧
      ∀ H, UniformBall (α • metric t) H η → ∀ τ r, |τ| < ε → |r| < ε →
        Admissible τ r ∧ ¬Homothetic (gForm τ r) H := by
  obtain ⟨δ,ε,hδ,hε,hs⟩ := family_separation ht hα hne
  obtain ⟨η,hη,hu⟩ := near_of_uniform hα ht hδ
  exact ⟨η,ε,hη,hε,fun H hH ↦ hs H (hu H fun p hp v hv hn ↦ hH (p,v) ⟨hp,hv,hn⟩)⟩

theorem scaled_metric (hα : 0 < α) (ht : 0 ≤ t) : MetricOnProduct (α • metric t) := by
  refine ⟨fun p _ u v ↦ ?_,fun p _ v hv ↦ ?_,fun p hp ↦ ?_⟩
  · exact congrArg (α * ·) (metric_symm ht p u v)
  · exact mul_pos hα (metric_pos ht p v hv)
  · exact (contDiffAt_const (c := α)).smul ((cheeger_metric ht).smooth p hp)

/-- The same neighborhood as an open set of smooth metrics. The chart predicate
uses only points of the sphere product in both source and target. -/
theorem proposition71_charts (hα : 0 < α) (ht : 0 ≤ t) (hne : t ≠ 1/2) :
    ∃ (U : Set {G : E → Form // MetricOnProduct G}) (ε : ℝ),
      IsOpen[metricC0Topology] U ∧ ⟨α • metric t,scaled_metric hα ht⟩ ∈ U ∧ 0 < ε ∧
      ∀ H ∈ U, ∀ τ r, |τ| < ε → |r| < ε →
        Admissible τ r ∧ ∀ (f g : E → E) (c : ℝ),
          MapPair f g → ChartMap f → ChartMap g → 0 < c → ¬ChartPull (gForm τ r) H.val c f := by
  obtain ⟨η,ε,hη,hε,h⟩ := proposition71 hα ht hne
  let G : {G : E → Form // MetricOnProduct G} := ⟨_,scaled_metric hα ht⟩
  refine ⟨{H | UniformBall G.val H.val η},ε,isOpen_uniformBall G hη,?_,hε,?_⟩
  · intro z _
    simpa only [G,sub_self,abs_zero] using hη
  · intro H hH τ r hτ hr
    obtain ⟨hs,hn⟩ := h _ hH τ r hτ hr
    exact ⟨hs,fun f g c hm hf hg hc he ↦
      hn ((homothetic_iff_chart _ _).mpr ⟨f,g,c,hm,hf,hg,hc,he⟩)⟩

/-- A second family can vary in an independent parameter. -/
theorem independent_family {ι : Type} {l : Filter ι} {H : ι → E → Form}
    (hα : 0 < α) (ht : 0 ≤ t) (hne : t ≠ 1/2)
    (h : UniformLimit l H (α • metric t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in l, ∀ τ r, |τ| < ε → |r| < ε →
      Admissible τ r ∧ ¬Homothetic (gForm τ r) (H i) := by
  obtain ⟨η,ε,hη,hε,he⟩ := proposition71 hα ht hne
  exact ⟨ε,hε,((uniformLimit_iff.mp h) η hη).mono fun _ h' ↦ he _ h'⟩

/-- At t = 0 the background is the product of unit round metrics. -/
theorem round_product : metric 0 = fun _ ↦ euclidean := by
  funext p
  exact ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ metric_zero p u v

theorem two_backgrounds {ι : Type} {l : Filter ι} {H : ι → E → Form}
    (h : UniformLimit l H ((1/2 : ℝ) • metric 1) ∨ UniformLimit l H (fun _ ↦ euclidean)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in l, ∀ τ r, |τ| < ε → |r| < ε →
      Admissible τ r ∧ ¬Homothetic (gForm τ r) (H i) := by
  rcases h with hh|hr
  · exact independent_family (by norm_num) (by norm_num) (by norm_num) hh
  · have h₀ : UniformLimit l H ((1 : ℝ) • metric 0) := by
      rw [one_smul,round_product]
      exact hr
    exact independent_family zero_lt_one le_rfl (by norm_num) h₀

/-- A common pair of radii for the three real parameters in the corollary. -/
theorem independent_parameters {H : ℝ → E → Form}
    (h : UniformLimit (𝓝 0) H ((1/2 : ℝ) • metric 1) ∨
      UniformLimit (𝓝 0) H (fun _ ↦ euclidean)) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ∀ s, |s| < δ → ∀ τ r, |τ| < ε → |r| < ε →
      Admissible τ r ∧ ¬Homothetic (gForm τ r) (H s) := by
  obtain ⟨ε,hε,hh⟩ := two_backgrounds h
  obtain ⟨δ,hδ,hi⟩ := Metric.eventually_nhds_iff.mp hh
  exact ⟨δ,ε,hδ,hε,fun s hs ↦ hi (y := s) (by simpa [Real.dist_eq] using hs)⟩

end Hopf.Ambient.Cheeger.Parametric.Comparison
