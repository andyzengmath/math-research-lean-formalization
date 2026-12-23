import Hopf.ShearJets
import Hopf.SpatialSlice
import Hopf.TimeJetBound

/-! # Uniform vertical displacement near a compact set of centers -/

namespace Hopf.Ambient.Article

open Deformation Filter
open scoped ContDiff Topology

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def VerticalBound (f g : ℝ → X × Y → ℝ) (C t : ℝ) (x y : X) (u v : Y) : Prop :=
  |f t (y,v) - f t (y,u)| ≤ C * ((t^2 + ‖y-x‖ + ‖u‖) * ‖v-u‖ + ‖v-u‖^2) ∧
  |g t (y,v) - g t (y,u)| ≤ C * ‖v-u‖

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
private theorem verticalBound_mono {f g : ℝ → X × Y → ℝ} {C D t : ℝ} {x y : X} {u v : Y}
    (h : C ≤ D) (hb : VerticalBound f g C t x y u v) : VerticalBound f g D t x y u v :=
  ⟨hb.1.trans (mul_le_mul_of_nonneg_right h (by positivity)),
    hb.2.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

private theorem vertical_near {a : X} (f g : ℝ → X × Y → ℝ)
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (0,a,0))
    (hg : ContDiffAt ℝ ∞ (Function.uncurry g) (0,a,0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : X × ℝ × X × Y × Y in 𝓝 (a,0,a,0,0),
      0 < p.2.1 → (∀ w : Y, jetZero 2 (fun t ↦ fderiv ℝ (f t) (p.1,0) (0,w))) →
        VerticalBound f g C p.2.1 p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  let D (t : ℝ) (z : X × Y) := fderiv ℝ (f t) z
  have hd := spatial_derivative_smooth (f := f) hf
  obtain ⟨A, ha, slope⟩ := time_jet_bound (f := D) hd 2
  obtain ⟨B, U, hU, hlip⟩ := (hd.of_le (m := 1) (by simp)).exists_lipschitzOnWith
  obtain ⟨F, _, rem⟩ := spatial_slice (f := f) hf
  obtain ⟨G, _, sec⟩ := spatial_slice (f := g) hg
  let P := X × ℝ × X × Y × Y
  let p₀ : P := (a,0,a,0,0)
  let base (p : P) := (p.2.1,p.1,(0 : Y))
  let left (p : P) := (p.2.1,p.2.2.1,p.2.2.2.1)
  let ends (p : P) := (p.2.1,(p.2.2.1,p.2.2.2.1),(p.2.2.1,p.2.2.2.2))
  have hb : ContinuousAt base p₀ := by dsimp [base]; fun_prop
  have hl : ContinuousAt left p₀ := by dsimp [left]; fun_prop
  have he : ContinuousAt ends p₀ := by dsimp [ends]; fun_prop
  let C := max (max A B) (max F G)
  have hAC : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hBC : (B : ℝ) ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hFC : F ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hGC : G ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, ha.trans_le hAC, ?_⟩
  filter_upwards [hb.eventually slope,hb.eventually hU,hl.eventually hU,
    he.eventually rem,he.eventually sec] with p hs hbase hleft hr hsec
  rcases p with ⟨x,t,y,u,v⟩
  intro ht hj
  let w : X × Y := (0,v-u)
  have hw : ‖w‖ = ‖v-u‖ := by simp [w]
  let L : ((X × Y) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have hL : ‖L‖ ≤ ‖v-u‖ := by
    rw [← hw]
    exact L.opNorm_le_bound (norm_nonneg _) fun d ↦ by
      rw [mul_comm]
      exact d.le_opNorm w
  have hcenter : |D t (x,0) w| ≤ C * t^2 * ‖v-u‖ := by
    have h := hs ht L (hj (v-u))
    exact h.trans ((mul_le_mul_of_nonneg_left hL (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC (sq_nonneg t)) (norm_nonneg _)))
  have hdist := hlip.dist_le_mul _ hleft _ hbase
  change dist (D t (y,u)) (D t (x,0)) ≤ (B : ℝ) * dist (t,y,u) (t,x,(0 : Y)) at hdist
  rw [dist_eq_norm, Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
    Prod.dist_eq, dist_zero_right, dist_eq_norm] at hdist
  have hmax : max ‖y-x‖ ‖u‖ ≤ ‖y-x‖ + ‖u‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hdiff : |D t (y,u) w - D t (x,0) w| ≤ C * (‖y-x‖ + ‖u‖) * ‖v-u‖ := by
    have h := (D t (y,u) - D t (x,0)).le_opNorm w
    change ‖D t (y,u) w - D t (x,0) w‖ ≤ ‖D t (y,u) - D t (x,0)‖ * ‖w‖ at h
    rw [Real.norm_eq_abs, hw] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (hdist.trans (mul_le_mul hBC hmax (le_max_of_le_left (norm_nonneg _))
        (ha.trans_le hAC).le)) (norm_nonneg _))
  have hslope : |D t (y,u) w| ≤ C * (t^2 + ‖y-x‖ + ‖u‖) * ‖v-u‖ := by
    have h := norm_le_norm_sub_add (D t (y,u) w) (D t (x,0) w)
    simp only [Real.norm_eq_abs] at h
    linarith only [h,hdiff,hcenter]
  have hsub : (y,v) - (y,u) = w := by simp [w,Prod.mk_sub_mk]
  change _ ∧ |f t (y,v) - f t (y,u) - D t (y,u) ((y,v)-(y,u))| ≤
    F * ‖(y,v)-(y,u)‖^2 at hr
  change |g t (y,v) - g t (y,u)| ≤ G * ‖(y,v)-(y,u)‖ ∧ _ at hsec
  rw [hsub,hw] at hr hsec
  refine ⟨?_,hsec.1.trans (mul_le_mul_of_nonneg_right hGC (norm_nonneg _))⟩
  have h := norm_le_norm_sub_add (f t (y,v) - f t (y,u)) (D t (y,u) w)
  simp only [Real.norm_eq_abs] at h
  have hrem := hr.2.trans (mul_le_mul_of_nonneg_right hFC (sq_nonneg ‖v-u‖))
  linarith only [h,hrem,hslope]

/-- A common vertical Taylor estimate at positive times near all centers in a compact set. -/
theorem vertical_estimate {K : Set X} (hc : IsCompact K)
    (f g : ℝ → X × Y → ℝ)
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ (Function.uncurry f) (0,x,0))
    (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ (Function.uncurry g) (0,x,0))
    (hj : ∀ x ∈ K, ∀ w : Y, jetZero 2 (fun t ↦ fderiv ℝ (f t) (x,0) (0,w))) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ x ∈ K, ∀ y : X, ∀ u v : Y, ∀ t : ℝ,
      0 < t → t < ε → ‖y-x‖ < ε → ‖u‖ < ε → ‖v‖ < ε →
      |f t (y,v) - f t (y,u)| ≤ C*((t^2 + ‖y-x‖ + ‖u‖)*‖v-u‖ + ‖v-u‖^2) ∧
      |g t (y,v) - g t (y,u)| ≤ C*‖v-u‖ := by
  let P (C ε : ℝ) (x : X) := ∀ (y : X) (u v : Y) (t : ℝ),
    0 < t → t < ε → ‖y-x‖ < ε → ‖u‖ < ε → ‖v‖ < ε → VerticalBound f g C t x y u v
  have mono {C D ε δ : ℝ} {x : X} (hC : C ≤ D) (hε : δ ≤ ε) (h : P C ε x) : P D δ x :=
    fun y u v t ht h₁ h₂ h₃ h₄ ↦ verticalBound_mono hC
      (h y u v t ht (h₁.trans_le hε) (h₂.trans_le hε) (h₃.trans_le hε) (h₄.trans_le hε))
  change ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ x ∈ K, P C ε x
  apply hc.induction_on (p := fun S ↦ ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ x ∈ S, P C ε x)
  · exact ⟨1,1,one_pos,one_pos,by simp⟩
  · rintro S T h ⟨C,ε,hC,hε,hT⟩
    exact ⟨C,ε,hC,hε,fun x hx ↦ hT x (h hx)⟩
  · rintro S T ⟨C,ε,hC,hε,hS⟩ ⟨D,δ,_,hδ,hT⟩
    refine ⟨max C D,min ε δ,hC.trans_le (le_max_left _ _),lt_min hε hδ,?_⟩
    rintro x (hx | hx)
    · exact mono (le_max_left _ _) (min_le_left _ _) (hS x hx)
    · exact mono (le_max_right _ _) (min_le_right _ _) (hT x hx)
  · intro a ha
    obtain ⟨C,hC,h⟩ := vertical_near f g (hf a ha) (hg a ha)
    obtain ⟨r,hr,good⟩ := Metric.eventually_nhds_iff.mp h
    have hε := half_pos hr
    refine ⟨Metric.ball a (r/2) ∩ K, inter_mem
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hε)) self_mem_nhdsWithin,
      C,r/2,hC,hε,?_⟩
    intro x hx y u v t ht htr hy hu hv
    have hxa : dist x a < r/2 := hx.1
    have hya : dist y a < r := by
      have h := dist_triangle y x a
      rw [dist_eq_norm y x] at h
      linarith only [h,hxa,hy]
    have inside : dist (x,t,y,u,v) (a,0,a,0,0) < r := by
      simp only [Prod.dist_eq,max_lt_iff,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht]
      have hr' := (half_lt_self hr).le
      exact ⟨hxa.trans_le hr',htr.trans_le hr',hya,hu.trans_le hr',hv.trans_le hr'⟩
    exact @good (x,t,y,u,v) inside ht (hj x hx.2)

end Hopf.Ambient.Article
