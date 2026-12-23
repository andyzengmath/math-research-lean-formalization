import Hopf.TubeBundle
import Hopf.TubeGlobal

/-!
# Compact estimates for the minimizing section
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

open Set

variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

theorem BaseEstimate.norm_bound {e : E₁ × ℝ → E₂} {K : Set E₁} {n : ℕ} {δ : ℝ}
    (h : BaseEstimate e n K δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ t : ℝ, |t| ≤ δ → ‖e (x,t)‖ ≤ C * |t|^n := by
  obtain ⟨C,hC,hb⟩ := h 0
  exact ⟨C,hC,fun x hx t ht ↦ by simpa using hb x hx t ht 0 le_rfl⟩

variable {Z B V : Type} [TopologicalSpace Z]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Z → Type} [∀ z, NormedAddCommGroup (E z)] [∀ z, NormedSpace ℝ (E z)]
  {F : Family E} {A : TubeData B V E F} {c : BundleChart B V E}
  {a b k : Scalar E} {s : Section E} {r d : ℝ}

structure ChartBounds (c : BundleChart B V E) (F : Family E) (s : Section E)
    (a k : Scalar E) (K : Set B) (δ : ℝ) : Prop where
  motion : BaseEstimate (c.motion s) 2 K δ
  shift : BaseEstimate (errorTerm (c.motion s) 2 (c.components (displacement F a))) 3 K δ
  value : BaseEstimate (c.minimum F s) 4 K δ
  remainder : BaseEstimate (errorTerm (c.minimum F s) 4 (fourth F a k ∘ c.base.symm)) 5 K δ

namespace Minimizer

variable [FiniteDimensional ℝ V]

theorem chart_bounds (h : Minimizer A r d s) (ht : TaylorData A a b k)
    (hc : c ∈ A.charts) {K : Set B} (hK : IsCompact K) (hsub : K ⊆ c.base.target) :
    ChartBounds c F s a k K (d/2) := by
  have hf := fun x hx ↦ h.chart_factors ht hc (@hsub x hx)
  have hm := leading_bounds h.time hK (fun x hx ↦ (hf x hx).1)
    (fun x hx ↦ h.smooth c hc x (hsub hx))
  have hv := leading_bounds h.time hK (fun x hx ↦ (hf x hx).2)
    (fun _ hx _ he ↦ h.smooth_minimum hc (hsub hx) he)
  exact ⟨hm.1,hm.2,hv.1,hv.2⟩

variable [FiniteDimensional ℝ B] [CompactSpace Z]

theorem norm_bound (h : Minimizer A r d s) (ht : TaylorData A a b k) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ∀ t : ℝ, |t| ≤ d/2 → ‖s z t‖ ≤ C * |t|^2 := by
  apply global_bound A (G := fun z t ↦ ‖s z t‖)
  intro c hc K hK hs
  simpa [BundleChart.motion] using (h.chart_bounds ht hc hK hs).motion.norm_bound

theorem displacement_bound (h : Minimizer A r d s) (ht : TaylorData A a b k) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ∀ t : ℝ, |t| ≤ d/2 →
      ‖s z t - t^2 • displacement F a z‖ ≤ C * |t|^3 := by
  apply global_bound A (G := fun z t ↦ ‖s z t - t^2 • displacement F a z‖)
  intro c hc K hK hs
  obtain ⟨C,hC,hb⟩ := (h.chart_bounds ht hc hK hs).shift.norm_bound
  refine ⟨C,hC,?_⟩
  intro x hx t he
  let e := (c.frame (c.base.symm x)).symm
  have hw := hb x hx t he
  change ‖e _ - t^2 • e _‖ ≤ _ at hw
  rwa [← e.map_smul, ← map_sub, e.norm_map] at hw

theorem reduced_bound (h : Minimizer A r d s) (ht : TaylorData A a b k) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ∀ t : ℝ, |t| ≤ d/2 →
      |reduced F s z t - t^4 * fourth F a k z| ≤ C * |t|^5 := by
  apply global_bound A (G := fun z t ↦ |reduced F s z t - t^4 * fourth F a k z|)
  intro c hc K hK hs
  simpa only [errorTerm, BundleChart.minimum, Function.comp_apply, Real.norm_eq_abs, smul_eq_mul]
    using (h.chart_bounds ht hc hK hs).remainder.norm_bound

end Minimizer

end Hopf.Tube
