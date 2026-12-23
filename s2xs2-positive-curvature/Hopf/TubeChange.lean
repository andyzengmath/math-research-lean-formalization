import Hopf.TubeComplement

/-!
# Changes of nonlinear vertical coordinates at a critical point

The Hessian of a pullback along a vertical map only depends on the map's
derivative when the ambient function is critical. Tangent curves of local minima
provide the annihilation conditions for comparing two vertical maps.
-/

open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

variable {X V W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {p : X} {K : Submodule ℝ X} {F₀ F₂ : X → ℝ} {φ : V → X} {ψ : W → X}

/-- At a critical point, the Hessian pulls back in both slots by the first derivative. -/
theorem hess_comp_of_critical (hF : ContDiffAt ℝ 2 F₀ p) (hcrit : fderiv ℝ F₀ p = 0)
    (hφ : ContDiffAt ℝ 2 φ 0) (hbase : φ 0 = p) :
    hess (F₀ ∘ φ) 0 = (hess F₀ p).bilinearComp (fderiv ℝ φ 0) (fderiv ℝ φ 0) := by
  subst p
  have chain : fderiv ℝ (F₀ ∘ φ) =ᶠ[𝓝 0] fun y ↦ (fderiv ℝ F₀ (φ y)).comp (fderiv ℝ φ y) := by
    filter_upwards [hφ.eventually (by simp), hφ.continuousAt.eventually (hF.eventually (by simp))]
      with y hφy hFy
    exact fderiv_comp y (hFy.differentiableAt (by norm_num)) (hφy.differentiableAt (by norm_num))
  have dF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have dφ := (hφ.differentiableAt (by norm_num)).hasFDerivAt
  have ddφ := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  rw [hess, chain.fderiv_eq]
  refine ((dF.comp 0 dφ).clm_comp ddφ).fderiv.trans ?_
  ext u v
  simp [hcrit, hess]

/-- Pull back the ambient covector by the vertical derivative. -/
theorem fderiv_comp_at_zero (hF : DifferentiableAt ℝ F₂ p) (hφ : DifferentiableAt ℝ φ 0)
    (hbase : φ 0 = p) : fderiv ℝ (F₂ ∘ φ) 0 = (fderiv ℝ F₂ p).comp (fderiv ℝ φ 0) := by
  subst p
  exact fderiv_comp 0 hF hφ

/-- Curves of local minima along which the second coefficient vanishes give both annihilators. -/
theorem tangent_annihilation_of_curves (hF : ContDiffAt ℝ 2 F₀ p)
    (h₂ : DifferentiableAt ℝ F₂ p)
    (hcurves : ∀ k ∈ K, ∃ c : ℝ → X, c 0 = p ∧ HasDerivAt c k 0 ∧
      ∀ᶠ s in 𝓝 0, IsLocalMin F₀ (c s) ∧ F₂ (c s) = 0) :
    ∀ k ∈ K, hess F₀ p k = 0 ∧ fderiv ℝ F₂ p k = 0 := by
  intro k hk
  obtain ⟨c, hbase, dc, hc⟩ := hcurves k hk
  have dF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have hgrad : (fderiv ℝ F₀ ∘ c) =ᶠ[𝓝 0] fun _ ↦ 0 := hc.mono fun _ h ↦ h.1.fderiv_eq_zero
  have hconst : (F₂ ∘ c) =ᶠ[𝓝 0] fun _ ↦ 0 := hc.mono fun _ h ↦ h.2
  exact ⟨(dF.comp_hasDerivAt_of_eq 0 dc hbase.symm).unique
    ((hasDerivAt_const (0 : ℝ) (0 : Dual X)).congr_of_eventuallyEq hgrad),
    (h₂.hasFDerivAt.comp_hasDerivAt_of_eq 0 dc hbase.symm).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hconst)⟩

/-- The literal quartic correction in two nonlinear vertical coordinate systems agrees. -/
theorem vertical_quartic_coefficient_eq (hF : ContDiffAt ℝ 2 F₀ p) (hcrit : fderiv ℝ F₀ p = 0)
    (h₂ : DifferentiableAt ℝ F₂ p)
    (hkill : ∀ k ∈ K, hess F₀ p k = 0 ∧ fderiv ℝ F₂ p k = 0)
    (hφ : ContDiffAt ℝ 2 φ 0) (hbase : φ 0 = p)
    (hcover : ∀ x, ∃ v, x - fderiv ℝ φ 0 v ∈ K) (hinv : (hess (F₀ ∘ φ) 0).IsInvertible)
    (hψ : ContDiffAt ℝ 2 ψ 0) (hbase' : ψ 0 = p)
    (hcover' : ∀ x, ∃ w, x - fderiv ℝ ψ 0 w ∈ K) (hinv' : (hess (F₀ ∘ ψ) 0).IsInvertible)
    (F₄ : ℝ) :
    F₄ - (1 / 2) * fderiv ℝ (F₂ ∘ φ) 0 ((hess (F₀ ∘ φ) 0).inverse (fderiv ℝ (F₂ ∘ φ) 0)) =
      F₄ - (1 / 2) * fderiv ℝ (F₂ ∘ ψ) 0 ((hess (F₀ ∘ ψ) 0).inverse (fderiv ℝ (F₂ ∘ ψ) 0)) := by
  rw [hess_comp_of_critical hF hcrit hφ hbase] at hinv ⊢
  rw [hess_comp_of_critical hF hcrit hψ hbase'] at hinv' ⊢
  rw [fderiv_comp_at_zero h₂ (hφ.differentiableAt (by norm_num)) hbase,
    fderiv_comp_at_zero h₂ (hψ.differentiableAt (by norm_num)) hbase']
  exact complement_quartic_coefficient_eq (H := hess F₀ p) (l := fderiv ℝ F₂ p)
    (hF.isSymmSndFDerivAt (by simp)) (fun k hk ↦ (hkill k hk).1) (fun k hk ↦ (hkill k hk).2)
    _ hcover hinv _ hcover' hinv' F₄

end Hopf.Tube
