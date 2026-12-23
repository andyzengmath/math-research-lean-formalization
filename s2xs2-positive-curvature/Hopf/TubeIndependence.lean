import Hopf.TubeChange
import Hopf.TubeRaising

/-!
# An intrinsic form of the fourth coefficient
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

variable {X V W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {p : X} {K : Submodule ℝ X} {F₀ F₂ : X → ℝ} {φ : V → X} {ψ : W → X}

/-- At a point of the zero locus, compare arbitrary transverse parametrizations.
They may have different source spaces and tangential components in their derivatives. -/
theorem complement_independence (hF : ContDiffAt ℝ 2 F₀ p) (h₂ : DifferentiableAt ℝ F₂ p)
    (hcurves : ∀ k ∈ K, ∃ c : ℝ → X, c 0 = p ∧ HasDerivAt c k 0 ∧
      ∀ᶠ s in 𝓝 0, IsLocalMin F₀ (c s) ∧ F₂ (c s) = 0)
    (hpos : ∀ v, v ∉ K → 0 < hess F₀ p v v)
    (hφ : ContDiffAt ℝ 2 φ 0) (h₁ : φ 0 = p)
    (hc : ∀ x, ∃ v, x - fderiv ℝ φ 0 v ∈ K) (hi : ∀ v, fderiv ℝ φ 0 v ∈ K → v = 0)
    (hψ : ContDiffAt ℝ 2 ψ 0) (h₁' : ψ 0 = p)
    (hc' : ∀ x, ∃ w, x - fderiv ℝ ψ 0 w ∈ K) (hi' : ∀ w, fderiv ℝ ψ 0 w ∈ K → w = 0)
    (F₄ : X → ℝ) :
    coefficient (F₀ ∘ φ) (F₂ ∘ φ) (F₄ (φ 0)) =
      coefficient (F₀ ∘ ψ) (F₂ ∘ ψ) (F₄ (ψ 0)) := by
  obtain ⟨c,hc₀,_,he⟩ := hcurves 0 K.zero_mem
  have hcrit : fderiv ℝ F₀ p = 0 := hc₀ ▸ he.self_of_nhds.1.fderiv_eq_zero
  have hk := tangent_annihilation_of_curves hF h₂ hcurves
  rw [h₁,h₁']
  apply vertical_quartic_coefficient_eq hF hcrit h₂ hk hφ h₁ hc _ hψ h₁' hc'
  · rw [hess_comp_of_critical hF hcrit hψ h₁']
    exact complement_invertible_of_pos _ hi' hpos
  · rw [hess_comp_of_critical hF hcrit hφ h₁]
    exact complement_invertible_of_pos _ hi hpos

end Hopf.Tube
