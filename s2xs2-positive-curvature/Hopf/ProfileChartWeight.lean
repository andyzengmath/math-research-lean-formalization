import Hopf.ProfileWeight

/-!
# Weighted bounds from local Taylor expansions in charts
-/

namespace Hopf.Ambient.Reduction

open Set Filter
open scoped Topology ContDiff

variable {X B : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Chartwise Taylor factors with vanishing spatial first jets give a uniform weighted bound. -/
theorem weighted_chart_error {K : Set X} (hK : IsCompact K) (ρ : X → ℝ) (hc : Continuous ρ)
    (near : ∀ z ∈ K, ∃ q ∈ K, ρ q = 0 ∧ ‖z - q‖ ^ 2 ≤ 4 * ρ z)
    (f : ↥K → ℝ → ℝ) (n : ℕ)
    (h : ∀ z : ↥K, ∃ (e : OpenPartialHomeomorph (↥K) B) (u : X → B) (R : B × ℝ → ℝ),
      z ∈ e.source ∧ Tube.SmoothNear u z.val ∧ (∀ q : ↥K, e q = u q.val) ∧
      Tube.SmoothNear R (e z, 0) ∧
      ∀ᶠ p : B × ℝ in 𝓝 (e z, 0),
        f (e.symm p.1) p.2 = p.2 ^ n * R p ∧
        (ρ (e.symm p.1).val = 0 → p.2 ≠ 0 →
          f (e.symm p.1) p.2 = 0 ∧
          fderiv ℝ (fun y ↦ f (e.symm y) p.2) p.1 = 0)) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ z : ↥K, ∀ t : ℝ, |t| < d →
      |f z t| ≤ C * |t| ^ n * ρ z.val := by
  apply weighted_error hK ρ hc near f n
  intro a ha
  let z : ↥K := ⟨a, ha⟩
  obtain ⟨e, u, R, hz, hu, heu, hR, hloc⟩ := h z
  rw [heu z] at hR hloc
  obtain ⟨U, hU, hsrc⟩ := (mem_nhds_subtype K z e.source).mp (e.open_source.mem_nhds hz)
  let Φ (p : X × ℝ) : B × ℝ := (u p.1, p.2)
  have hca : ContinuousAt (fun p : X × ℝ ↦ u p.1) (a, 0) :=
    hu.self_of_nhds.continuousAt.comp (f := Prod.fst) (x := (a, (0 : ℝ))) continuousAt_fst
  have htend : Tendsto Φ (𝓝 (a, 0)) (𝓝 (u a, 0)) :=
    (hca.prodMk continuousAt_snd).tendsto
  have huf : ∀ᶠ p : X × ℝ in 𝓝 (a, 0), ContDiffAt ℝ ∞ u p.1 :=
    (continuous_fst.tendsto (a, (0 : ℝ))).eventually hu
  have hU' : ∀ᶠ p : X × ℝ in 𝓝 (a, 0), p.1 ∈ U :=
    (continuous_fst.tendsto (a, (0 : ℝ))).eventually hU
  refine ⟨R ∘ Φ, ?_, ?_⟩
  · filter_upwards [htend.eventually hR, huf] with p hRp hup
    exact hRp.comp p ((hup.comp p contDiffAt_fst).prodMk contDiffAt_snd)
  · filter_upwards [hU', huf, htend.eventually hR, htend.eventually hloc.eventually_nhds]
      with p hpU hup hRp hnear
    intro hpK
    have hback : e.symm (u p.1) = ⟨p.1, hpK⟩ := by
      rw [← heu ⟨p.1, hpK⟩]
      exact e.left_inv (hsrc hpU)
    have hp := hnear.self_of_nhds
    change f (e.symm (u p.1)) p.2 = p.2 ^ n * R (Φ p) ∧
      (ρ (e.symm (u p.1)).val = 0 → p.2 ≠ 0 → f (e.symm (u p.1)) p.2 = 0 ∧
        fderiv ℝ (fun y ↦ f (e.symm y) p.2) (u p.1) = 0) at hp
    rw [hback] at hp
    refine ⟨hp.1, ?_⟩
    intro hρ ht
    obtain ⟨hv, hd⟩ := hp.2 hρ ht
    have hpow := pow_ne_zero n ht
    refine ⟨(mul_eq_zero.mp (hp.1.symm.trans hv)).resolve_left hpow, ?_⟩
    let r (y : B) := R (y, p.2)
    have heq : (fun y ↦ f (e.symm y) p.2) =ᶠ[𝓝 (u p.1)] p.2 ^ n • r := by
      have hs : Tendsto (fun y : B ↦ (y, p.2)) (𝓝 (u p.1)) (𝓝 (Φ p)) :=
        (continuous_id.prodMk continuous_const).continuousAt.tendsto
      filter_upwards [hs.eventually hnear] with y hy
      exact hy.1
    have hrzero : fderiv ℝ r (u p.1) = 0 := by
      have he := heq.fderiv_eq (𝕜 := ℝ)
      rw [hd, fderiv_const_smul_field] at he
      exact (smul_eq_zero_iff_right hpow).mp he.symm
    have hr : DifferentiableAt ℝ r (u p.1) :=
      (hRp.comp (u p.1) (f := fun y : B ↦ (y, p.2)) (by fun_prop)).differentiableAt (by simp)
    change fderiv ℝ (r ∘ u) p.1 = 0
    rw [fderiv_comp _ hr (hup.differentiableAt (by simp)), hrzero]
    exact ContinuousLinearMap.zero_comp _

end Hopf.Ambient.Reduction
