import Hopf.CheegerCalculus
import Hopf.CheegerComplement

/-!
# Simultaneous smooth coordinates for regular equations
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The first coordinates are the given equations. The remaining coordinates fix
their linearized kernel at the center. -/
theorem straighten {a : X} {G : X → Y} (h : ∀ᶠ q in 𝓝 a, ContDiffAt ℝ ∞ G q) (hz : G a = 0)
    (hs : Function.Surjective (fderiv ℝ G a)) {K : Submodule ℝ X}
    (hk : LinearMap.ker (fderiv ℝ G a).toLinearMap = K) :
    ∃ e : OpenPartialHomeomorph X (Y × K), a ∈ e.source ∧ e a = 0 ∧
      (∀ q, (e q).1 = G q) ∧ (∀ᶠ q in 𝓝 a, ContDiffAt ℝ ∞ e q) ∧
      (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ e.symm y) ∧
      ∀ v : K, fderiv ℝ e a v.val = (0,v) := by
  obtain ⟨V,hV,hK⟩ := complete_derivative _ hs _ hk
  let P : X →L[ℝ] K := (ContinuousLinearMap.snd ℝ Y K).comp V.toContinuousLinearMap
  let f (q : X) := (G q, P q - P a)
  have hd : HasFDerivAt f V.toContinuousLinearMap a := by
    have d := (h.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.prodMk
      (P.hasFDerivAt.sub_const (P a))
    have eq : (fderiv ℝ G a).prod P = V.toContinuousLinearMap :=
      ContinuousLinearMap.ext fun v ↦ Prod.ext (hV v).symm rfl
    exact eq ▸ d
  have hf : ∀ᶠ q in 𝓝 a, ContDiffAt ℝ ∞ f q :=
    h.mono fun _ hg ↦ hg.prodMk (P.contDiff.contDiffAt.sub contDiffAt_const)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := hf.self_of_nhds.toOpenPartialHomeomorph f hd hn
  have he : a ∈ e.source := hf.self_of_nhds.mem_toOpenPartialHomeomorph_source hd hn
  have h0 : e a = 0 := Prod.ext hz (sub_self _)
  refine ⟨e, he, h0, fun _ ↦ rfl, hf, ?_, ?_⟩
  · have hi : (fderiv ℝ f a).IsInvertible := ⟨V, hd.fderiv.symm⟩
    have ok := (hf.self_of_nhds.continuousAt_fderiv (by simp)).eventually hi.eventually_nhds
    have h₁ : 0 ∈ e.target := h0 ▸ e.map_source he
    have h₂ : Tendsto e.symm (𝓝 0) (𝓝 a) := by
      simpa only [ContinuousAt, ← h0, e.left_inv he] using e.continuousAt_symm h₁
    filter_upwards [e.open_target.eventually_mem h₁, h₂.eventually (hf.and ok)] with y hy hh
    obtain ⟨W,hw⟩ := hh.2
    have df : HasFDerivAt f W.toContinuousLinearMap (e.symm y) := by
      rw [hw]
      exact (hh.1.differentiableAt (by simp)).hasFDerivAt
    exact e.contDiffAt_symm hy df hh.1
  · intro v
    change fderiv ℝ f a v.val = _
    rw [hd.fderiv]
    exact hK v

end Hopf.Ambient.Cheeger.Parametric
