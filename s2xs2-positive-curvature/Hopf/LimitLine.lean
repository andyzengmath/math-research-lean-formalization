import Hopf.LimitExponential

/-!
# Radial lines and continuation of smooth paths
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

/-- The radial differential equation determines a curve from its derivative at zero. -/
theorem radial_line {w : ℝ → E} {v : E} (hz : w 0 = 0) (hd : HasDerivAt w v 0)
    (he : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ w s ∧ s • deriv w s = w s) :
    ∀ᶠ s in 𝓝 (0 : ℝ), w s = s • v := by
  let q (s : ℝ) := s⁻¹ • w s
  have lim : Tendsto q (𝓝[≠] 0) (𝓝 v) := by
    simpa [q, slope_fun_def, hz] using hd.tendsto_slope
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := he.exists_Ioo_subset
  have dq {s : ℝ} (hs : s ∈ Ioo a b) (hn : s ≠ 0) : HasDerivAt q 0 s := by
    obtain ⟨hw, heq⟩ := hab hs
    apply ((hasDerivAt_inv hn).fun_smul hw.hasDerivAt).congr_deriv
    rw [← heq, smul_smul, ← add_smul]
    convert zero_smul ℝ (deriv w s) using 2
    field_simp
    ring
  have side {u z : ℝ} {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[≠] 0)
      (hm : Ioo u z ∈ l) (h : ∀ y ∈ Ioo u z, HasDerivAt q 0 y)
      {s : ℝ} (hs : s ∈ Ioo u z) : q s = v := by
    have eq : ∀ᶠ y in l, q s = q y := by
      filter_upwards [hm] with y hy
      exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun x hx ↦ (h x hx).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ (h x hx).deriv) hs hy
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' eq) (lim.mono_left hl)
  filter_upwards [Ioo_mem_nhds ha hb] with s hs
  by_cases h : s = 0
  · simp [h, hz]
  suffices eq : q s = v by
    simpa [q, smul_smul, h] using congrArg (s • ·) eq
  rcases lt_or_gt_of_ne h with hn | hp
  · exact side (nhdsLT_le_nhdsNE _) (Ioo_mem_nhdsLT ha)
      (fun x hx ↦ dq ⟨hx.1, hx.2.trans hb⟩ hx.2.ne) ⟨hs.1, hn⟩
  · exact side (nhdsGT_le_nhdsNE _) (Ioo_mem_nhdsGT hb)
      (fun x hx ↦ dq ⟨ha.trans hx.1, hx.2⟩ hx.1.ne') ⟨hp, hs.2⟩

/-- The path agrees locally with the radial map based at its current position and velocity. -/
def Follows (t : ℝ) (c : ℝ → E) : Prop :=
  ∀ r : ℝ, ∀ᶠ s in 𝓝 (0 : ℝ), c (r + s) = shoot t (c r) (s • deriv c r)

/-- Two smooth paths following the same radial map agree if their initial data agree. -/
theorem same_path {t : ℝ} {c d : ℝ → E}
    (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) (h₁ : Follows t c) (h₂ : Follows t d)
    (h₃ : c 0 = d 0) (h₄ : deriv c 0 = deriv d 0) : c = d := by
  let S := {r | c r = d r ∧ deriv c r = deriv d r}
  have hclosed : IsClosed S := (isClosed_eq hc.continuous hd.continuous).inter
    (isClosed_eq (hc.continuous_deriv (by simp)) (hd.continuous_deriv (by simp)))
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.2
    rintro r ⟨hp, hv⟩
    have shifted : ∀ᶠ s in 𝓝 (0 : ℝ), c (r + s) = d (r + s) := by
      filter_upwards [h₁ r, h₂ r] with s hs ht
      rw [hs, ht, hp, hv]
    have back : Tendsto (fun y : ℝ ↦ y - r) (𝓝 r) (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.mpr tendsto_id
    have eq : c =ᶠ[𝓝 r] d := by
      filter_upwards [back.eventually shifted] with y hy
      simpa only [add_comm r, sub_add_cancel] using hy
    exact eq.and eq.deriv
  have hall : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h₃, h₄⟩
  funext r
  have hr : r ∈ S := hall.symm ▸ mem_univ r
  exact hr.1

end Hopf.Ambient.Cheeger.Parametric.Comparison
