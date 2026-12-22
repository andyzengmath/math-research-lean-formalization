module

public import Submersion.Factorization.Density.Deflate
public import Submersion.Factorization.Density.Mollify
public import Submersion.Factorization.Density.Uniform

/-!
# Exact smooth approximation away from deep zeros

After removing a common polynomial, renormalize a convolution by its
length. Joint regularity at parameter zero gives the required control
of all derivatives through the specified order.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Density

theorem energy_nonneg (v : Two) (x : ℝ) : 0 ≤ energy v x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem approx {m M : ℕ} {K : Set ℝ} (c : IsCompact K)
    {v : Two} (s : ∀ i, ContDiff ℝ (↑(m+M)) (v i)) (sm : ContDiff ℝ ∞ (energy v))
    (off : ∀ z ∈ K, ¬ Deep (energy v) M z) {ε : ℝ} (pos : 0 < ε) :
    ∃ h : Two, (∀ i, ∀ x ∈ K, ContDiffAt ℝ ∞ (h i) x) ∧
      (∀ x ∈ K, energy h x = energy v x) ∧
      ∀ i, ∀ x ∈ K, ∀ j ≤ m, ‖iteratedDeriv j (h i) x - iteratedDeriv j (v i) x‖ ≤ ε := by
  obtain ⟨d, p, sd, sp, ep, hp, val⟩ := deflate c s sm off
  let u (e : ℝ) : Two := fun i ↦ average (p i) e
  have u0 : u 0 = p := funext fun i ↦ average_zero (p i)
  have su (i) : ContDiff ℝ m (fun z : ℝ × ℝ ↦ u z.1 i z.2) := average_joint (sp i)
  let D (z : ℝ × ℝ) := energy (u z.1) z.2
  have sD : ContDiff ℝ m D := ContDiff.sum fun i _ ↦ (su i).pow 2
  let U := {z : ℝ × ℝ | energy p z.2 ≠ 0 ∧ D z ≠ 0}
  have op : IsOpen U := (isOpen_ne_fun (ep.continuous.comp continuous_snd)
    continuous_const).inter (isOpen_ne_fun sD.continuous continuous_const)
  have inc (x) (hx : x ∈ K) : (0,x) ∈ U := by
    exact ⟨hp x hx, by simpa only [D, u0] using hp x hx⟩
  let W (i : Fin 2) (z : ℝ × ℝ) :=
    d z.2 * √(energy p z.2 / D z) * u z.1 i z.2
  have sW (i) : ContDiffOn ℝ m (W i) U := by
    have a : ContDiff ℝ m (fun z : ℝ × ℝ ↦ d z.2) := (sd.of_le (by simp)).comp contDiff_snd
    have b : ContDiff ℝ m (fun z : ℝ × ℝ ↦ energy p z.2) :=
      (ep.of_le (by simp)).comp contDiff_snd
    exact (a.contDiffOn.mul (((b.contDiffOn (s := U)).div sD.contDiffOn
      (fun _ h ↦ h.2)).sqrt fun _ h ↦ div_ne_zero h.1 h.2)).mul (su i).contDiffOn
  have eq (i x) (hx : (0,x) ∈ U) : W i (0,x) = v i x := by
    simp only [W, D, u0, div_self (show energy p x ≠ 0 from hx.1),
      Real.sqrt_one, mul_one, val]
  have near : ∀ᶠ e in 𝓝 (0:ℝ), ∀ i, ∀ x ∈ K, ∀ j ≤ m,
      ‖iteratedDeriv j (fun t ↦ W i (e,t)) x - iteratedDeriv j (v i) x‖ ≤ ε :=
    eventually_all.mpr fun i ↦ close_derivatives c op inc (sW i)
      ((s i).of_le (by exact_mod_cast Nat.le_add_right m M)) (eq i) pos
  have punctured : ∀ᶠ e in 𝓝[≠] (0:ℝ), e ≠ 0 := self_mem_nhdsWithin
  obtain ⟨e, ne, ok, he⟩ := (punctured.and
    (eventually_nhdsWithin_of_eventually_nhds ((tubes c op inc).and near))).exists
  let h : Two := fun i t ↦ W i (e,t)
  refine ⟨h, ?_, ?_, he⟩
  · have smooth (i) : ContDiff ℝ ∞ (u e i) := average_smooth (sp i).continuous ne
    have E : ContDiff ℝ ∞ (energy (u e)) := ContDiff.sum fun i _ ↦ (smooth i).pow 2
    intro i x hx
    have nz : energy (u e) x ≠ 0 := (ok x hx).2
    exact (sd.contDiffAt.mul ((ep.contDiffAt.div E.contDiffAt nz).sqrt
      (div_ne_zero (hp x hx) nz))).mul (smooth i).contDiffAt
  · intro x hx
    have nz : energy (u e) x ≠ 0 := (ok x hx).2
    rw [energy_scale (w := p) (c := d x) (fun i ↦ val i x),
      energy_scale (v := h) (w := u e) (c := d x * √(energy p x / energy (u e) x))
        (fun _ ↦ rfl), mul_pow,
      Real.sq_sqrt (div_nonneg (energy_nonneg _ _) (energy_nonneg _ _)),
      mul_assoc, div_mul_cancel₀ _ nz]

end Submersion.Factorization.Density
