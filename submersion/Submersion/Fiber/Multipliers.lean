module

public import Submersion.Fiber.Rapid
public import Submersion.Fiber.Modes

/-!
# Multiplication by smooth oscillatory factors

Any loss of k powers in the derivative of order k is absorbed
by rapid decay. The same estimate permits compact localization
in the parameter space.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Fiber

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type}
  {w : ι → ℝ} {f : ι → E → ℂ}

theorem Rapid.multiply (h : Rapid w f) {g : ι → E → ℂ} (sg : ∀ i, ContDiff ℝ ∞ (g i))
    (growth : ∀ K : Set E, IsCompact K → ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ i x, x ∈ K → ‖iteratedFDeriv ℝ k (g i) x‖ ≤ D * w i ^ k) :
    Rapid w (fun i x ↦ g i x * f i x) := by
  refine ⟨h.one, fun i ↦ (sg i).mul (h.smooth i), ?_⟩
  intro K cp k p
  choose D d gd using growth K cp
  choose C c fc using fun l ↦ h.decay K cp (k-l) (l+p)
  refine ⟨∑ l ∈ Finset.range (k+1), (k.choose l:ℝ) * D l * C l, ?_, fun i x hx ↦ ?_⟩
  · exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (mul_nonneg (by positivity) (d _)) (c _)
  have p0 := h.pos i
  have b := norm_iteratedFDeriv_mul_le (sg i) (h.smooth i) x (n := k) (by simp)
  refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ w i^p)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  calc
    _ ≤ w i ^ p * ((k.choose l:ℝ) * (D l * w i^l) *
        ‖iteratedFDeriv ℝ (k-l) (f i) x‖) := by gcongr; exact gd l i x hx
    _ = (k.choose l:ℝ) * D l * (w i^(l+p) * ‖iteratedFDeriv ℝ (k-l) (f i) x‖) := by
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (fc l i x hx) (mul_nonneg (by positivity) (d _))

theorem Rapid.localize (h : Rapid w f) {g : E → ℂ} (sg : ContDiff ℝ ∞ g) :
    Rapid w (fun i x ↦ g x * f i x) := by
  apply h.multiply (g := fun _ ↦ g) (fun _ ↦ sg)
  intro K cp k
  obtain ⟨D, d⟩ := cp.exists_bound_of_continuousOn
    (sg.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
  refine ⟨max D 0, le_max_right _ _, fun i x hx ↦ ?_⟩
  exact (d _ hx).trans ((le_max_left _ _).trans
    (le_mul_of_one_le_right (le_max_right _ _) (one_le_pow₀ (h.one i))))

theorem Rapid.modulate (h : Rapid w f) (L : E →L[ℝ] ℝ) (m : ι → ℤ)
    (le : ∀ i, freq (m i) ≤ 2 * w i) :
    Rapid w (fun i x ↦ wave (m i) (L x) * f i x) := by
  apply h.multiply (g := fun i ↦ wave (m i) ∘ L)
    (fun i ↦ (smooth_wave _).comp L.contDiff)
  intro K _ k
  refine ⟨(2 * Real.pi * 2)^k * ‖L‖^k, by positivity, fun i x _ ↦ ?_⟩
  rw [L.iteratedFDeriv_comp_right (smooth_wave _) x (by simp)]
  have t := (iteratedFDeriv ℝ k (wave (m i)) (L x)).norm_compContinuousLinearMap_le
    (fun _ ↦ L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_wave_jet] at t
  have b := (speed_le (m i)).trans (mul_le_mul_of_nonneg_left (le i) (by positivity))
  rw [← mul_assoc] at b
  have u := pow_le_pow_left₀ (norm_nonneg _) b k
  rw [mul_pow] at u
  rw [mul_right_comm _ (‖L‖^k)]
  exact t.trans (mul_le_mul_of_nonneg_right u (by positivity))

end Submersion.Fiber
