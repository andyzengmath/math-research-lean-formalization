module

public import Submersion.Fiber.Index
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Complex.Basic

/-!
# Rapidly decreasing smooth coefficient families

Decay is tested on every compact set of parameters in every
Fréchet derivative. A polynomial change of weight preserves it.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Fiber

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι κ : Type}

structure Rapid (w : ι → ℝ) (f : ι → E → ℂ) : Prop where
  one : ∀ i, 1 ≤ w i
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  decay : ∀ (K : Set E), IsCompact K → ∀ k p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ i x, x ∈ K → (w i)^p * ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C

variable {w : ι → ℝ} {v : κ → ℝ} {f : ι → E → ℂ}

theorem Rapid.pos (h : Rapid w f) (i) : 0 < w i := zero_lt_one.trans_le (h.one i)

theorem single {g : E → ℂ} (s : ContDiff ℝ ∞ g) :
    Rapid (fun _ : Unit ↦ 1) (fun _ ↦ g) := by
  refine ⟨fun _ ↦ le_rfl, fun _ ↦ s, ?_⟩
  intro K cp k p
  obtain ⟨C, hC⟩ := cp.exists_bound_of_continuousOn
    (s.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun _ x hx ↦ ?_⟩
  rw [one_pow, one_mul]
  exact (hC x hx).trans (le_max_left _ _)

theorem Rapid.reindex (h : Rapid w f) (e : κ → ι) (hv : ∀ j, 1 ≤ v j)
    {D : ℝ} (pD : 0 ≤ D) (r : ℕ) (le : ∀ j, v j ≤ D * w (e j)^r) :
    Rapid v (fun j ↦ f (e j)) := by
  refine ⟨hv, fun j ↦ h.smooth (e j), ?_⟩
  intro K cp k p
  obtain ⟨C, hc, b⟩ := h.decay K cp k (r*p)
  refine ⟨D^p*C, by positivity, fun j x hx ↦ ?_⟩
  have l := pow_le_pow_left₀ (zero_le_one.trans (hv j)) (le j) p
  rw [mul_pow, ← pow_mul] at l
  exact (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (b _ _ hx) (by positivity)))

theorem Rapid.comp (h : Rapid w f) (L : F →L[ℝ] E) :
    Rapid w (fun i ↦ f i ∘ L) := by
  refine ⟨h.one, fun i ↦ (h.smooth i).comp L.contDiff, ?_⟩
  intro K cp k p
  obtain ⟨C, hc, b⟩ := h.decay _ (cp.image L.continuous) k p
  refine ⟨C * ‖L‖^k, by positivity, fun i x hx ↦ ?_⟩
  rw [L.iteratedFDeriv_comp_right (h.smooth i) x (by simp)]
  have t := (iteratedFDeriv ℝ k (f i) (L x)).norm_compContinuousLinearMap_le
    (fun _ ↦ L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at t
  refine (mul_le_mul_of_nonneg_left t (pow_nonneg (h.pos i).le _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (b _ _ (mem_image_of_mem _ hx)) (by positivity)

theorem Rapid.differentiate (h : Rapid w f) (u : E) :
    Rapid w (fun i x ↦ fderiv ℝ (f i) x u) := by
  refine ⟨h.one, fun i ↦ ((h.smooth i).fderiv_right (by simp)).clm_apply contDiff_const, ?_⟩
  intro K cp k p
  obtain ⟨C, hc, b⟩ := h.decay K cp (k+1) p
  refine ⟨‖u‖ * C, by positivity, fun i x hx ↦ ?_⟩
  have t := norm_iteratedFDeriv_clm_apply_const (c := u) (N := ∞) (n := k) (x := x)
    ((h.smooth i).fderiv_right (by simp)).contDiffAt (by simp)
  rw [norm_iteratedFDeriv_fderiv] at t
  refine (mul_le_mul_of_nonneg_left t (pow_nonneg (h.pos i).le _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (b _ _ hx) (norm_nonneg _)

end Submersion.Fiber
