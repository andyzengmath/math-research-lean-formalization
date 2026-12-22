module

public import Submersion.Fiber.Endpoints
public import Submersion.Fiber.Rapid

/-!
# Uniform rapid decay with all parameter derivatives

Fourier analysis may be iterated. The existing weight in an
input family and the weight of the new integer frequency are
controlled simultaneously on each compact parameter set.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Fiber

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type}
  {w : ι → ℝ} {f : ι → E × ℝ → ℂ}

theorem Rapid.coefficients (h : Rapid w f) (K : Set E) (cp : IsCompact K) (k p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i n x, x ∈ K →
      w i ^ p * ‖iteratedFDeriv ℝ k (analyze n (f i)) x‖ ≤ C := by
  obtain ⟨C,hc,b⟩ := h.decay _ (cp.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))) k p
  refine ⟨C,hc,fun i n x hx ↦ ?_⟩
  have hw := pow_pos (h.pos i) p
  apply (le_div_iff₀' hw).mp
  apply analyze_bound (h.smooth i) _ _ _ (div_nonneg hc hw.le)
  exact fun _ ht ↦ (le_div_iff₀' hw).mpr (b _ _ ⟨hx,ht⟩)

theorem Rapid.powers (h : Rapid w f) (j : ∀ i, Joined (f i))
    (K : Set E) (cp : IsCompact K) (k p m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i n x, x ∈ K →
      w i ^ p * (freq n ^ m * ‖iteratedFDeriv ℝ k (analyze n (f i)) x‖) ≤ C := by
  induction m generalizing f with
  | zero => simpa only [pow_zero, one_mul] using h.coefficients K cp k p
  | succ m ih =>
    have d : Rapid w (fun i ↦ vertical (f i)) := h.differentiate (0,1)
    obtain ⟨C,hc,b⟩ := ih d fun i ↦ (j i).vertical (h.smooth i)
    obtain ⟨D,hd,z⟩ := h.coefficients K cp k p
    refine ⟨max C D, hc.trans (le_max_left _ _), fun i n x hx ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [freq] using (z i 0 x hx).trans (le_max_right C D)
    rw [pow_succ, mul_assoc (freq n ^ m)]
    have g := gain (h.smooth i) (j i) n hn x k
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left g (pow_nonneg (freq_pos n).le m))
      (pow_nonneg (h.pos i).le p)).trans ((b i n x hx).trans (le_max_left _ _))

theorem Rapid.analyze (h : Rapid w f) (j : ∀ i, Joined (f i)) :
    Rapid (fun a : ι × ℤ ↦ w a.1 * freq a.2)
      (fun a ↦ Fiber.analyze a.2 (f a.1)) := by
  refine ⟨fun a ↦ one_le_mul_of_one_le_of_one_le (h.one _) (freq_ge _),
    fun a ↦ smooth_analyze (h.smooth a.1) _, ?_⟩
  intro K cp k p
  obtain ⟨C,hc,b⟩ := h.powers j K cp k p p
  refine ⟨C,hc,fun a x hx ↦ ?_⟩
  rw [mul_pow, mul_assoc]
  exact b _ _ _ hx

theorem rapid_analyze {g : E × ℝ → ℂ} (s : ContDiff ℝ ∞ g) (j : Joined g) :
    Rapid freq (fun n ↦ analyze n g) := by
  have h := (single s).analyze (fun _ ↦ j)
  exact h.reindex (fun n ↦ ((),n)) freq_ge (by norm_num : (0:ℝ) ≤ 1) 1 (by simp)

end Submersion.Fiber
