module

public import GlobalResolutions.IgusaApproximation

@[expose] public section

/-!
# Uniform control of the smooth paths

The cutoff has one Lipschitz constant for all transition widths.
Affine functions, sums, differences and composition with the cutoff
therefore give dimensionwise bounds for every approximating path.
-/

open scoped ContDiff NNReal

noncomputable section

namespace GlobalResolutions.Kernel

variable {d : ℕ}

namespace Igusa

private def Controlled (f : ℕ → ℝ × Times d → ℝ) : Prop :=
  (∀ n, ContDiff ℝ ∞ (f n)) ∧ ∃ C : ℝ≥0, ∀ n, LipschitzWith C (f n)

variable {f g : ℕ → ℝ × Times d → ℝ}

private theorem Controlled.affine (b : ℝ) (L : ℝ × Times d →L[ℝ] ℝ) :
    Controlled fun _ w => b + L w :=
  ⟨fun _ => contDiff_const.add L.contDiff, 0 + ‖L‖₊,
    fun _ => (LipschitzWith.const b).add L.lipschitzWith⟩

private theorem Controlled.add (hf : Controlled f) (hg : Controlled g) :
    Controlled fun n w => f n w + g n w := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨fun n => (hf.1 n).add (hg.1 n), C + D, fun n => (hC n).add (hD n)⟩

private theorem Controlled.sub (hf : Controlled f) (hg : Controlled g) :
    Controlled fun n w => f n w - g n w := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨fun n => (hf.1 n).sub (hg.1 n), C + D, fun n => (hC n).sub (hD n)⟩

private theorem Controlled.clip (hf : Controlled f) :
    Controlled fun n w => cutoff n (f n w) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := lipschitz_cutoff
  exact ⟨fun n => (contDiff_cutoff n).comp (hf.1 n), D * C, fun n => (hD n).comp (hC n)⟩

private theorem controlled_heights (j : Fin (d + 1)) :
    Controlled fun _ (w : ℝ × Times d) => heights w.2 j := by
  cases j using Fin.lastCases with
  | last =>
    simpa [heights] using Controlled.affine (d := d) 1 0
  | cast i =>
    simpa [heights] using Controlled.affine 0 ((ContinuousLinearMap.proj i :
      Times d →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (Times d)))

private theorem controlled_ramp (j : Fin (d + 1)) :
    Controlled fun _ (w : ℝ × Times d) => ramp w.1 j := by
  simpa only [ramp, sub_eq_add_neg, neg_apply, smul_apply, ContinuousLinearMap.coe_fst',
    smul_eq_mul] using
    Controlled.affine ((d : ℝ) + 1 - j.val)
      (-(((d : ℝ) + 1) • ContinuousLinearMap.fst ℝ ℝ (Times d)))

private theorem controlled_theta (i : Fin (d + 1)) :
    Controlled fun n w => smoothTheta n w i := by
  refine foldTail_induction (α := ℕ × (ℝ × Times d))
    (fun h => Controlled (fun n w => h (n, w)))
    (fun p => smoothMax p.1) (fun p => smoothCoordinate p.1 p.2) ?_ ?_ i
  · intro j
    have h := controlled_heights j
    exact h.sub (h.sub (controlled_ramp j).clip).clip
  · intro _ _ hf hg
    exact hf.add (hg.sub hf).clip

end Igusa

open Igusa

theorem contDiff_smoothTheta (d n : ℕ) :
    ContDiff ℝ ∞ (smoothTheta (d := d) n) :=
  contDiff_pi.mpr fun i => (controlled_theta i).1 n

theorem lipschitz_smoothTheta (d : ℕ) :
    ∃ C : ℝ≥0, ∀ n, LipschitzWith C (smoothTheta (d := d) n) := by
  choose C hC using fun i : Fin (d + 1) => (controlled_theta i).2
  refine ⟨Finset.univ.sup C, fun n x y => edist_pi_le_iff.mpr fun i => ?_⟩
  exact ((hC i n).weaken (Finset.le_sup (f := C) (Finset.mem_univ i))) x y

/-- The same bound works at every point, including on the faces. -/
theorem bounded_fderiv_smoothTheta (d : ℕ) :
    ∃ C : ℝ≥0, ∀ n (w : ℝ × Times d), ‖fderiv ℝ (smoothTheta n) w‖ ≤ (C : ℝ) := by
  obtain ⟨C, hC⟩ := lipschitz_smoothTheta d
  exact ⟨C, fun n _ => norm_fderiv_le_of_lipschitz ℝ (hC n)⟩

end GlobalResolutions.Kernel
