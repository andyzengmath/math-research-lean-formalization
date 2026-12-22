module

public import GlobalResolutions.AffinePieces
public import GlobalResolutions.IgusaPath
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-!
# Differentiating the Chen–Igusa path

Each coordinate is a finite maximum of clipped affine functions of the
joint time and cube variables. Almost everywhere, its derivative is one
of finitely many linear maps.
-/

open MeasureTheory

noncomputable section

namespace GlobalResolutions.Kernel

open Igusa

variable {d : ℕ}

private theorem heights_affinePieces (j : Fin (d + 1)) :
    AffinePieces volume (fun w : ℝ × Times d => heights w.2 j) := by
  cases j using Fin.lastCases with
  | last => simp [heights]
  | cast i =>
    simp only [heights, Fin.snoc_castSucc]
    exact AffinePieces.linear volume ((ContinuousLinearMap.proj i : Times d →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (Times d)))

private theorem ramp_affinePieces (j : Fin (d + 1)) :
    AffinePieces volume (fun w : ℝ × Times d => ramp w.1 j) := by
  simpa only [ramp, sub_eq_add_neg, neg_apply, smul_apply, ContinuousLinearMap.coe_fst',
    smul_eq_mul] using
    AffinePieces.affine volume ((d : ℝ) + 1 - j.val)
      (-(((d : ℝ) + 1) • ContinuousLinearMap.fst ℝ ℝ (Times d)))

theorem theta_affinePieces (i : Fin (d + 1)) :
    AffinePieces volume (fun w : ℝ × Times d => theta w i) := by
  have : (volume : Measure (ℝ × Times d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact AffinePieces.sup' (Finset.Ici i) Finset.nonempty_Ici
    (f := fun j w => coordinate w j) fun j _ =>
      (heights_affinePieces j).min ((AffinePieces.const volume 0).max (ramp_affinePieces j))

/-- One finite set of slopes works for almost every pair `(t,z)`. -/
theorem theta_fderiv_finite (d : ℕ) :
    ∃ s : Finset ((ℝ × Times d) →L[ℝ] Times (d + 1)), ∀ᵐ x ∂volume,
      DifferentiableAt ℝ (theta (d := d)) x ∧ fderiv ℝ theta x ∈ s :=
  AffinePieces.ae_fderiv_pi (theta (d := d)) theta_affinePieces

theorem measurable_theta_fderiv (d : ℕ) : Measurable (fderiv ℝ (theta (d := d))) :=
  measurable_fderiv ℝ _

end GlobalResolutions.Kernel
