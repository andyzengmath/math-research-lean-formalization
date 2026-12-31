module

public import GlobalResolutions.IgusaApproximation
public import GlobalResolutions.IgusaGerm

@[expose] public section

/-!
# Stabilization after affine substitution

The comparison is made in the parameter space of the substitution.
A coincidence of affine pieces can occupy that whole space, in which
case the one-sided cutoff gives exact agreement at the tie.
-/

open Filter MeasureTheory
open scoped Topology

noncomputable section

namespace GlobalResolutions.Kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} {d : ℕ}

namespace Igusa

/-- The original function has finite affine pieces. The approximants
eventually have the same germ almost everywhere. -/
private def Stable (μ : Measure E) (f : E → ℝ) (F : ℕ → E → ℝ) : Prop :=
  AffinePieces μ f ∧ ∀ᵐ x ∂μ, ∀ᶠ n in atTop, F n =ᶠ[𝓝 x] f

variable {f g : E → ℝ} {F G : ℕ → E → ℝ}

private theorem Stable.fixed (hf : AffinePieces μ f) :
    Stable μ f (fun _ => f) :=
  ⟨hf, Eventually.of_forall fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

private theorem Stable.max (hf : Stable μ f F) (hg : Stable μ g G) :
    Stable μ (fun x => max (f x) (g x)) (fun n x => smoothMax n (F n x) (G n x)) := by
  refine ⟨hf.1.max hg.1, ?_⟩
  have hc := hg.1.ae_cutoff hf.1 cutoff cutoff_of_nonpos cutoff_of_one_le
  filter_upwards [hf.2, hg.2, hc] with x hx hy h
  filter_upwards [hx, hy, h] with n hF hG he
  filter_upwards [hF, hG, he] with y hf' hg' he'
  simp only [smoothMax, hf', hg', he']
  rcases le_total (f y) (g y) with hle | hle
  · rw [max_eq_right (sub_nonneg.mpr hle), max_eq_right hle, add_sub_cancel]
  · rw [max_eq_left (sub_nonpos.mpr hle), max_eq_left hle, add_zero]

private theorem Stable.min (hf : Stable μ f F) (hg : Stable μ g G) :
    Stable μ (fun x => min (f x) (g x)) (fun n x => smoothMin n (F n x) (G n x)) := by
  refine ⟨hf.1.min hg.1, ?_⟩
  have hc := hf.1.ae_cutoff hg.1 cutoff cutoff_of_nonpos cutoff_of_one_le
  filter_upwards [hf.2, hg.2, hc] with x hx hy h
  filter_upwards [hx, hy, h] with n hF hG he
  filter_upwards [hF, hG, he] with y hf' hg' he'
  simp only [smoothMin, hf', hg', he']
  rcases le_total (f y) (g y) with hle | hle
  · rw [max_eq_left (sub_nonpos.mpr hle), min_eq_left hle, sub_zero]
  · rw [max_eq_right (sub_nonneg.mpr hle), min_eq_right hle, sub_sub_cancel]

private theorem stable_coordinate (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : ℝ × Times d) (L : E →L[ℝ] (ℝ × Times d)) (j : Fin (d + 1)) :
    Stable μ (fun x => coordinate (b + L x) j)
      (fun n x => smoothCoordinate n (b + L x) j) := by
  have hh : AffinePieces μ (fun x => heights (b + L x).2 j) := by
    cases j using Fin.lastCases with
    | last => simp [heights]
    | cast i =>
      simp only [heights, Fin.snoc_castSucc]
      exact AffinePieces.affine μ (b.2 i) ((ContinuousLinearMap.proj i :
        Times d →L[ℝ] ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (Times d)).comp L))
  have hr : AffinePieces μ (fun x => ramp (b + L x).1 j) := by
    have he : (fun x => ramp (b + L x).1 j) =
        fun x => ramp b.1 j + (-(((d : ℝ) + 1) •
          ((ContinuousLinearMap.fst ℝ ℝ (Times d)).comp L))) x := by
      funext x
      simp only [ramp, Prod.fst_add, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', smul_eq_mul]
      ring
    rw [he]
    exact AffinePieces.affine μ _ _
  have h := (Stable.fixed (AffinePieces.const μ 0)).max (Stable.fixed hr)
  simpa only [smoothMax, zero_add, sub_zero, coordinate, smoothCoordinate] using
    (Stable.fixed hh).min h

private theorem stable_theta (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : ℝ × Times d) (L : E →L[ℝ] (ℝ × Times d)) (i : Fin (d + 1)) :
    Stable μ (fun x => theta (b + L x) i)
      (fun n x => smoothTheta n (b + L x) i) := by
  let j (p : Option ℕ × E) := p.1.elim (max : ℝ → ℝ → ℝ) smoothMax
  let y (p : Option ℕ × E) :=
    p.1.elim (coordinate (b + L p.2)) (fun n => smoothCoordinate n (b + L p.2))
  have h := foldTail_induction (d := d)
    (fun h => Stable μ (fun x => h (none, x)) (fun n x => h (some n, x))) j y
    (fun k => stable_coordinate μ b L k) (fun _ _ hf hg => hf.max hg) i
  change Stable μ (fun x => foldTail max (coordinate (b + L x)) i) _ at h
  simp only [foldTail_max] at h
  exact h

end Igusa

open Igusa

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- At almost every point of any affine parameter space, all sufficiently
late smooth paths agree locally with the clipped path after substitution. -/
theorem smoothTheta_germ (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : ℝ × Times d) (L : E →L[ℝ] (ℝ × Times d)) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, (fun y => smoothTheta n (b + L y)) =ᶠ[𝓝 x]
      (fun y => theta (b + L y)) := by
  filter_upwards [ae_all_iff.mpr fun i => (stable_theta μ b L i).2] with x hx
  filter_upwards [eventually_all.mpr hx] with n hn
  filter_upwards [eventually_all.mpr hn] with y hy
  exact funext hy

end GlobalResolutions.Kernel
