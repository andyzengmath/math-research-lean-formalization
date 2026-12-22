module

public import GlobalResolutions.AffineFlatCorrection
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Curry

@[expose] public section

/-!
# Relative two-forms in affine integration

Read a continuous alternating two-form as a continuous bilinear map.
The exterior derivative uses Mathlib's alternating sum with the relative
derivative taken on the simplex.
-/

open Set ContinuousAlternatingMap

noncomputable section

namespace GlobalResolutions.Affine

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev TwoForm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V → V [⋀^Fin 2]→L[ℝ] ℝ

/-- Currying the first direction leaves an ordinary continuous linear functional. -/
def twoSlots : (V [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
  let e : (V →L[ℝ] ℝ) ≃ₗᵢ[ℝ] V [⋀^Fin 1]→L[ℝ] ℝ := ofSubsingletonLIE (0 : Fin 1)
  ((ContinuousLinearMap.compL ℝ V (V [⋀^Fin 1]→L[ℝ] ℝ) (V →L[ℝ] ℝ))
    e.symm.toLinearIsometry.toContinuousLinearMap).comp
      (curryLeftLI (n := 1)).toContinuousLinearMap

theorem twoSlots_apply (B : V [⋀^Fin 2]→L[ℝ] ℝ) (v w : V) :
    twoSlots B v w = B ![v, w] := by
  change B (Fin.cons v (fun _ : Fin 1 => w)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem twoSlots_diag (B : V [⋀^Fin 2]→L[ℝ] ℝ) (v : V) : twoSlots B v v = 0 := by
  rw [twoSlots_apply]
  exact B.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

theorem twoSlots_swap (B : V [⋀^Fin 2]→L[ℝ] ℝ) (v w : V) :
    twoSlots B w v = -twoSlots B v w := by
  have h := twoSlots_diag B (v + w)
  rw [map_add, map_add] at h
  change twoSlots B v v + twoSlots B w v + (twoSlots B v w + twoSlots B w w) = 0 at h
  exact eq_neg_of_add_eq_zero_left (by simpa only [twoSlots_diag, zero_add, add_zero] using h)

/-- Evaluate dβ on three fixed directions. The middle slot has negative sign. -/
theorem exterior_two_eval (D : V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ) (u v w : V) :
    alternatizeUncurryFin D ![u, v, w] =
      twoSlots (D u) v w - twoSlots (D v) u w + twoSlots (D w) u v := by
  have e₀ : (0 : Fin 3).removeNth ![u, v, w] = ![v, w] := by
    funext i
    fin_cases i <;> rfl
  have e₁ : (1 : Fin 3).removeNth ![u, v, w] = ![u, w] := by
    funext i
    fin_cases i <;> rfl
  have e₂ : (2 : Fin 3).removeNth ![u, v, w] = ![u, v] := by
    funext i
    fin_cases i <;> rfl
  rw [alternatizeUncurryFin_apply, Fin.sum_univ_three]
  simp [e₀, e₁, e₂, twoSlots_apply, sub_eq_add_neg]

/-- Regard a scalar one-form as a field of alternating maps on one slot. -/
def alternatingOne (u : OneForm V) (z : V) : V [⋀^Fin 1]→L[ℝ] ℝ :=
  ofSubsingleton ℝ V ℝ (0 : Fin 1) (u z)

theorem exterior_one_eval {S : Set V} {z : V} {u : OneForm V}
    (hu : DifferentiableWithinAt ℝ u S z) (hz : UniqueDiffWithinAt ℝ S z) (v w : V) :
    extDerivWithin (alternatingOne u) S z ![v, w] = curl S u z v w := by
  let e : (V →L[ℝ] ℝ) →L[ℝ] V [⋀^Fin 1]→L[ℝ] ℝ :=
    (ofSubsingletonLIE (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap
  have hd : fderivWithin ℝ (alternatingOne u) S z =
      e.comp (fderivWithin ℝ u S z) :=
    (e.hasFDerivAt.comp_hasFDerivWithinAt z hu.hasFDerivWithinAt).fderivWithin hz
  rw [extDerivWithin, hd, alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
  change fderivWithin ℝ u S z v w + -fderivWithin ℝ u S z w v = _
  exact (sub_eq_add_neg _ _).symm

theorem exterior_one_eq {S : Set V} {z : V} {u : OneForm V} {β : TwoForm V}
    (hu : DifferentiableWithinAt ℝ u S z) (hz : UniqueDiffWithinAt ℝ S z)
    (h : ∀ v w, curl S u z v w = β z ![v, w]) :
    extDerivWithin (alternatingOne u) S z = β z := by
  ext v
  have he : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [he, exterior_one_eval hu hz, h]

end GlobalResolutions.Affine