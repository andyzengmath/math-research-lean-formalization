module

public import GlobalResolutions.TwistTopDerivative
public import GlobalResolutions.TwistIntegrable

@[expose] public section

/-!
# External derivatives inside the original homogeneous integral

Apply differentiation on the closed parameter chart before discarding
any zero-form slot. Such a term vanishes on one conull set for the whole
parameter family. The matrix and insertion exponents are constant in the
external variables.
-/

open Filter MeasureTheory Set

noncomputable section

namespace GlobalResolutions.Kernel.Twist

open TimeShuffle

variable {I E A : Type*} {N d : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {P : Set E}
    (f : Components I E A d)
    (hf : LocalCoefficients (r := fun a : I × Fin (d + 1) => a.2.val) P (positiveForm f))
    (hP : UniqueDiffOn ℝ P) (l : Fin N → I) (a : Fin N → Fin (d + 2))
    {x : E}

include hf hP in
theorem raw_derivatives (b v : ℕ) (hx : x ∈ P) :
    let g := Raw.topValue (q := fun i => (a i).val) (fun i => f (l i) (a i)) b
    Integrable (fun t => iteratedFDerivWithin ℝ v (fun y => g y t) P x) (measure N d) ∧
    iteratedFDerivWithin ℝ v (fun y => ∫ t, g y t ∂measure N d) P x =
      ∫ t, iteratedFDerivWithin ℝ v (fun y => g y t) P x ∂measure N d := by
  by_cases hp : ∀ i, a i ≠ 0
  · obtain ⟨r, rfl⟩ : ∃ r : Fin N → Fin (d + 1), a = fun i => (r i).succ :=
      ⟨fun i => (a i).pred (hp i), funext fun i => (Fin.succ_pred _ _).symm⟩
    have he : Raw.topValue (q := fun i => (r i).succ.val)
        (fun i => f (l i) (r i).succ) b =
        topValue (r := fun a : I × Fin (d + 1) => a.2.val)
          (positiveForm f) (fun i => (l i, r i)) b := by
      funext y t
      exact Raw.topValue_succ (r := fun a : I × Fin (d + 1) => a.2.val)
        (positiveForm f) (fun i => (l i, r i)) b y t
    rw [he]
    exact top_derivatives (positiveForm f) hf hP (fun i => (l i, r i)) b v hx
  · obtain ⟨i, hi⟩ := not_forall_not.mp hp
    intro g
    have hz : ∀ᵐ t ∂measure N d, ∀ y, g y t = 0 :=
      Raw.topValue_ae_zero (q := fun j => (a j).val) (fun j => f (l j) (a j))
        i (congrArg Fin.val hi) b
    have hv : (fun t => iteratedFDerivWithin ℝ v (fun y => g y t) P x) =ᵐ[measure N d] 0 := by
      filter_upwards [hz] with t ht
      have he : (fun y => g y t) = 0 := funext ht
      rw [he, iteratedFDerivWithin_zero]
      rfl
    have hI : (fun y => ∫ t, g y t ∂measure N d) = 0 :=
      funext fun y => integral_eq_zero_of_ae (hz.mono fun _ ht => ht y)
    refine ⟨(integrable_zero _ _ _).congr hv.symm, ?_⟩
    rw [hI, iteratedFDerivWithin_zero, integral_eq_zero_of_ae hv]
    rfl

omit [FiniteDimensional ℝ E] [CompleteSpace A] in
private theorem derivative_sign (s : ℤ) (u : E → A) (v : ℕ)
    (hP : UniqueDiffOn ℝ P) (hx : x ∈ P) :
    iteratedFDerivWithin ℝ v (fun y => (-1 : ℝ) ^ s • u y) P x =
      (-1 : ℝ) ^ s • iteratedFDerivWithin ℝ v u P x := by
  rw [neg_one_zpow_eq_ite]
  split
  · simp only [one_smul]
  · simp only [neg_smul, one_smul]
    exact iteratedFDerivWithin_neg_apply hP hx

include hf hP in
/-- All parameter derivatives of a signed contribution, in the original
form-degree variables and with the unsuspended exponents. -/
theorem rawTerm_derivatives (m : Fin N → ℤ) (χ : ℤ) (v : ℕ) (hx : x ∈ P) :
    iteratedFDerivWithin ℝ v (rawTerm f l m χ a) P x =
      (-1 : ℝ) ^ χ •
        (-1 : ℝ) ^ (∑ i, ∑ j ∈ Finset.Ioi i, (m i - (a i).val) * (a j).val) •
          ∫ t, iteratedFDerivWithin ℝ v (fun y =>
            Raw.topValue (q := fun i => (a i).val) (fun i => f (l i) (a i))
              (∑ i, (a i).val) y t) P x ∂measure N d := by
  unfold rawTerm
  rw [derivative_sign _ _ _ hP hx, derivative_sign _ _ _ hP hx]
  rw [(raw_derivatives f hf hP l a (∑ i, (a i).val) v hx).2]

end GlobalResolutions.Kernel.Twist
