module

public import GlobalResolutions.BarSuspension
public import GlobalResolutions.Sign
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# The sign of a normalized cut

Subtract the bare signs of the two factors and the ordinary graded cup
sign to isolate the exponent for splitting the morphism word.
-/

namespace GlobalResolutions.Kernel.Bar

variable {k : ℕ} (m : Fin k → ℤ) (a : Fin (k + 1))

/-- The prefix of arity k − a sees its morphisms with all bare weights
increased by a. The suffix keeps its original weights. -/
theorem bare_split :
    bare m = bare (frontDegrees m a) + bare (backDegrees m a) +
      (a.val : ℤ) * (outputDegree (frontDegrees m a) - 1) := by
  have h : a.val + (k - a.val) = k := by omega
  have e := (Equiv.sum_comp (finCongr h) (fun i => (i.val : ℤ) * (m i - 1))).symm
  rw [Fin.sum_univ_add] at e
  calc
    bare m = bare (backDegrees m a) +
        ∑ i : Fin (k - a.val), ((i.val : ℤ) + a.val) * (frontDegrees m a i - 1) := by
      refine e.trans (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_))
      have hi : finCongr h (Fin.natAdd a.val i) =
          (⟨i.val + a.val, by omega⟩ : Fin k) := Fin.ext (Nat.add_comm _ _)
      rw [hi]
      simp only [frontDegrees, Nat.cast_add]
    _ = _ := by
      simp only [outputDegree, add_sub_cancel_left, bare, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
      abel

/-- The remaining exponent on the product of two ordinary Taylor series.
The graded cup itself accounts for the simplex split. -/
def cutExponent : ℤ :=
  (1 - (a.val : ℤ)) * (outputDegree (frontDegrees m a) - 1)

theorem cutSign_normalized (r s : ℕ) :
    -((-1 : ℝ) ^ cutSign m a r s) =
      (-1 : ℝ) ^ cutExponent m a *
        (-1 : ℝ) ^ ((outputDegree (frontDegrees m a) - r) * s) := by
  have e : cutSign m a r s =
      (bare m + bare m) + cutExponent m a + 1 +
        (outputDegree (frontDegrees m a) - r) * s := by
    have h := bare_split m a
    dsimp only [cutSign, cutExponent]
    rw [sub_mul 1, one_mul]
    omega
  have hn : (-1 : ℝ) ≠ 0 := by simp
  rw [e, zpow_add₀ hn, zpow_add₀ hn, zpow_add₀ hn, zpow_add₀ hn (bare m) (bare m),
    ← mul_zpow]
  simp

theorem cutExponent_source :
    cutExponent m 0 = outputDegree (frontDegrees m 0) - 1 := by
  simp [cutExponent]

theorem cutExponent_target :
    cutExponent m (Fin.last k) = 0 := by
  have hempty : IsEmpty (Fin (k - (Fin.last k).val)) := by simp
  simp [cutExponent, outputDegree]

theorem koszul_smul_real {V : Type*} [AddCommGroup V] [Module ℝ V] (q : ℤ) (u : V) :
    koszul q • u = (-1 : ℝ) ^ q • u := by
  simp only [koszul, neg_one_zpow_eq_ite, Int.even_iff]
  split <;> simp

end GlobalResolutions.Kernel.Bar
