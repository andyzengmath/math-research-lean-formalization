module

public import GlobalResolutions.FunctionIntegral
public import GlobalResolutions.FunctionCharge

@[expose] public section

/-!
# Comparing the list evaluation with the inserted word

Suspending all letters absorbs the bare morphism sign and the insertion
sign. Factoring the degree sign out of the shuffle leaves the ordinary
integral with its inversion signs.
-/

open MeasureTheory
open GlobalResolutions.Kernel.Twist GlobalResolutions.Kernel.TimeShuffle

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FunctionWord

variable {k n d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def degrees (w : List (Letter E A d)) : List (ℤ × ℕ) :=
  w.map fun a => (a.1, a.2.1.val)

def suspended (w : List (Letter E A d)) (x : E) : A :=
  (-1 : ℝ) ^ cost (degrees w) • raw w x

theorem degrees_ofFn (v : Fin n → Letter E A d) :
    degrees (List.ofFn v) = List.ofFn fun j => ((v j).1, (v j).2.1.val) :=
  List.map_ofFn

theorem integral_factor {q : Fin n → ℕ} (f : ∀ j, Raw.Coefficient E A d (q j))
    (b : ℕ) (x : E) :
    (∫ w, Raw.topValue f b x w ∂measure n d) =
      (-1 : ℝ) ^ b • ∫ w, Raw.topValue f 0 x w ∂measure n d := by
  rw [← integral_smul]
  exact integral_congr_ae (Filter.Eventually.of_forall (top_factor f b x))

theorem split_sign (a b c : ℤ) (p : ℕ) :
    (-1 : ℝ) ^ a * ((-1 : ℝ) ^ b * (-1 : ℝ) ^ p) =
      (-1 : ℝ) ^ c * (-1 : ℝ) ^ ((p : ℤ) + (c + a) + b) := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
    ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  simp only [neg_one_zpow_eq_ite, Int.even_iff]
  split_ifs <;> first | rfl | omega

theorem expanded_suspended (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1))
    (j : Counts k) (a : Fin (blocks j).length → Fin (d + 2))
    (hj : 0 < (blocks j).length) (x : E) :
    expanded m f ⟨j, a⟩ x = (-1 : ℝ) ^ bare m • suspended (letters m f j a) x := by
  rw [expanded_succ, contribution, ite_eq_left hj, rawTerm, integral_factor,
    suspended, letters, raw_ofFn, degrees_ofFn]
  rw [cost_ofFn (slotDegree j m) (fun i => (a i).val)]
  change _ = (-1 : ℝ) ^ bare m •
    ((-1 : ℝ) ^ ((↑(∑ b, (a b).val) : ℤ) + inserted m j +
      ∑ i, ∑ k ∈ Finset.Ioi i, (slotDegree j m i - (a i).val) * (a k).val) • _)
  rw [inserted_eq, smul_smul, smul_smul, smul_smul, ← split_sign, mul_assoc]
  rfl

end GlobalResolutions.Kernel.Bar.FunctionWord
