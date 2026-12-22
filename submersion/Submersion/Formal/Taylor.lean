module

public import Submersion.Formal.Derivatives
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.RingTheory.MvPowerSeries.Derivative

/-!
# The Taylor homomorphism in finitely many directions

Normalized ordered derivatives intertwine directional and formal
partial differentiation. Induction on a multiindex then proves
the multiplication law from the two Leibniz rules.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

open MvPowerSeries

abbrev Index (d : ℕ) := Fin d →₀ ℕ
abbrev Series (d : ℕ) := MvPowerSeries (Fin d) ℝ

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem index_induction {P : Index d → Prop} (m : Index d) (zero : P 0)
    (step : ∀ t i, P t → P (t + Finsupp.single i 1)) : P m := by
  rw [← Finsupp.toMultiset_toFinsupp m]
  induction m.toMultiset using Multiset.induction_on with
  | empty => simpa using zero
  | cons i t ih =>
    rw [← Multiset.singleton_add, add_comm, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
    exact step _ _ ih

def factorial (m : Index d) : ℝ := ∏ i, ((m i).factorial : ℝ)

theorem factorial_pos (m : Index d) : 0 < factorial m :=
  Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)

theorem factorial_next (m : Index d) (i : Fin d) :
    factorial (m + Finsupp.single i 1) = factorial m * (m i + (1:ℝ)) := by
  have e (j : Fin d) :
      (((m + Finsupp.single i 1 : Index d) j).factorial : ℝ) =
        ((m j).factorial : ℝ) * (if j = i then (m j : ℝ)+1 else 1) := by
    by_cases h : j = i
    · subst j
      simp [Nat.factorial_succ, mul_comm]
    · simp [h]
  simp only [factorial, e, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true]

def word (b : Fin d → E) (m : Index d) := m.toMultiset.toList.map b

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem word_next (b : Fin d → E) (m : Index d) (i : Fin d) :
    (word b (m + Finsupp.single i 1)).Perm (b i :: word b m) := by
  have h : (m + Finsupp.single i 1 : Index d).toMultiset.toList.Perm
      (i :: m.toMultiset.toList) := by
    apply Multiset.coe_eq_coe.mp
    simp [add_comm, Multiset.singleton_add]
    exact congrArg (Multiset.cons i) (Multiset.coe_toList m.toMultiset).symm
  exact h.map b

def expand (b : Fin d → E) (p : E) (f : Smooth E) : Series d :=
  fun m ↦ (jet (word b m) f).val p / factorial m

variable (b : Fin d → E) (p : E)

theorem expand_coeff (f : Smooth E) (m : Index d) :
    coeff m (expand b p f) = (jet (word b m) f).val p / factorial m := rfl

theorem expand_constant (f : Smooth E) : constantCoeff (expand b p f) = f.val p := by
  rw [← coeff_zero_eq_constantCoeff, expand_coeff]
  simp [factorial, word, jet]

theorem expand_zero : expand b p 0 = 0 := by
  apply MvPowerSeries.ext
  intro m
  rw [expand_coeff, jet_zero, coeff_zero]
  exact zero_div _

theorem expand_add (f g : Smooth E) :
    expand b p (f+g) = expand b p f + expand b p g := by
  apply MvPowerSeries.ext
  intro m
  rw [expand_coeff, jet_add, map_add, expand_coeff, expand_coeff, ← add_div]
  rfl

theorem expand_D (i : Fin d) (f : Smooth E) :
    pderiv i (expand b p f) = expand b p (D (b i) f) := by
  apply MvPowerSeries.ext
  intro m
  rw [coeff_pderiv, expand_coeff, expand_coeff, factorial_next, jet_perm (word_next b m i), jet]
  have r : (m i : ℝ)+1 ≠ 0 := by positivity
  rw [← div_div, div_mul_cancel₀ _ r]

theorem expand_scalar (f : Smooth E) (r : ℝ) (h : ∀ t, f.val t = r) :
    expand b p f = C r := by
  apply pderiv.ext
  · intro i
    have zero : D (b i) f = 0 := by
      apply Subtype.ext
      funext t
      change fderiv ℝ f.val t (b i) = 0
      rw [show f.val = Function.const E r from funext h, fderiv_const]
      rfl
    rw [expand_D, zero, expand_zero, pderiv_C]
  · rw [expand_constant, constantCoeff_C, h]

theorem expand_mul (f g : Smooth E) :
    expand b p (f*g) = expand b p f * expand b p g := by
  apply MvPowerSeries.ext
  intro m
  induction m using index_induction generalizing f g with
  | zero =>
    rw [coeff_zero_eq_constantCoeff, map_mul, expand_constant, expand_constant, expand_constant]
    rfl
  | step m i ih =>
    apply mul_right_cancel₀ (show (m i : ℝ)+1 ≠ 0 by positivity)
    rw [← coeff_pderiv, ← coeff_pderiv, Derivation.leibniz, expand_D, D_mul, expand_add,
      expand_D, expand_D, smul_eq_mul, smul_eq_mul, map_add, map_add, ih, ih]

def taylor : Smooth E →+* Series d where
  toFun := expand b p
  map_zero' := expand_zero b p
  map_add' := expand_add b p
  map_mul' := expand_mul b p
  map_one' := (expand_scalar b p 1 1 (fun _ ↦ rfl)).trans (map_one _)

theorem taylor_near {f g : Smooth E} (h : f.val =ᶠ[𝓝 p] g.val) :
    taylor b p f = taylor b p g := by
  apply MvPowerSeries.ext
  intro m
  exact congrArg (· / factorial m) (jet_eq h (word b m))

end Submersion.Formal
