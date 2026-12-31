module

public import EndpointMatrices.SmoothInterval
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Taylor series of extendible smooth functions

For a point `x` of `[a, b]` with `a < b`, the Taylor series of an extendible smooth function `f` at
`x` is the formal power series with the coefficients `f⁽ᵏ⁾(x) / k!`. The derivatives are those
within `[a, b]`, so they are one-sided at the endpoints; `coeff_taylor` shows that they are the
derivatives at `x` of every function which extends `f` and is smooth near `x`. The Taylor series is
multiplicative.
-/

@[expose] public section

open Set PowerSeries
open scoped ContDiff Nat

namespace EndpointMatrices

variable {a b : ℝ}

theorem smoothExt.contDiffWithinAt_IccExtend (h : a ≤ b) (f : smoothExt a b) (x : Icc a b) (k : ℕ) :
    ContDiffWithinAt ℝ k (IccExtend h f.1) (Icc a b) x := by
  obtain ⟨g, hg, hgf⟩ := smoothExt.exists_contDiff_eqOn f
  exact (hg.contDiffOn.congr (smoothExt.eqOn_IccExtend h hgf) x x.2).of_le (mod_cast le_top)

/-- The Taylor series at the point `x` of `[a, b]`, as a ring homomorphism. The coefficient of index
`k` is `f⁽ᵏ⁾(x) / k!`. -/
noncomputable def taylor (h : a < b) (x : Icc a b) : smoothExt a b →+* ℂ⟦X⟧ where
  toFun f := PowerSeries.mk fun k ↦
    iteratedDerivWithin k (IccExtend h.le f.1) (Icc a b) x / (k ! : ℂ)
  map_one' := by
    ext k
    have : IccExtend h.le (1 : smoothExt a b).1 = fun _ ↦ 1 := rfl
    rw [coeff_mk, this, iteratedDerivWithin_const, coeff_one]
    split_ifs with hk <;> simp [hk]
  map_mul' f g := by
    ext k
    have : IccExtend h.le (f * g).1 = IccExtend h.le f.1 * IccExtend h.le g.1 := rfl
    rw [coeff_mk, this, iteratedDerivWithin_mul x.2 (uniqueDiffOn_Icc h)
      (smoothExt.contDiffWithinAt_IccExtend h.le f x k)
      (smoothExt.contDiffWithinAt_IccExtend h.le g x k), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [coeff_mk, coeff_mk, Nat.cast_choose ℂ hik]
    have h₁ := Nat.cast_ne_zero (R := ℂ).2 i.factorial_ne_zero
    have h₂ := Nat.cast_ne_zero (R := ℂ).2 (k - i).factorial_ne_zero
    have h₃ := Nat.cast_ne_zero (R := ℂ).2 k.factorial_ne_zero
    field_simp
  map_zero' := by
    ext k
    have : IccExtend h.le (0 : smoothExt a b).1 = fun _ ↦ 0 := rfl
    rw [coeff_mk, this, iteratedDerivWithin_const]
    simp
  map_add' f g := by
    ext k
    have : IccExtend h.le (f + g).1 = IccExtend h.le f.1 + IccExtend h.le g.1 := rfl
    rw [coeff_mk, this, iteratedDerivWithin_add x.2 (uniqueDiffOn_Icc h)
      (smoothExt.contDiffWithinAt_IccExtend h.le f x k)
      (smoothExt.contDiffWithinAt_IccExtend h.le g x k), map_add, coeff_mk, coeff_mk, add_div]

theorem coeff_taylor_def (h : a < b) (x : Icc a b) (f : smoothExt a b) (k : ℕ) :
    coeff k (taylor h x f) =
      iteratedDerivWithin k (IccExtend h.le f.1) (Icc a b) x / k ! :=
  coeff_mk k fun k ↦ iteratedDerivWithin k (IccExtend h.le f.1) (Icc a b) x / (k ! : ℂ)

/-- The Taylor coefficient of index `k` can be computed with any function which extends `f` and is
`k` times continuously differentiable near `x`. -/
theorem coeff_taylor (h : a < b) (x : Icc a b) (f : smoothExt a b) {g : ℝ → ℂ} {k : ℕ}
    (hg : ContDiffAt ℝ k g x) (hgf : ∀ y : Icc a b, g y = f.1 y) :
    coeff k (taylor h x f) = iteratedDeriv k g x / k ! := by
  rw [coeff_taylor_def, ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc h) hg x.2,
    iteratedDerivWithin_congr (smoothExt.eqOn_IccExtend h.le hgf) x.2]

@[simp]
theorem constantCoeff_taylor (h : a < b) (x : Icc a b) (f : smoothExt a b) :
    constantCoeff (taylor h x f) = f.1 x := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylor_def, iteratedDerivWithin_zero,
    IccExtend_val, Nat.factorial_zero, Nat.cast_one, div_one]

/-- The Taylor series of the restriction of a smooth function on the line. -/
theorem coeff_taylor_ofContDiff (h : a < b) (x : Icc a b) (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g)
    (k : ℕ) : coeff k (taylor h x (smoothExt.ofContDiff g hg)) = iteratedDeriv k g x / k ! :=
  coeff_taylor h x _ (hg.contDiffAt.of_le (mod_cast le_top)) fun _ ↦ rfl

end EndpointMatrices
