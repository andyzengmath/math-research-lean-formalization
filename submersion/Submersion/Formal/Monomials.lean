module

public import Submersion.Formal.Slices

/-!
# Taylor monomials and base dilations

A compactly supported representative of a monomial will be
dilated only in the base. Its Taylor coefficient function is
unchanged after compensating for its degree.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

open MvPowerSeries

variable {d : ℕ}

def coordinate (i : Fin d) : Smooth (Coord d) :=
  ⟨fun x ↦ x i, show ContDiff ℝ ∞ (fun x : Coord d ↦ x i) from
    (ContinuousLinearMap.proj i : Coord d →L[ℝ] ℝ).contDiff⟩

theorem coordinate_diff (i j : Fin d) (x : Coord d) :
    (D (axis j) (coordinate i)).val x = if i = j then 1 else 0 := by
  let L : Coord d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change fderiv ℝ L x (axis j) = _
  rw [L.fderiv]
  simp [L, axis, Pi.single_apply]

theorem coordinate_taylor (i : Fin d) : base d (coordinate i) = X i := by
  change expand axis 0 (coordinate i) = X i
  apply pderiv.ext
  · intro j
    rw [expand_D, expand_scalar _ _ _ _ (coordinate_diff i j)]
    by_cases h : i = j
    · subst i
      simp [pderiv_X_self]
    · rw [pderiv_X_of_ne h, ite_eq_right h, map_zero]
  · rw [expand_constant, constantCoeff_X]
    rfl

def power (m : Index d) : Smooth (Coord d) := ∏ i, coordinate i ^ m i

theorem power_next (m : Index d) (i : Fin d) :
    power (m + Finsupp.single i 1) = power m * coordinate i := by
  unfold power
  simp only [add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

theorem power_taylor (m : Index d) : base d (power m) = monomial m 1 := by
  induction m using index_induction with
  | zero => simp [power]
  | step t i ih =>
    rw [power_next, map_mul, ih, coordinate_taylor, X, monomial_mul_monomial, one_mul]

theorem power_dilate (m : Index d) (r : ℝ) (x : Coord d) :
    (power m).val (r • x) = r^m.degree * (power m).val x := by
  induction m using index_induction with
  | zero =>
    rw [show power (0 : Index d) = 1 by simp [power], map_zero, pow_zero, one_mul]
    rfl
  | step t i ih =>
    rw [power_next, map_add, Finsupp.degree_single, pow_succ]
    change (power t).val (r • x) * (r*x i) = _ * ((power t).val x * x i)
    rw [ih]
    ring

theorem power_coefficient (m : Index d) (r : ℝ) {f : Smooth (Coord d)}
    (e : f.val =ᶠ[𝓝 0] fun x ↦ r * (power m).val x) :
    base d f = monomial m r := by
  let c : Smooth (Coord d) := ⟨fun _ ↦ r, show ContDiff ℝ ∞ (fun _ ↦ r) from contDiff_const⟩
  have const : base d c = C r := expand_scalar _ _ _ _ (fun _ ↦ rfl)
  rw [base_near (g := c * power m) e, map_mul, const, power_taylor,
    ← monomial_zero_eq_C, monomial_mul_monomial, zero_add, mul_one]

end Submersion.Formal
