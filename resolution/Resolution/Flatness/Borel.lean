module

public import Resolution.Analysis.Correction
public import Resolution.Euler.Taylor

/-!
# Infinite division chains of smooth functions

Given smooth functions `v 0, v 1, …` and `f`, there are near each point smooth functions `w k` with
`w k = v k + f w (k + 1)` for all `k`. This is the relative Borel lemma, applied to a function
`Φ (y, t)` with the Taylor coefficients `v k y` at `t = 0`, for `t = f y`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff
open Submersion (Smooth)
open Submersion.Formal (Series base Regular)

namespace Resolution

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open MvPowerSeries in
/-- The Taylor coefficients at zero of a smooth function of one variable are the values at zero of
its successive Taylor quotients. -/
private theorem IsTaylor.coeff_base {R : ℕ → ℝ → ℝ} (h : IsTaylor R)
    (sR : ∀ j, ContDiff ℝ ∞ (R j)) {g : Smooth (Coord 1)} (zero : ∀ t, R 0 t = g.val fun _ ↦ t)
    (k : ℕ) : coeff (Finsupp.single 0 k) (base 1 g) = R k 0 := by
  induction k generalizing R g with
  | zero =>
    rw [Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply]
    exact (Submersion.Formal.expand_constant _ _ g).trans (zero 0).symm
  | succ k ih =>
    -- `g = R 0 0 + t R 1`, and the coefficients of `t R 1` are those of `R 1`, shifted by one
    let a : Smooth (Coord 1) :=
      ⟨fun _ ↦ R 0 0, show ContDiff ℝ ∞ fun _ ↦ R 0 0 from contDiff_const⟩
    let g' : Smooth (Coord 1) :=
      ⟨fun x ↦ R 1 (x 0), (sR 1).comp (contDiff_apply ℝ (fun _ ↦ ℝ) 0)⟩
    have split : g = a + Submersion.Formal.coordinate 0 * g' := Subtype.ext <| funext fun x ↦ by
      rw [eq_const_of_subsingleton x 0]
      exact (zero (x 0)).symm.trans (h 0 (x 0))
    have const : base 1 a = C (R 0 0) := Submersion.Formal.expand_scalar _ _ _ _ fun _ ↦ rfl
    rw [split, map_add, map_mul, const, Submersion.Formal.coordinate_taylor, map_add,
      Finsupp.single_add, coeff_add_single_C, zero_add, X_mul, X_def, coeff_add_mul_monomial,
      mul_one]
    exact ih (fun j ↦ h (j + 1)) (fun j ↦ sR (j + 1)) fun _ ↦ rfl

/-- Near each point there are smooth functions with `w k = v k + f w (k + 1)` for all `k`, on one
neighborhood for all `k`. -/
theorem exists_division_chain [FiniteDimensional ℝ Y] {f : Y → ℝ} (hf : ContDiff ℝ ∞ f)
    {v : ℕ → Y → ℝ} (hv : ∀ k, ContDiff ℝ ∞ (v k)) (p : Y) :
    ∃ w : ℕ → Y → ℝ, (∀ k, ContDiff ℝ ∞ (w k)) ∧
      ∀ᶠ y in 𝓝 p, ∀ k, w k y = v k y + f y * w (k + 1) y := by
  -- `Φ (y, t) = G (t, y)` has the Taylor coefficients `v k y` at `t = 0` for `y` near `p`
  let B (y : Y) : Series 1 := fun m ↦ v (m 0) y
  have regular : Regular Set.univ B := fun m ↦ (hv (m 0)).contDiffOn
  obtain ⟨G, hG⟩ := realize_at (p := p) univ_mem regular
  have smooth : ContDiff ℝ ∞ fun x : Y × ℝ ↦ G.val (fun _ ↦ x.2, x.1) :=
    (Submersion.Formal.smooth G).comp (by fun_prop)
  -- its successive Taylor quotients at `t = f y` are the functions we look for
  obtain ⟨R, sR, zero, taylor⟩ := exists_taylor_quotients smooth
  refine ⟨fun k y ↦ R k (y, f y), fun k ↦ (sR k).comp (contDiff_id.prodMk hf), ?_⟩
  filter_upwards [hG] with y hy k
  have value : R k (y, 0) = v k y := by
    rw [← (taylor y).coeff_base (fun j ↦ (sR j).comp (contDiff_const.prodMk contDiff_id))
      (g := Submersion.slice y G) (fun t ↦ congrFun zero (y, t)) k,
      ← Submersion.Formal.joint_slice, hy]
    exact congrArg (v · y) Finsupp.single_eq_same
  rw [← value]
  exact taylor y k (f y)

end Resolution
