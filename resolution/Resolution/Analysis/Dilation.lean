module

public import Resolution.Germs

/-!
# Dilation of the normal variables

The weights turn the values of a homogeneous matrix at a dilated point into its values at the
original point. So exactness on germs at a point away from the zero section depends only on the
direction of the normal vector.
-/

@[expose] public section

noncomputable section

open Filter Topology MvPolynomial TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {a b c e : ℕ}
  {w₀ : Fin a → ℤ} {w₁ : Fin b → ℤ} {w₂ : Fin e → ℤ}

/-- The radial dilation law of a homogeneous matrix. -/
theorem valueMatrix_dilate {A : Matrix (Fin a) (Fin b) (Poly V c)} (hA : Homogeneous w₀ w₁ A)
    (t : ℝ) (s : E) (y : Coord c) (i : Fin a) (j : Fin b) :
    valueMatrix A (s, t • y) i j = t ^ (w₁ j - w₀ i) * valueMatrix A (s, y) i j := by
  change value (A i j) (s, t • y) = _ * value (A i j) (s, y)
  by_cases hs : s ∈ V
  · rw [value_of_mem _ (x := (s, t • y)) hs, value_of_mem _ (x := (s, y)) hs, eval_eq', eval_eq',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have ne : (A i j).coeff k ≠ 0 := by
      rintro h
      simp [h] at hk
    rw [← hA i j k ne, zpow_natCast, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
    ring
  · simp [value, hs]

/-- The value of a homogeneous matrix at a dilated point, applied to a vector rescaled by the
weights. -/
theorem valueMatrix_smul_mulVec {M : Matrix (Fin a) (Fin b) (Poly V c)}
    (hM : Homogeneous w₀ w₁ M) {t : ℝ} (ht : t ≠ 0) (s : E) (y : Coord c) (v : Fin b → ℝ) :
    (valueMatrix M (s, t • y) *ᵥ fun j ↦ t ^ (-w₁ j) * v j) =
      fun i ↦ t ^ (-w₀ i) * (valueMatrix M (s, y) *ᵥ v) i := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [valueMatrix_dilate hM, sub_eq_add_neg, zpow_add₀ ht, zpow_neg t (w₁ j)]
  field_simp

/-- Exactness of homogeneous matrices at a dilated point gives exactness at the original point. -/
theorem ExactNear.of_smul {M : Matrix (Fin a) (Fin b) (Poly V c)}
    {N : Matrix (Fin b) (Fin e) (Poly V c)} (hM : Homogeneous w₀ w₁ M) (hN : Homogeneous w₁ w₂ N)
    {t : ℝ} (ht : t ≠ 0) {s : E} {y : Coord c}
    (h : ExactNear (valueMatrix M) (valueMatrix N) (s, t • y)) :
    ExactNear (valueMatrix M) (valueMatrix N) (s, y) := by
  intro z hz cycle
  have dilate (r : ℝ) (q : E × Coord c) :
      SmoothNear (fun x : E × Coord c ↦ (x.1, r • x.2)) q :=
    .of_contDiff (contDiff_fst.prodMk (contDiff_snd.const_smul r))
  have back : ((s, t • y).1, t⁻¹ • (s, t • y).2) = (s, y) := by simp [ht]
  have smooth₁ : SmoothNear (fun x : E × Coord c ↦ z (x.1, t⁻¹ • x.2)) (s, t • y) :=
    SmoothNear.comp (q := fun x : E × Coord c ↦ (x.1, t⁻¹ • x.2)) (by rwa [back])
      (dilate t⁻¹ (s, t • y))
  obtain ⟨w, sw, hw⟩ := h (fun x j ↦ t ^ (-w₁ j) * z (x.1, t⁻¹ • x.2) j)
    (SmoothNear.pi_iff.mpr fun j ↦
      (SmoothNear.const _).mul (SmoothNear.pi_iff.mp smooth₁ j)) <| by
    have tends := (dilate t⁻¹ (s, t • y)).contDiffAt.continuousAt.tendsto
    rw [back] at tends
    filter_upwards [tends.eventually cycle] with x hx
    have := valueMatrix_smul_mulVec hM ht x.1 (t⁻¹ • x.2) (z (x.1, t⁻¹ • x.2))
    rw [smul_inv_smul₀ ht, hx] at this
    exact this.trans (funext fun i ↦ mul_zero _)
  have smooth₂ : SmoothNear (fun x : E × Coord c ↦ w (x.1, t • x.2)) (s, y) :=
    SmoothNear.comp (q := fun x : E × Coord c ↦ (x.1, t • x.2)) sw (dilate t (s, y))
  refine ⟨fun x j ↦ t ^ w₂ j * w (x.1, t • x.2) j, SmoothNear.pi_iff.mpr fun j ↦
    (SmoothNear.const _).mul (SmoothNear.pi_iff.mp smooth₂ j), ?_⟩
  filter_upwards [(dilate t (s, y)).contDiffAt.continuousAt.tendsto.eventually hw] with x hx
  have := valueMatrix_smul_mulVec hN ht x.1 x.2 fun j ↦ t ^ w₂ j * w (x.1, t • x.2) j
  simp only [← mul_assoc, ← zpow_add₀ ht, neg_add_cancel, zpow_zero, one_mul] at this
  rw [hx] at this
  ext i
  have entry := congrFun this i
  simp only [inv_smul_smul₀ ht] at entry
  exact (mul_left_cancel₀ (zpow_ne_zero _ ht) entry).symm

end Resolution
