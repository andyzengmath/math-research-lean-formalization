module

public import Resolution.Algebra.Families
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Trunc

/-!
# Exactness over formal power series in the normal variables

A matrix of polynomials in the normal variables acts on vectors of formal power series in these
variables. For homogeneous matrices, exactness over the formal power series is the same as exactness
over the polynomials, because both can be tested in each weight.
-/

@[expose] public section

noncomputable section

open MvPolynomial TopologicalSpace
open scoped Matrix

namespace Resolution

/-! ### Formal power series and polynomials -/

section Completion

variable {R : Type} [CommRing R] {c l m n : ℕ} {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ} {w₂ : Fin l → ℤ}

/-- A matrix of polynomials as a matrix of formal power series in the same variables. -/
def completion (A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)) :
    Matrix (Fin m) (Fin n) (MvPowerSeries (Fin c) R) :=
  A.map fun P ↦ (P : MvPowerSeries (Fin c) R)

/-- The coefficients of weight `D` of a vector of formal power series. -/
def seriesSlot (w : Fin n → ℤ) (D : ℤ) (v : Fin n → MvPowerSeries (Fin c) R) :
    Slot c w D → R :=
  fun x ↦ MvPowerSeries.coeff x.1.2 (v x.1.1)

/-- A vector of formal power series is determined by its coefficients in all weights. -/
theorem seriesSlot_ext (w : Fin n → ℤ) {u v : Fin n → MvPowerSeries (Fin c) R}
    (h : ∀ D, seriesSlot w D u = seriesSlot w D v) : u = v := by
  funext i
  refine MvPowerSeries.ext fun k ↦ ?_
  exact congrFun (h (k.degree + w i)) ⟨(i, k), by simp⟩

/-- A homogeneous matrix acts on the coefficients of weight `D` of a vector of formal power series
by the same finite matrix as on polynomials. -/
theorem seriesSlot_mulVec {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)}
    (hA : Homogeneous w₀ w₁ A) (D : ℤ) (v : Fin n → MvPowerSeries (Fin c) R) :
    seriesSlot w₀ D (completion A *ᵥ v) =
      slotMatrix w₀ w₁ A D *ᵥ seriesSlot w₁ D v := by
  classical
  funext x
  -- truncate the power series at the multidegree of `x`
  have trunc := congrFun (extract_mulVec (w₀ := w₀) hA D
    fun j ↦ MvPowerSeries.trunc' R x.1.2 (v j)) x
  refine Eq.trans ?_ (trunc.trans (Finset.sum_congr rfl fun y _ ↦ ?_))
  · change MvPowerSeries.coeff x.1.2 (∑ j, (A x.1.1 j : MvPowerSeries (Fin c) R) * v j) =
      (∑ j, A x.1.1 j * MvPowerSeries.trunc' R x.1.2 (v j)).coeff x.1.2
    rw [map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Eq.symm ?_
    rw [← coeff_coe, coe_mul, ← MvPowerSeries.coeff_trunc'_mul_trunc'_eq_coeff_mul _ _ _ le_rfl,
      MvPowerSeries.trunc'_trunc' le_rfl,
      MvPowerSeries.coeff_trunc'_mul_trunc'_eq_coeff_mul _ _ _ le_rfl]
  · by_cases le : y.1.2 ≤ x.1.2
    · simp [extract, seriesSlot, MvPowerSeries.coeff_trunc', le]
    · simp [slotMatrix, coeff_mul_monomial', le]

/-- The vector of formal power series with given coefficients in all weights. -/
private def seriesJoin (w : Fin n → ℤ) (u : ∀ D, Slot c w D → R) :
    Fin n → MvPowerSeries (Fin c) R :=
  fun i k ↦ u (k.degree + w i) ⟨(i, k), by simp⟩

private theorem seriesSlot_join (w : Fin n → ℤ) (u : ∀ D, Slot c w D → R) (D : ℤ) :
    seriesSlot w D (seriesJoin w u) = u D := by
  funext x
  obtain ⟨⟨i, k⟩, h⟩ := x
  obtain rfl : D = k.degree + w i := by
    simp only at h
    omega
  rfl

/-- Homogeneous matrices are exact over the formal power series if and only if they are exact over
the polynomials. -/
theorem exact_completion_iff {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)}
    {B : Matrix (Fin n) (Fin l) (MvPolynomial (Fin c) R)} (hA : Homogeneous w₀ w₁ A)
    (hB : Homogeneous w₁ w₂ B) :
    Function.Exact (completion B).mulVec (completion A).mulVec ↔
      Function.Exact B.mulVec A.mulVec := by
  have zero (k : ℕ) (w : Fin k → ℤ) (D : ℤ) :
      seriesSlot w D (0 : Fin k → MvPowerSeries (Fin c) R) = 0 :=
    funext fun x ↦ map_zero _
  rw [exact_iff_slotMatrix hA hB]
  constructor
  · intro ex D u
    -- extend `u` by zero in the other weights
    let v := seriesJoin w₁ (Pi.single D u)
    have at_D : seriesSlot w₁ D v = u := by rw [seriesSlot_join, Pi.single_eq_same]
    constructor
    · intro hu
      obtain ⟨t, ht⟩ := (ex v).mp <| seriesSlot_ext w₀ fun D' ↦ by
        rw [seriesSlot_mulVec hA, zero, seriesSlot_join]
        rcases eq_or_ne D' D with rfl | ne
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne ne, Matrix.mulVec_zero]
      exact ⟨seriesSlot w₂ D t, by rw [← seriesSlot_mulVec hB, ht, at_D]⟩
    · rintro ⟨t, rfl⟩
      let s := seriesJoin w₂ (Pi.single D t)
      have cycle := ex.apply_apply_eq_zero s
      have := congrArg (seriesSlot w₀ D) cycle
      rwa [seriesSlot_mulVec hA, seriesSlot_mulVec hB, zero, seriesSlot_join,
        Pi.single_eq_same] at this
  · intro ex v
    constructor
    · intro hv
      have cycle (D : ℤ) : slotMatrix w₀ w₁ A D *ᵥ seriesSlot w₁ D v = 0 := by
        rw [← seriesSlot_mulVec hA, hv, zero]
      choose t ht using fun D ↦ (ex D _).mp (cycle D)
      refine ⟨seriesJoin w₂ t, seriesSlot_ext w₁ fun D ↦ ?_⟩
      rw [seriesSlot_mulVec hB, seriesSlot_join]
      exact ht D
    · rintro ⟨t, rfl⟩
      refine seriesSlot_ext w₀ fun D ↦ ?_
      rw [seriesSlot_mulVec hA, seriesSlot_mulVec hB, zero]
      exact (ex D).apply_apply_eq_zero _

end Completion

/-! ### Smooth coefficients -/

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c l m n : ℕ}
  {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ} {w₂ : Fin l → ℤ}

/-- Exactness in every fibre and (H-real) give exactness over the formal power series with smooth
coefficients. -/
theorem exact_completion_of_fibre {A : Matrix (Fin m) (Fin n) (Poly V c)}
    {B : Matrix (Fin n) (Fin l) (Poly V c)} (hA : Homogeneous w₀ w₁ A) (hB : Homogeneous w₁ w₂ B)
    (h : HReal w₂ B)
    (ex : ∀ s : V, Function.Exact (B.map (fibre s)).mulVec (A.map (fibre s)).mulVec) :
    Function.Exact (completion B).mulVec (completion A).mulVec :=
  (exact_completion_iff hA hB).mpr (exact_of_forall_fibre hB h ex)

end Smooth

end Resolution
