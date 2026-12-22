module

public import GlobalResolutions.AffineResolution
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

/-!
# Smooth coefficients of the affine Chevalley–Eilenberg algebra

The polynomial variable is η of degree two. The derivative acts only
on the smooth coefficients. All sums here have finite support.
-/

noncomputable section

namespace GlobalResolutions.Affine

open Polynomial

private theorem coeff_ext {R : Type*} [Semiring R] {p q : R[X]}
    (h : ∀ n, p.coeff n = q.coeff n) : p = q :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

/-- Apply a zero-preserving operation to all coefficients. -/
def byCoeff (f : A → A) (h : f 0 = 0) (p : A[X]) : A[X] :=
  .ofCoeff (p.coeff.mapRange f h)

private theorem coeff_byCoeff (f : A → A) (h : f 0 = 0) (p : A[X]) (n : ℕ) :
    (byCoeff f h p).coeff n = f (p.coeff n) := rfl

/-- ∂/∂x on the polynomial factor of the CE algebra. -/
def partialX : Derivation ℝ A[X] A[X] where
  toFun := byCoeff dx (map_zero dx)
  map_add' p q := by
    apply coeff_ext
    intro n
    simp only [coeff_add, coeff_byCoeff, map_add]
  map_smul' c p := by
    apply coeff_ext
    intro n
    simp only [AddMonoidAlgebra.coeff_smul_apply, coeff_byCoeff, Derivation.map_smul, RingHom.id_apply]
  map_one_eq_zero' := by
    apply coeff_ext
    intro n
    change dx ((1 : A[X]).coeff n) = (0 : A[X]).coeff n
    simp [coeff_one, apply_ite dx]
  leibniz' p q := by
    apply coeff_ext
    intro n
    change dx ((p * q).coeff n) =
      (p * byCoeff dx (map_zero dx) q + q * byCoeff dx (map_zero dx) p).coeff n
    rw [mul_comm q]
    simp only [coeff_add, coeff_mul, coeff_byCoeff, map_sum, Derivation.leibniz,
      smul_eq_mul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

@[simp] theorem coeff_partialX (p : A[X]) (n : ℕ) :
    (partialX p).coeff n = dx (p.coeff n) := rfl

@[simp] theorem partialX_C (a : A) : partialX (C a) = C (dx a) := by
  apply coeff_ext
  intro n
  simp only [coeff_partialX, coeff_C, apply_ite dx, map_zero]

@[simp] theorem partialX_X : partialX X = 0 := by
  apply coeff_ext
  intro n
  simp [coeff_X, apply_ite dx]

theorem partialX_mul (p q : A[X]) :
    partialX (p * q) = p * partialX q + q * partialX p := partialX.leibniz p q

theorem eta_injective : Function.Injective (fun p : A[X] => X * p) := by
  intro p q h
  apply coeff_ext
  intro n
  simpa only [coeff_X_mul] using congrArg (fun r : A[X] => r.coeff (n + 1)) h

theorem x_poly_injective : Function.Injective (fun p : A[X] => C x * p) := by
  intro p q h
  apply coeff_ext
  intro n
  apply x_injective
  simpa only [coeff_C_mul] using congrArg (fun r : A[X] => r.coeff n) h

def restrictY : A[X] →+* Line[X] := mapRingHom axis
def extendY : Line[X] →+* A[X] := mapRingHom pull

@[simp] theorem coeff_restrictY (p : A[X]) (n : ℕ) :
    (restrictY p).coeff n = axis (p.coeff n) := coeff_map axis n

@[simp] theorem coeff_extendY (p : Line[X]) (n : ℕ) :
    (extendY p).coeff n = pull (p.coeff n) := coeff_map pull n

@[simp] theorem restrictY_extendY (p : Line[X]) : restrictY (extendY p) = p := by
  apply coeff_ext
  intro n
  rw [coeff_restrictY, coeff_extendY, axis_pull]

@[simp] theorem partialX_extendY (p : Line[X]) : partialX (extendY p) = 0 := by
  apply coeff_ext
  intro n
  rw [coeff_partialX, coeff_extendY, dx_pull, coeff_zero]

@[simp] theorem restrictY_X : restrictY X = X := map_X axis
@[simp] theorem extendY_X : extendY X = X := map_X pull
@[simp] theorem restrictY_C (a : A) : restrictY (C a) = C (axis a) := map_C axis
@[simp] theorem extendY_C (b : Line) : extendY (C b) = C (pull b) := map_C pull

private theorem averageX_zero : averageX 0 = 0 := by
  apply Subtype.ext
  funext p
  exact intervalIntegral.integral_zero

theorem partialX_surjective : Function.Surjective partialX := by
  intro p
  refine ⟨byCoeff (fun f => x * averageX f) (by rw [averageX_zero, mul_zero]) p, ?_⟩
  apply coeff_ext
  intro n
  rw [coeff_partialX, coeff_byCoeff, dx_primitive]

/-- Division by x preserves the coefficient support. -/
def divideX (p : A[X]) : A[X] :=
  byCoeff (fun f => averageX (dx f)) (by rw [map_zero, averageX_zero]) p

theorem division_poly (p : A[X]) :
    p - extendY (restrictY p) = C x * divideX p := by
  apply coeff_ext
  intro n
  rw [coeff_sub, coeff_extendY, coeff_restrictY, coeff_C_mul]
  exact division _

theorem eta_dvd_divideX (p q : A[X]) (h : partialX p = X * q) : X ∣ divideX p := by
  have hz : dx (p.coeff 0) = 0 := by
    rw [← coeff_partialX, h, coeff_X_mul_zero]
  rw [X_dvd_iff]
  change averageX (dx (p.coeff 0)) = 0
  rw [hz, averageX_zero]

theorem syzygy_poly (a b : A[X]) (h : C x * b = C y * a) :
    ∃ c : A[X], a = C x * c ∧ b = C y * c := by
  have ha : a = C x * divideX a := by
    apply coeff_ext
    intro n
    have hn := congrArg (fun p : A[X] => p.coeff n) h
    simp only [coeff_C_mul] at hn
    obtain ⟨c, ⟨hc, _⟩, _⟩ := (syzygy _ _).mp hn
    have hz : axis (a.coeff n) = 0 := by rw [hc, map_mul, axis_x, zero_mul]
    rw [coeff_C_mul]
    change a.coeff n = x * averageX (dx (a.coeff n))
    simpa only [hz, map_zero, sub_zero] using division (a.coeff n)
  refine ⟨divideX a, ha, x_poly_injective ?_⟩
  change C x * b = C x * (C y * divideX a)
  rw [h, mul_left_comm, ← ha]

end GlobalResolutions.Affine
