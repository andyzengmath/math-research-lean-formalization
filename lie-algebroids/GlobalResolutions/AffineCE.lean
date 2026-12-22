module

public import GlobalResolutions.AffinePolynomial
public import GlobalResolutions.AffineExterior
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scalar CE differential of the affine foliation

Every cochain is a finite polynomial in η with coefficients in the
exterior algebra on θ₁, θ₂. The product uses the order θ₁ θ₂. We check
the signed Leibniz rule and the square on general elements.
-/

noncomputable section

namespace GlobalResolutions.Affine

open Polynomial Exterior

abbrev CE := Exterior A[X]

def function (f : A) : CE := ⟨C f, 0, 0, 0⟩
def θ₁ : CE := ⟨0, 1, 0, 0⟩
def θ₂ : CE := ⟨0, 0, 1, 0⟩
def η : CE := ⟨X, 0, 0, 0⟩

/-- The coefficient of η in the differential of the odd part. -/
def minor (a b : A[X]) : A[X] := C x * b - C y * a

/-- In Q(a θ₁ + b θ₂), the extra b comes from differentiating x. -/
theorem partialX_minor (a b : A[X]) :
    partialX (minor a b) = C x * partialX b + b - C y * partialX a := by
  simp only [minor, map_sub, partialX_mul, partialX_C, dx_x, dx_y,
    map_one, map_zero, mul_one, mul_zero, add_zero]

/-- Scalar Chevalley–Eilenberg differential in the ordered exterior basis. -/
def Q : CE →+ CE where
  toFun u := ⟨X * minor u.first u.second, C x * (partialX u.scalar - X * u.top),
    C y * (partialX u.scalar - X * u.top), partialX (minor u.first u.second)⟩
  map_zero' := by simp [zero_def, minor]
  map_add' u v := by
    simp only [add_def, minor, map_sub, map_add, partialX_mul, Exterior.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩

theorem Q_def (u : CE) : Q u =
    ⟨X * minor u.first u.second, C x * (partialX u.scalar - X * u.top),
      C y * (partialX u.scalar - X * u.top), partialX (minor u.first u.second)⟩ := rfl

theorem Q_function (f : A) :
    Q (function f) = function (dx f) * (function x * θ₁ + function y * θ₂) := by
  simp only [function, Q_def, mul_def, add_def, θ₁, θ₂, partialX_C, minor, map_sub,
    mul_zero, map_zero, Exterior.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

@[simp] theorem Q_first : Q θ₁ = -(function y * η) := by
  change Q θ₁ = ⟨-((function y * η).scalar), -((function y * η).first),
    -((function y * η).second), -((function y * η).top)⟩
  simp only [θ₁, function, η, Q_def, mul_def, partialX_minor, map_zero,
    Derivation.map_one_eq_zero, Exterior.mk.injEq]
  unfold minor
  exact ⟨by ring, by ring, by ring, by ring⟩

@[simp] theorem Q_second : Q θ₂ = θ₁ * θ₂ + function x * η := by
  simp only [θ₁, θ₂, function, η, Q_def, mul_def, add_def, partialX_minor, map_zero,
    Derivation.map_one_eq_zero, Exterior.mk.injEq]
  unfold minor
  exact ⟨by ring, by ring, by ring, by ring⟩

@[simp] theorem Q_eta : Q η = 0 := by simp [η, Q_def, zero_def, minor]

theorem Q_leibniz (u v : CE) : Q (u * v) = Q u * v + parity u * Q v := by
  simp only [Q_def, mul_def, add_def, parity, minor, map_add, map_sub, partialX_mul,
    Exterior.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem Q_parity (u : CE) : Q (parity u) = -parity (Q u) := by
  change Q (parity u) = ⟨-(Q u).scalar, -(-(Q u).first), -(-(Q u).second), -(Q u).top⟩
  simp only [parity, Q_def, partialX_minor, map_neg, Exterior.mk.injEq]
  unfold minor
  exact ⟨by ring, by ring, by ring, by ring⟩

@[simp] theorem Q_squared (u : CE) : Q (Q u) = 0 := by
  have cancel (p : A[X]) : minor (C x * p) (C y * p) = 0 := by unfold minor; ring
  simp only [Q_def, cancel, partialX_mul X, partialX_X, zero_def, map_zero, mul_zero,
    add_zero, sub_self]

theorem closed_iff (u : CE) :
    Q u = 0 ↔ C x * u.second = C y * u.first ∧ partialX u.scalar = X * u.top := by
  constructor
  · intro h
    have h₁ : X * minor u.first u.second = 0 := congrArg Exterior.scalar h
    have h₂ : C x * (partialX u.scalar - X * u.top) = 0 := congrArg Exterior.first h
    exact ⟨sub_eq_zero.mp (eta_injective (h₁.trans (mul_zero X).symm)),
      sub_eq_zero.mp (x_poly_injective (h₂.trans (mul_zero (C x)).symm))⟩
  · rintro ⟨h₁, h₂⟩
    have hm : minor u.first u.second = 0 := sub_eq_zero.mpr h₁
    simp only [Q_def, h₂, hm, sub_self, map_zero, mul_zero, zero_def]

end GlobalResolutions.Affine
