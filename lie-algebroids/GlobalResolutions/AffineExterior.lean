module

public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two exterior generators over a commutative ring

Normal form is p + a θ₁ + b θ₂ + c θ₁ θ₂. We use polynomial coefficients
in η for the affine CE algebra. Only θ₁ and θ₂ are odd.
-/

noncomputable section

namespace GlobalResolutions.Affine

@[ext] structure Exterior (R : Type*) where
  scalar : R
  first : R
  second : R
  top : R

namespace Exterior

variable {R : Type*} [CommRing R]

def tuple (R : Type*) : Exterior R ≃ R × R × R × R where
  toFun u := (u.scalar, u.first, u.second, u.top)
  invFun r := ⟨r.1, r.2.1, r.2.2.1, r.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (Exterior R) := (tuple R).addCommGroup
instance : One (Exterior R) := ⟨⟨1, 0, 0, 0⟩⟩

instance : Mul (Exterior R) where
  mul u v := ⟨u.scalar * v.scalar,
    u.scalar * v.first + u.first * v.scalar,
    u.scalar * v.second + u.second * v.scalar,
    u.scalar * v.top + u.top * v.scalar + u.first * v.second - u.second * v.first⟩

theorem zero_def : (0 : Exterior R) = ⟨0, 0, 0, 0⟩ := rfl
theorem one_def : (1 : Exterior R) = ⟨1, 0, 0, 0⟩ := rfl

theorem add_def (u v : Exterior R) : u + v =
    ⟨u.scalar + v.scalar, u.first + v.first, u.second + v.second, u.top + v.top⟩ := rfl

theorem mul_def (u v : Exterior R) : u * v =
    ⟨u.scalar * v.scalar, u.scalar * v.first + u.first * v.scalar,
      u.scalar * v.second + u.second * v.scalar,
      u.scalar * v.top + u.top * v.scalar + u.first * v.second - u.second * v.first⟩ := rfl

instance : Ring (Exterior R) where
  zero_mul u := by apply Exterior.ext <;> simp [mul_def, zero_def]
  mul_zero u := by apply Exterior.ext <;> simp [mul_def, zero_def]
  one_mul u := by apply Exterior.ext <;> simp [mul_def, one_def]
  mul_one u := by apply Exterior.ext <;> simp [mul_def, one_def]
  left_distrib u v w := by
    apply Exterior.ext <;> simp only [mul_def, add_def] <;> ring
  right_distrib u v w := by
    apply Exterior.ext <;> simp only [mul_def, add_def] <;> ring
  mul_assoc u v w := by
    apply Exterior.ext <;> simp only [mul_def] <;> ring

/-- The sign for the second term in the graded Leibniz rule. -/
def parity (u : Exterior R) : Exterior R := ⟨u.scalar, -u.first, -u.second, u.top⟩

@[simp] theorem parity_parity (u : Exterior R) : parity (parity u) = u := by
  simp [parity]

def scalarHom : Exterior R →+* R where
  toFun u := u.scalar
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

end Exterior

end GlobalResolutions.Affine
