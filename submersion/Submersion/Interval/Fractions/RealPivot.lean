module

public import Submersion.Interval.Fractions.Cancellation
public import Submersion.Interval.Rational.Projection

/-!
# Projection pivots for real centers

An idempotent produces two affine matrices whose product is the linear
factor times the identity. At an actual root use orthogonal projection
onto the full column image of the right block.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local Local.Rational Polynomial

variable {a z B : ℝ} {b q r m : ℕ} {P : Mat r r}

def leftLine (P : Mat r r) (z t : ℝ) := first P (t-z)
def rightLine (P : Mat r r) (z t : ℝ) := second P (t-z)

theorem affine_entries (A S : Mat b q) (z : ℝ) :
    Entries a 2 (fun t ↦ A + (t-z) • S) := by
  have h : Regular a 1 (fun t ↦ t-z) := by
    simpa using Regular.poly (a := a) (natDegree_X_sub_C z).le
  exact fun i j ↦ (Regular.const (D := 1) (A i j)).add
    (h.mul (Regular.const (D := 0) (S i j)))

theorem left_entries (P : Mat r r) (z : ℝ) : Entries a 2 (leftLine P z) :=
  affine_entries _ _ _

theorem right_entries (P : Mat r r) (z : ℝ) : Entries a 2 (rightLine P z) :=
  affine_entries _ _ _

theorem complementary (p : mix P P = P) (z t : ℝ) :
    mix (leftLine P z t) (rightLine P z t) = (t-z) • eye r := by
  simp only [leftLine, rightLine, first, second, add_mix, smul_mix, sub_mix, eye_mix,
    mix_add, mix_smul, mix_sub, mix_eye, p]
  module

theorem true_projection (Z : Mat b r) (Y : Mat r q) (zero : mix Z Y = 0) :
    ∃ P : Mat r r, ‖P‖ ≤ 1 ∧ mix P P = P ∧ mix Z P = 0 ∧ mix P Y = Y ∧
      ∀ v : Fin r → ℝ, ∃ w : Fin q → ℝ, mix P v = mix Y w := by
  let H : Rows (Fin q → ℝ) r := fun i ↦
    (ContinuousLinearMap.proj i).comp (Matrix.of Y).mulVecLin.toContinuousLinearMap
  obtain ⟨P, h⟩ := choose_projection H
  have im (v) : ∃ w : Fin q → ℝ, mix P v = mix Y w := h.image v
  refine ⟨P, h.bound, h.idem, ?_, ?_, im⟩
  · apply matrix_ext
    intro v
    obtain ⟨w, hw⟩ := im v
    rw [mix_assoc, hw, ← mix_assoc, zero, zero_mix, zero_mix]
  apply matrix_ext
  intro v
  rw [mix_assoc]
  exact h.fixes v

def lineCost (a : ℝ) (m : ℕ) (B : ℝ) := 1+B + 2^m*(a+1+(a+1))*(1+B)

theorem line_bounds (ha : 0 < a) (hz : |z| ≤ a+1) (p : ‖P‖ ≤ B) (m : ℕ) :
    Bound (window a) m (leftLine P z) (lineCost a m B) ∧
    Bound (window a) m (rightLine P z) (lineCost a m B) := by
  have l := (shift_bound ha m z).weaken (add_le_add_right hz (a+1))
  have u : ‖P‖ ≤ 1+B := p.trans (by linarith)
  have v : ‖eye r-P‖ ≤ 1+B := (norm_sub_le _ _).trans (add_le_add (eye_norm _) p)
  exact ⟨(constant_bound m u).add (l.smul (constant_bound m v)),
    (constant_bound m v).add (l.smul (constant_bound m u))⟩

end Submersion.Interval.Fractions
