import Hopf.Planes
import Hopf.Analysis

/-!
# Sectional curvature under a change of generators

The squared Gram area and the coordinate curvature numerator both transform by the squared
determinant of the change of generators. The proof uses only multilinearity and the symmetries
of the metric value and Christoffel map.
-/

namespace Hopf.Ambient

noncomputable section

private abbrev Covector := V6 ℝ →L[ℝ] ℝ
private abbrev BilinearForm := V6 ℝ →L[ℝ] Covector

local instance : NormedAddCommGroup Covector := inferInstanceAs (NormedAddCommGroup (V6 ℝ →L[ℝ] ℝ))
local instance : NormedSpace ℝ Covector := inferInstanceAs (NormedSpace ℝ (V6 ℝ →L[ℝ] ℝ))
local instance : NormedAddCommGroup BilinearForm :=
  inferInstanceAs (NormedAddCommGroup (V6 ℝ →L[ℝ] Covector))
local instance : NormedSpace ℝ BilinearForm :=
  inferInstanceAs (NormedSpace ℝ (V6 ℝ →L[ℝ] Covector))

variable (A : V6 ℝ →L[ℝ] V6 ℝ →L[ℝ] ℝ)
variable (D : V6 ℝ →L[ℝ] V6 ℝ →L[ℝ] V6 ℝ →L[ℝ] V6 ℝ →L[ℝ] ℝ)
variable (B : V6 ℝ →L[ℝ] V6 ℝ →L[ℝ] V6 ℝ)

/-- The Gram determinant of two vectors for a symmetric form. -/
def areaSq (u v : V6 ℝ) : ℝ :=
  A u u * A v v - (A u v) ^ 2

/-- The coordinate curvature numerator formed from a metric value, its second derivative,
and the Christoffel map at the point. -/
def curvNum (u v : V6 ℝ) : ℝ :=
  (D u v v u + D v u u v - D u u v v - D v v u u) / 2 +
    A (B u v) (B u v) - A (B u u) (B v v)

/-- Positive definiteness gives positive Gram area on each independent pair. -/
theorem areaSq_pos (ha : ∀ u v, A u v = A v u) (hp : ∀ u, u ≠ 0 → 0 < A u u)
    (u v : V6 ℝ) (hi : Independent u v) : 0 < areaSq A u v := by
  change ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0 at hi
  have hu : u ≠ 0 := by
    intro h
    exact one_ne_zero (hi 1 0 (by simp [h])).1
  have huu := hp u hu
  let w := (-(A u v)) • u + (A u u) • v
  have hw : w ≠ 0 := fun h ↦ huu.ne' (hi _ _ h).2
  have hwA : A w w = A u u * areaSq A u v := by
    simp only [w, areaSq, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ha v u]
    ring
  exact pos_of_mul_pos_right (hwA ▸ hp w hw) huu.le

/-- Changing the generators multiplies the Gram determinant by the squared determinant. -/
theorem areaSq_basis (ha : ∀ u v, A u v = A v u) (u v : V6 ℝ) (a b c d : ℝ) :
    areaSq A (a • u + b • v) (c • u + d • v) = (a * d - b * c) ^ 2 * areaSq A u v := by
  simp only [areaSq, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ha v u]
  ring

/-- Each of the two alternations contributes one determinant, in slots 1 and 3, then 2 and 4. -/
private theorem derivative_basis (u v : V6 ℝ) (a b c d : ℝ) :
    let x := a • u + b • v
    let y := c • u + d • v
    D x y y x + D y x x y - D x x y y - D y y x x =
      (a * d - b * c) ^ 2 * (D u v v u + D v u u v - D u u v v - D v v u u) := by
  intro x y
  have h₁ (s t : V6 ℝ) : D x s y t - D y s x t =
      (a * d - b * c) * (D u s v t - D v s u t) := by
    simp only [x, y, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  have h₂ (s t : V6 ℝ) : D s y t x - D s x t y =
      (a * d - b * c) * (D s v t u - D s u t v) := by
    simp only [x, y, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  linear_combination h₁ y x - h₁ x y + (a * d - b * c) * (h₂ u v - h₂ v u)

/-- The Christoffel contribution has the same determinant law as the second derivative term. -/
private theorem christoffel_basis (ha : ∀ u v, A u v = A v u) (hb : ∀ u v, B u v = B v u)
    (u v : V6 ℝ) (a b c d : ℝ) :
    let x := a • u + b • v
    let y := c • u + d • v
    A (B x y) (B x y) - A (B x x) (B y y) =
      (a * d - b * c) ^ 2 * (A (B u v) (B u v) - A (B u u) (B v v)) := by
  dsimp only
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, hb v u, ha (B u v) (B u u), ha (B v v) (B u u), ha (B v v) (B u v)]
  ring

/-- Changing the generators multiplies the curvature numerator by the squared determinant. -/
theorem curvNum_basis (ha : ∀ u v, A u v = A v u) (hb : ∀ u v, B u v = B v u)
    (u v : V6 ℝ) (a b c d : ℝ) :
    curvNum A D B (a • u + b • v) (c • u + d • v) =
      (a * d - b * c) ^ 2 * curvNum A D B u v := by
  unfold curvNum
  linear_combination (1 / 2 : ℝ) * derivative_basis D u v a b c d +
    christoffel_basis A B ha hb u v a b c d

/-- The quotient of the curvature numerator by squared area is independent of basis. -/
theorem section_basis (ha : ∀ u v, A u v = A v u) (hb : ∀ u v, B u v = B v u)
    (u v : V6 ℝ) (a b c d : ℝ) (h : a * d - b * c ≠ 0) :
    curvNum A D B (a • u + b • v) (c • u + d • v) / areaSq A (a • u + b • v) (c • u + d • v) =
      curvNum A D B u v / areaSq A u v := by
  rw [curvNum_basis A D B ha hb, areaSq_basis A ha, mul_div_mul_left _ _ (pow_ne_zero 2 h)]

end

end Hopf.Ambient
