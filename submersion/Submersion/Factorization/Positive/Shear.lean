module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# An elementary two-dimensional quartic estimate

After a shear the relevant quartic becomes quadratic in the real
variable. Testing the quadratic at two pairs of arguments controls
the off-diagonal linear term independently of the radial velocity.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

/-- The Taylor polynomial in the reciprocal displacement. The four
arguments are scalar projections of w and its first three derivatives. -/
def quartic (s v a c e x : ℝ) :=
  (s*x^2 + v*x)^2 + s*a*x^2 + (v*a + s*c/3)*x + e

def pencil (A B U V t x y : ℝ) :=
  A*x^2 + B*x + 1 + U^2 + 2*y*(U + V*x) + y^2*(x^2 + 2*t*x + 1)

theorem pencil_bound {A B U V t H : ℝ} (p : 1 ≤ H) (small : A ≤ H^2) (ht : t^2 ≤ 1)
    (pos : ∀ x y, 0 ≤ pencil A B U V t x y) : V - t*U ≤ 4*H := by
  have hp : 0 < H := by linarith
  have h1 : 1 ≤ H^2 := one_le_pow₀ p
  rcases le_or_gt (U^2) (H^2) with low | high
  · have l := pos 1 (-H)
    have r := pos (-1) H
    unfold pencil at l r
    have b : -t*U ≤ H := by
      apply (le_abs_self _).trans
      rw [abs_mul, abs_neg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le_of_sq_le_sq
        (by simpa using ht : t^2 ≤ (1:ℝ)^2) zero_le_one)).trans
          (abs_le_of_sq_le_sq low hp.le)
    apply (mul_le_mul_iff_of_pos_left hp).mp
    linarith only [l, r, low, small, h1, mul_le_mul_of_nonneg_left b hp.le, sq_nonneg H]
  have u : U ≠ 0 := by rintro rfl; nlinarith
  have left : 0 ≤ A*H^2 + B*H*U + U^2 + U^2*H^2 - 2*U^2*H*(V-t*U) := by
    refine (mul_nonneg (sq_nonneg U) (pos (H/U) (-U))).trans_eq ?_
    unfold pencil
    field_simp
    ring
  have right : 0 ≤ A*U^2 - B*U*H + (1+U^2)*H^2 := by
    refine (mul_nonneg (sq_nonneg H) (pos (-U/H) 0)).trans_eq ?_
    unfold pencil
    field_simp
    ring
  apply (mul_le_mul_iff_of_pos_left (show 0 < U^2*H by positivity)).mp
  linarith only [left, right, mul_le_mul_of_nonneg_right small (sq_nonneg U),
    mul_le_mul_of_nonneg_right small (sq_nonneg H),
    mul_le_mul_of_nonneg_right high.le (sq_nonneg H),
    mul_le_mul_of_nonneg_left h1 (sq_nonneg U), high, sq_nonneg (U*H)]

def form (S U A K t V x y : ℝ) :=
  (S*x^2+U*x)^2 + S*A*x^2 + K*x + 1 +
    2*y*((S*x^2+U*x)*(x+t)+V*x) + y^2*(x^2+2*t*x+1)

theorem shear (S U A K t V x y : ℝ) :
    form S U A K t V x (y-(S*x+U-S*t)) =
      pencil (S^2*(1-t^2)+S*A-2*S*V) (K+2*(S*t-U)*(V-S*(1-t^2))) (S*t-U)
        (V+t*(S*t-U)-S*(1-t^2)) t x y := by
  unfold form pencil
  ring

theorem normalized_bound {S U A K t δ : ℝ} (p : 0 ≤ S) (ht : t^2 ≤ 1)
    (h4 : -1 ≤ t^2 + 2*δ)
    (pos : ∀ x y, 0 ≤ form S U A K t (A/2+δ*S) x y) : A ≤ 20*(1+S) := by
  let V := A/2+δ*S
  have le : S^2*(1-t^2)+S*A-2*S*V ≤ (1+2*S)^2 := by
    unfold V
    linarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg S), p, sq_nonneg S]
  have est := pencil_bound (by linarith : 1 ≤ 1+2*S) le ht fun x y ↦
    (pos x (y-(S*x+U-S*t))).trans_eq (shear S U A K t V x y)
  unfold V at est
  have d : -1 ≤ δ := by linarith
  linarith only [est, mul_le_mul_of_nonneg_right d p, mul_nonneg p (sq_nonneg t), p]

/-- With b nonzero, positivity in the plane of the value and velocity
bounds a by the acceleration scale plus its square times s/b². -/
theorem cross_bound {s v a c b T d L : ℝ} (sp : 0 < s) (p : 0 < L) (bp : 0 < b)
    (hT : T^2 ≤ 4*L^2) (h4 : -L^2 ≤ T^2/4 + b*d/3)
    (pos : ∀ x y, 0 ≤ quartic s (v+y*b) (a+y*T) (c+y*d) (L^2*(1+y^2)) x) :
    a*b^2 ≤ 20*(L*b^2+L^2*s) := by
  have ht : (T/(2*L))^2 ≤ 1 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith
  have hh : -1 ≤ (T/(2*L))^2 + 2*(b*d/(6*L^2)) := by
    field_simp
    linarith
  have eq (x y : ℝ) :
      quartic s (v+y*b) (a+y*T) (c+y*d) (L^2*(1+y^2)) (L/b*x) / L^2 =
        form (s*L/b^2) (v/b) (a/L) ((v*a+s*c/3)/(b*L)) (T/(2*L))
          (a/L/2 + b*d/(6*L^2)*(s*L/b^2)) x y := by
    unfold quartic form
    field_simp
    ring
  have est := normalized_bound (by positivity : 0 ≤ s*L/b^2) ht hh fun x y ↦
    (div_nonneg (pos _ y) (sq_nonneg L)).trans_eq (eq x y)
  field_simp at est
  linarith only [est]

end Submersion.Factorization.Positive
