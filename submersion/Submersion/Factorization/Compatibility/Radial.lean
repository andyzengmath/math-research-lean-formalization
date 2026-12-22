module

public import Submersion.Factorization.Compatibility.Polar

/-!
# Radial first-jet compatibility with the one-sixth coefficient

Two mixed tests of the second derivative remove both transverse
accelerations from a test of the third derivative.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compatibility

open Lift

variable {p q : ℕ} {δ x : ℝ} {F : Fin p → Fin q → ℝ → ℝ}
  {n : Fin p → ℝ → ℝ} {m : Fin q → ℝ → ℝ} {h : ℝ → ℝ}

theorem eliminate {u v r a b t D E G : ℝ}
    (d : |r| ≤ D) (l : |a| ≤ E) (k : |b| ≤ E) (w : |t| ≤ G)
    (eq : 6*r*u*v = 3*a*v + 3*b*u - t) :
    |r| * min (max 1 u) (max 1 v) ≤ D + E + 1/6 * G := by
  have ne := (abs_nonneg _).trans l
  have ng := (abs_nonneg _).trans w
  rw [← max_min_distrib_left]
  rcases le_total (min u v) 1 with small | big
  · rw [max_eq_left small, mul_one]
    linarith
  rw [max_eq_right big]
  have p := big.trans (min_le_max (a := u) (b := v))
  have pu : 0 ≤ u := zero_le_one.trans (big.trans (min_le_left _ _))
  have pv : 0 ≤ v := zero_le_one.trans (big.trans (min_le_right _ _))
  have e := calc
    |6*r*u*v| = |3*a*v + 3*b*u - t| := congrArg _ eq
    _ ≤ |3*a*v| + |3*b*u| + |t| :=
      (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  simp only [abs_mul, abs_of_nonneg pu, abs_of_nonneg pv, Nat.abs_ofNat] at e
  have a₁ := mul_le_mul l (le_max_right u v) pv ne
  have a₂ := mul_le_mul k (le_max_left u v) pu ne
  have a₃ := le_mul_of_one_le_right ng p
  apply le_of_mul_le_mul_right _ (show 0 < max u v from zero_lt_one.trans_le p)
  rw [mul_assoc |r|, min_mul_max]
  have nd := mul_nonneg ((abs_nonneg _).trans d) (zero_le_one.trans p)
  linarith only [e, a₁, a₂, a₃, nd, w]

def gauge (n : Fin p → ℝ → ℝ) (x : ℝ) := max 1 (speed n x)

theorem Form.radial_bound (d : Form F δ h n m) (hx : x ∈ Ioo 0 δ) :
    |deriv h x| * min (gauge n x) (gauge m x) ≤
      cost F 1 x + cost F 2 x + 1/6 * cost F 3 x := by
  have a := d.left.axis_jet hx
  have b := d.right.axis_jet hx
  have l := d.left.tangent_jet hx
  have r := d.right.tangent_jet hx
  have e := d.radial.contDiffAt (isOpen_Ioo.mem_nhds hx)
  apply eliminate (d.first_bound hx).1
    (d.bound hx 2 (d.left.tangent_bound hx) (d.right.axis_bound hx))
    (d.bound hx 2 (d.left.axis_bound hx) (d.right.tangent_bound hx))
    (d.bound hx 3 (d.left.tangent_bound hx) (d.right.tangent_bound hx))
  rw [third e (d.left.regular hx _) (d.right.regular hx _) l.1 r.1,
    second e (d.left.regular hx _) (d.right.regular hx _),
    second e (d.left.regular hx _) (d.right.regular hx _),
    a.1, a.2, b.1, b.2, l.1, l.2, r.1, r.2]
  ring

theorem Form.product_bound (d : Form F δ h n m) (hx : x ∈ Ioo 0 δ) :
    h x * gauge n x * gauge m x ≤ cost F 0 x + cost F 1 x + cost F 2 x := by
  obtain ⟨_, l, r⟩ := d.first_bound hx
  have b := d.mixed_bound hx
  have e : cost F 0 x = h x := by simpa [cost] using d.magnitude hx
  have c := cost_nonneg F 1 x
  have g := cost_nonneg F 2 x
  have p := d.pos _ hx
  rw [e, gauge, gauge, mul_max_of_nonneg _ _ p.le, mul_one,
    mul_max_of_nonneg _ _ (p.le.trans (le_max_left _ _)), mul_one,
    max_mul_of_nonneg _ _ (speed_nonneg _ _)]
  exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))

end Submersion.Factorization.Compatibility
