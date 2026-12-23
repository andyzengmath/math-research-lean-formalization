import Hopf.LiftSplitting

/-!
# Normal splitting at a scaled pair of spheres

The tangential lift can be any right inverse to the projection on tangent vectors.
The radius enters the normal vector with power minus one and its area with power minus two.
-/

noncomputable section
namespace Hopf.Ambient.Cheeger.Parametric

private theorem dot_move_scalar (a : ℝ) (u v : Vec) :
    dot u (a • v) = dot (a • u) v := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem radial_identification {p : E} (hp : unitSphereProduct p) {a : ℝ} (ha : a ≠ 0)
    (X Y Z : Total) (L : E → Total)
    (hl : ∀ w, tangentAt p w → (L w).1 + orbit (a • p) (L w).2 = a • w)
    (ht : ∀ w, tangentAt p w → pair Z (L w) = 0)
    (hv : ∀ b, pair Z (vertical (a • p) b) = 0)
    (h₁ : dot (a • p.1) Z.1.1 = -dot X.1.1 Y.1.1)
    (h₂ : dot (a • p.2) Z.1.2 = -dot X.1.2 Y.1.2) :
    Z = a⁻¹ • normalPart p X Y := by
  have move (w : E) : dot6 Z.1 (a • w) = dot6 (a • Z.1) w := by
    simp only [dot6, Prod.smul_fst, Prod.smul_snd, dot_move_scalar]
  have orth (w : E) (hw : tangentAt p w) : dot6 (a • Z.1) w = 0 := by
    have decomp : L w = (a • w, 0) + vertical (a • p) (L w).2 := by
      apply Prod.ext
      · simpa [vertical, sub_eq_add_neg] using eq_sub_of_add_eq (hl w hw)
      · simp [vertical]
    have h := ht w hw
    rw [decomp, pair_add_right, hv, add_zero] at h
    rw [← move]
    simpa [pair, dot] using h
  have horbit (b : Vec) : orbit (a • p) b = a • orbit p b := by
    ext <;> simp [orbit, cross, smul_eq_mul] <;> ring
  have hrot := hv Z.2
  rw [pair_vertical, ← orbit_adjoint, dot6_comm, horbit, move,
    orth _ (orbit_tangent p _)] at hrot
  have hz : Z.2 = 0 := (dot_zero_iff _).mp (by linarith)
  have hv' (b : Vec) : pair (a • Z) (vertical p b) = 0 := by
    rw [pair_vertical, ← orbit_adjoint, dot6_comm]
    change 2 * dot (a • Z.2) b - dot6 (a • Z.1) (orbit p b) = 0
    simp [hz, orth _ (orbit_tangent p b), dot]
  have hn := normal_identification hp X Y (a • Z)
    (fun w hw => (pair_lift p w (a • Z) hv').trans (orth w hw)) hv'
    ((dot_move_scalar a _ _).trans h₁) ((dot_move_scalar a _ _).trans h₂)
  rw [← hn, inv_smul_smul₀ ha]

theorem radial_areas {p : E} (hp : unitSphereProduct p) (a : ℝ) (X Y : Total)
    (P Q R S T : Total) (hP : (1/2 : ℝ) • (P + P) = a⁻¹ • normalPart p X X)
    (hQ : (1/2 : ℝ) • (Q + Q) = a⁻¹ • normalPart p Y Y)
    (hR : (1/2 : ℝ) • (R + S) = a⁻¹ • normalPart p X Y) (ht : R - S = T) :
    pair Q P - pair R S = (a ^ 2)⁻¹ * areas X Y + 1/4 * pair T T := by
  have scale (U V : Total) : (a ^ 2)⁻¹ * pair U V = pair (a⁻¹ • U) (a⁻¹ • V) := by
    rw [pair_smul, pair_smul_right, ← inv_pow, pow_two, mul_assoc]
  rw [← normal_areas hp, mul_sub, scale, scale, ← hP, ← hQ, ← hR, ← ht]
  simp only [pair_smul, pair_smul_right, pair_add, pair_add_right, pair_sub, pair_sub_right,
    pair_symm S R]
  ring

end Hopf.Ambient.Cheeger.Parametric
