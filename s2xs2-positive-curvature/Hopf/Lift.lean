import Hopf.ChartRegularity
import Hopf.Riemann

/-!
# Horizontal and vertical vectors for the Cheeger background

Vectors upstairs have two sphere components and a rotation component.
Their pairing is in units of 3/2. The angular velocity of the moving
frame acts with weight one on sphere vectors and one half on rotations.
-/

noncomputable section

namespace Hopf.Ambient.Cheeger

abbrev Vec := V3 ℝ
abbrev Total := E × Vec

def pair (X Y : Total) : ℝ := dot6 X.1 Y.1 + 2 * dot X.2 Y.2

def vertical (q : E) (a : Vec) : Total := (-orbit q a, a)

def lift (q u : E) : Total :=
  let a := solve3 q (orbitAdj q u)
  (u - orbit q a, a)

def spin (a : Vec) (X : Total) : Total := (orbit X.1 a, (1/2 : ℝ) • cross a X.2)

def D (a : E → Vec) (X : E → Total) (u z : E) : Total :=
  fderiv ℝ X z u - spin (a z) (X z)

def twist (a b : E → Vec) (u v z : E) : Vec :=
  fderiv ℝ b z u - fderiv ℝ a z v - cross (a z) (b z)

def defect (X Y : Total) : Vec := orbitAdj X.1 Y.1 + cross X.2 Y.2

def omega (Y : E → E → Total) (u z : E) : Vec := (Y u z).2

def second (Y : E → E → Total) (u v z : E) : Total := D (omega Y u) (Y v) u z

def position (p z : E) : E := chart p (proj p z)

def field (p u z : E) : Total := lift (position p z) (velocity p z u)

theorem pair_symm (X Y : Total) : pair X Y = pair Y X := by
  rw [pair, dot6_comm, dot_comm, pair]

theorem pair_add (X Y Z : Total) : pair (X + Y) Z = pair X Z + pair Y Z := by
  simp only [pair, dot6, dot, Prod.fst_add, Prod.snd_add]
  ring

theorem pair_sub (X Y Z : Total) : pair (X - Y) Z = pair X Z - pair Y Z := by
  simp only [pair, dot6, dot, Prod.fst_sub, Prod.snd_sub]
  ring

theorem pair_smul (a : ℝ) (X Y : Total) : pair (a • X) Y = a * pair X Y := by
  simp only [pair, dot6, dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem pair_add_right (X Y Z : Total) : pair X (Y + Z) = pair X Y + pair X Z := by
  rw [pair_symm, pair_add, pair_symm Y, pair_symm Z]

theorem pair_sub_right (X Y Z : Total) : pair X (Y - Z) = pair X Y - pair X Z := by
  rw [pair_symm, pair_sub, pair_symm Y, pair_symm Z]

theorem pair_smul_right (a : ℝ) (X Y : Total) : pair X (a • Y) = a * pair X Y := by
  rw [pair_symm, pair_smul, pair_symm Y]

theorem pair_nonneg (X : Total) : 0 ≤ pair X X := by
  have h := dot_self_nonneg X.1.1
  have k := dot_self_nonneg X.1.2
  have l := dot_self_nonneg X.2
  unfold pair dot6
  linarith

theorem dot_zero_iff (x : Vec) : dot x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold dot at h
    have ha := sq_nonneg x.1
    have hb := sq_nonneg x.2.1
    have hc := sq_nonneg x.2.2
    ext <;> change _ = (0 : ℝ) <;> nlinarith
  · rintro rfl
    simp [dot]

theorem pair_zero_iff (X : Total) : pair X X = 0 ↔ X = 0 := by
  constructor
  · intro h
    have ha := dot_self_nonneg X.1.1
    have hb := dot_self_nonneg X.1.2
    have hc := dot_self_nonneg X.2
    unfold pair dot6 at h
    exact Prod.ext (Prod.ext ((dot_zero_iff X.1.1).mp (by linarith))
      ((dot_zero_iff X.1.2).mp (by linarith))) ((dot_zero_iff X.2).mp (by linarith))
  · rintro rfl
    simp [pair, dot6, dot]

theorem pair_vertical (q : E) (X : Total) (a : Vec) :
    pair X (vertical q a) = 2 * dot X.2 a - dot a (orbitAdj q X.1) := by
  have hn : dot6 X.1 (-orbit q a) = -dot6 (orbit q a) X.1 := by
    rw [dot6_comm]
    simp only [dot6, dot, Prod.fst_neg, Prod.snd_neg]
    ring
  rw [pair, vertical, hn, orbit_adjoint]
  ring

theorem defect_swap (X Y : Total) : defect Y X = -defect X Y := by
  ext <;> simp [defect, orbitAdj, add3, cross] <;> ring

end Hopf.Ambient.Cheeger
