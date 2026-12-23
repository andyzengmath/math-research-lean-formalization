import Hopf.CheegerRotation

/-!
# Left-invariant fields on the rotation factor

In left angular coordinates the metric is the Euclidean dot product scaled by
`1/t`. The Lie bracket is the vector product, and the Levi-Civita connection on
left-invariant fields is half the bracket.
-/

noncomputable section

namespace Hopf.Ambient.Cheeger.Parametric

def leftField (x : Vec) (R : End3) : End3 := R.comp (infinitesimal x)

theorem leftField_comp (x : Vec) (S R : End3) :
    leftField x (S.comp R) = S.comp (leftField x R) := rfl

theorem leftField_fderiv (x : Vec) (R S : End3) :
    fderiv ℝ (leftField x) R S = leftField x S := by
  let L := (ContinuousLinearMap.compL ℝ Vec Vec Vec).flip (infinitesimal x)
  change fderiv ℝ L R S = L S
  rw [L.fderiv]

theorem infinitesimal_commutator (x y : Vec) :
    (infinitesimal x).comp (infinitesimal y) - (infinitesimal y).comp (infinitesimal x) =
      infinitesimal (cross x y) := by
  apply ContinuousLinearMap.ext
  intro z
  change cross x (cross y z) - cross y (cross x z) = cross (cross x y) z
  ext <;> simp [cross] <;> ring

theorem leftField_bracket (x y : Vec) (R : End3) :
    fderiv ℝ (leftField y) R (leftField x R) - fderiv ℝ (leftField x) R (leftField y R) =
      leftField (cross x y) R := by
  rw [leftField_fderiv, leftField_fderiv]
  unfold leftField
  rw [← infinitesimal_commutator]
  apply ContinuousLinearMap.ext
  intro z
  exact (map_sub R _ _).symm

def rotMetric (t : ℝ) (x y : Vec) : ℝ := t⁻¹ * dot x y

def rotConnection (x y : Vec) : Vec := (1 / 2 : ℝ) • cross x y

theorem upstairs_rotMetric (t : ℝ) (x y : Vec) :
    upstairs t (0, x) (0, y) = rotMetric t x y := by
  simp [upstairs, rotMetric, dot6, dot]

theorem rotMetric_symm (t : ℝ) (x y : Vec) : rotMetric t x y = rotMetric t y x := by
  unfold rotMetric
  rw [dot_comm]

private theorem rotMetric_sub (t : ℝ) (x y z : Vec) :
    rotMetric t (x - y) z = rotMetric t x z - rotMetric t y z := by
  simp [rotMetric, dot]
  ring

theorem rotConnection_torsion (x y : Vec) :
    rotConnection x y - rotConnection y x = cross x y := by
  ext <;> simp [rotConnection, cross, smul_eq_mul] <;> ring

theorem rotConnection_metric (t : ℝ) (x y z : Vec) :
    rotMetric t (rotConnection x y) z + rotMetric t y (rotConnection x z) = 0 := by
  simp [rotMetric, rotConnection, cross, dot, smul_eq_mul]
  ring

/-- Koszul's identity in a left-invariant frame, for any compatible torsion-free rule. -/
theorem rotKoszul (t : ℝ) (C : Vec → Vec → Vec)
    (torsion : ∀ x y, C x y - C y x = cross x y)
    (compat : ∀ x y z, rotMetric t (C x y) z + rotMetric t y (C x z) = 0)
    (x y z : Vec) :
    2 * rotMetric t (C x y) z = rotMetric t (cross x y) z - rotMetric t (cross y z) x +
      rotMetric t (cross z x) y := by
  have skew (a b c : Vec) : rotMetric t (C a b) c + rotMetric t (C a c) b = 0 := by
    rw [rotMetric_symm t (C a c)]
    exact compat a b c
  rw [← torsion x y, ← torsion y z, ← torsion z x]
  simp only [rotMetric_sub]
  linarith only [skew x y z, skew y x z, skew z x y]

theorem rotConnection_koszul (t : ℝ) (x y z : Vec) :
    2 * rotMetric t (rotConnection x y) z = rotMetric t (cross x y) z -
      rotMetric t (cross y z) x + rotMetric t (cross z x) y :=
  rotKoszul t rotConnection rotConnection_torsion (rotConnection_metric t) x y z

theorem rotConnection_unique {t : ℝ} (ht : 0 < t) (C : Vec → Vec → Vec)
    (torsion : ∀ x y, C x y - C y x = cross x y)
    (compat : ∀ x y z, rotMetric t (C x y) z + rotMetric t y (C x z) = 0) :
    C = rotConnection := by
  funext x y
  have h (z : Vec) : rotMetric t (C x y - rotConnection x y) z = 0 := by
    rw [rotMetric_sub]
    linarith only [rotKoszul t C torsion compat x y z, rotConnection_koszul t x y z]
  apply sub_eq_zero.mp
  apply (dot_zero_iff _).mp
  exact (mul_eq_zero.mp (h _)).resolve_left (inv_ne_zero ht.ne')

theorem rotConnection_curvature (t : ℝ) (x y : Vec) :
    rotMetric t (rotConnection x (rotConnection y y) - rotConnection y (rotConnection x y) -
      rotConnection (cross x y) y) x = 1 / (4 * t) * crossSq x y := by
  simp [rotMetric, rotConnection, crossSq, cross, dot, smul_eq_mul, div_eq_mul_inv]
  ring

end Hopf.Ambient.Cheeger.Parametric
