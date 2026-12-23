import Hopf.Lift

/-!
# Differentiating the moving Cheeger frame

The angular velocity acts on the two sphere components by the full infinitesimal
rotation and on the rotation component by half that rotation.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient.Cheeger

private def pairB : Total →L[ℝ] Total →L[ℝ] ℝ :=
  let b := LinearMap.mk₂ ℝ pair pair_add pair_smul pair_add_right
    (fun s X Y ↦ pair_smul_right s X Y)
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp b)

private def spinB : Vec →L[ℝ] Total →L[ℝ] Total := by
  let b := LinearMap.mk₂ ℝ spin
    (by
      intro a b X
      ext <;> simp [spin, orbit, cross] <;> ring)
    (by
      intro r a X
      ext <;> simp [spin, orbit, cross, smul_eq_mul] <;> ring)
    (by
      intro a X Y
      ext <;> simp [spin, orbit, cross] <;> ring)
    (by
      intro r a X
      ext <;> simp [spin, orbit, cross, smul_eq_mul] <;> ring)
  exact LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp b)

private theorem spin_smooth {a : E → Vec} {X : E → Total} {z : E}
    (ha : ContDiffAt ℝ ∞ a z) (hx : ContDiffAt ℝ ∞ X z) :
    ContDiffAt ℝ ∞ (fun y ↦ spin (a y) (X y)) z :=
  ((spinB.contDiff.contDiffAt.comp z ha).clm_apply hx)

/-- Smooth moving-frame differentiation in a fixed coordinate direction. -/
theorem D_smooth {a : E → Vec} {X : E → Total} {z : E}
    (ha : ContDiffAt ℝ ∞ a z) (hx : ContDiffAt ℝ ∞ X z) (u : E) :
    ContDiffAt ℝ ∞ (D a X u) z :=
  ((hx.fderiv_right (by simp)).clm_apply contDiffAt_const).sub (spin_smooth ha hx)

private theorem pair_spin (q : Vec) (X Y : Total) :
    pair (spin q X) Y = dot q (defect X Y) := by
  simp only [pair, spin, orbit_adjoint, defect, dot, orbitAdj, cross, add3, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The weighted pairing obeys the product rule for the moving-frame derivative. -/
theorem pair_derivative {X Y : E → Total} {z : E}
    (hx : ContDiffAt ℝ ∞ X z) (hy : ContDiffAt ℝ ∞ Y z) (a : E → Vec) (u : E) :
    fderiv ℝ (fun y ↦ pair (X y) (Y y)) z u =
      pair (D a X u z) (Y z) + pair (X z) (D a Y u z) := by
  have h := pairB.fderiv_of_bilinear (hx.differentiableAt (by simp))
    (hy.differentiableAt (by simp))
  change fderiv ℝ (fun y ↦ pairB (X y) (Y y)) z u = _
  rw [h]
  change pair (X z) (fderiv ℝ Y z u) + pair (fderiv ℝ X z u) (Y z) = _
  rw [D, D, pair_sub, pair_sub_right, pair_symm (X z) (spin _ _), pair_spin, pair_spin,
    defect_swap (X z) (Y z)]
  simp only [dot, Prod.fst_neg, Prod.snd_neg]
  ring

private theorem derivative_D {a : E → Vec} {X : E → Total} {z : E}
    (ha : ContDiffAt ℝ ∞ a z) (hx : ContDiffAt ℝ ∞ X z) (u v : E) :
    fderiv ℝ (D a X v) z u = fderiv ℝ (fderiv ℝ X) z u v -
      (spin (a z) (fderiv ℝ X z u) + spin (fderiv ℝ a z u) (X z)) := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ X) z := hx.fderiv_right (by simp)
  have he := (hd.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have hs := spinB.hasFDerivAt_of_bilinear (ha.differentiableAt (by simp)).hasFDerivAt
    (hx.differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (fun y ↦ fderiv ℝ X y v - spinB (a y) (X y)) z u = _
  rw [(he.fun_sub hs).fderiv]
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  rfl

private theorem commutator {a b : E → Vec} {W : E → Total} {z : E}
    (ha : ContDiffAt ℝ ∞ a z) (hb : ContDiffAt ℝ ∞ b z) (hw : ContDiffAt ℝ ∞ W z) (u v : E) :
    D a (D b W v) u z - D b (D a W u) v z =
      spin (fderiv ℝ a z v - fderiv ℝ b z u) (W z) +
        (spin (a z) (spin (b z) (W z)) - spin (b z) (spin (a z) (W z))) := by
  have hh := hw.isSymmSndFDerivAt (by simp) u v
  change fderiv ℝ (D b W v) z u - spinB (a z) (D b W v z) -
    (fderiv ℝ (D a W u) z v - spinB (b z) (D a W u z)) = _
  rw [derivative_D hb hw, derivative_D ha hw, hh]
  simp only [D, map_sub]
  change _ = (spinB (fderiv ℝ a z v - fderiv ℝ b z u)) (W z) + _
  rw [map_sub, sub_apply]
  simp only [show ∀ q X, spinB q X = spin q X from fun _ _ ↦ rfl]
  abel

private theorem contract_spin (X W : Total) (av bu : Vec) :
    pair (spin (av - bu) W +
      (spin X.2 (spin W.2 W) - spin W.2 (spin X.2 W))) X =
      dot (defect X W) (bu - av - cross X.2 W.2) +
        1/2 * dot (cross X.2 W.2) (cross X.2 W.2) := by
  simp only [pair_add, pair_sub, pair_spin]
  simp only [defect, orbitAdj, spin, orbit, cross, dot, add3,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-- The commutator contracted against the first vector of the two-plane. -/
theorem moving_commutator (Y : E → E → Total) (hy : ∀ v, ContDiff ℝ ∞ (Y v)) (u v z : E) :
    let X := Y u z
    let W := Y v z
    let R := D (omega Y u) (second Y v v) u z - D (omega Y v) (second Y u v) v z
    pair R X = dot (defect X W) (twist (omega Y u) (omega Y v) u v z) +
      1/2 * dot (cross X.2 W.2) (cross X.2 W.2) := by
  dsimp only
  unfold second
  rw [commutator (a := omega Y u) (b := omega Y v) (W := Y v) (z := z)
    (hy u |>.contDiffAt.snd) (hy v |>.contDiffAt.snd) (hy v |>.contDiffAt) u v]
  exact contract_spin _ _ _ _

end Hopf.Ambient.Cheeger
