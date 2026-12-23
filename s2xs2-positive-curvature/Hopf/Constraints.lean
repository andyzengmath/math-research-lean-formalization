import Hopf.Lift

/-!
# Differentiating the horizontal lift

The projection and horizontal equations determine the antisymmetric part, the vertical
pairings, and the two radial pairings of the moving-frame derivative.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient.Cheeger

private def bundleBilinear
    {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (b : A →ₗ[ℝ] B →ₗ[ℝ] C) : A →L[ℝ] B →L[ℝ] C :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp b)

local macro "coords" : tactic => `(tactic|
  (simp only [orbit, orbitAdj, cross, dot, add3, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg,
    Prod.snd_neg, smul_eq_mul] <;> ring))

private def orbitMap : E →L[ℝ] Vec →L[ℝ] E :=
  bundleBilinear <| LinearMap.mk₂ ℝ orbit
    (by intros; ext <;> coords) (by intros; ext <;> coords)
    (by intros; ext <;> coords) (by intros; ext <;> coords)

private def adjMap : E →L[ℝ] E →L[ℝ] Vec :=
  bundleBilinear <| LinearMap.mk₂ ℝ orbitAdj
    (by intros; ext <;> coords) (by intros; ext <;> coords)
    (by intros; ext <;> coords) (by intros; ext <;> coords)

private def dotMap : Vec →L[ℝ] Vec →L[ℝ] ℝ :=
  bundleBilinear <| LinearMap.mk₂ ℝ dot
    (by intros; coords) (by intros; coords) (by intros; coords) (by intros; coords)

private theorem derivBilinear
    {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L : A →L[ℝ] B →L[ℝ] C) {f : E → A} {g : E → B}
    {df : E →L[ℝ] A} {dg : E →L[ℝ] B} {z : E}
    (hf : HasFDerivAt f df z) (hg : HasFDerivAt g dg z) :
    HasFDerivAt (fun t ↦ L (f t) (g t))
      ((L (f z)).comp dg + (L.comp df).flip (g z)) z :=
  (L.hasFDerivAt.comp z hf).clm_apply hg

private theorem eq_direction {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f g : E → A} {df dg : E →L[ℝ] A} {z : E} (u : E)
    (hf : HasFDerivAt f df z) (hg : HasFDerivAt g dg z) (he : ∀ t, f t = g t) :
    df u = dg u := by
  obtain rfl := funext he
  exact congrArg (fun l : E →L[ℝ] A ↦ l u) (hf.unique hg)

private theorem proj_direction (q : E → E) (Y : E → E → Total)
    (hq : ContDiff ℝ ∞ q) (hy : ∀ v, ContDiff ℝ ∞ (Y v))
    (hproj : ∀ v z, (Y v z).1 + orbit (q z) (Y v z).2 = fderiv ℝ q z v)
    (u v z : E) :
    (fderiv ℝ (Y v) z u).1 +
        (orbit (q z) (fderiv ℝ (Y v) z u).2 + orbit (fderiv ℝ q z u) (Y v z).2) =
      fderiv ℝ (fderiv ℝ q) z u v := by
  have hp := (hq.differentiable (by simp) z).hasFDerivAt
  have hw := ((hy v).differentiable (by simp) z).hasFDerivAt
  have h₂ := (hq.contDiffAt (x := z)).fderiv_right (by simp : ∞ + 1 ≤ ∞)
  have he := eq_direction u (hw.fst.add (derivBilinear orbitMap hp hw.snd))
    ((h₂.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const v z))
    (hproj v)
  change _ = fderiv ℝ q z 0 + fderiv ℝ (fderiv ℝ q) z u v at he
  rw [map_zero, zero_add] at he
  exact he

private theorem tangency_direction {a b : E → Vec} {da db : E →L[ℝ] Vec} {z : E}
    (ha : HasFDerivAt a da z) (hb : HasFDerivAt b db z)
    (hz : ∀ t, dot (a t) (b t) = 0) (u : E) :
    dot (a z) (db u) = -dot (da u) (b z) := by
  have he := eq_direction u (derivBilinear dotMap ha hb) (hasFDerivAt_const (0 : ℝ) z) hz
  change dot (a z) (db u) + dot (da u) (b z) = 0 at he
  linarith

private theorem torsion_algebra (p : E) (X W Q T : Total)
    (h : Q.1 + (orbit p Q.2 + orbit (X.1 + orbit p X.2) W.2) =
      T.1 + (orbit p T.2 + orbit (W.1 + orbit p W.2) X.2)) :
    (Q - spin X.2 W) - (T - spin W.2 X) =
      vertical p (Q.2 - T.2 - cross X.2 W.2) := by
  have hQ := eq_sub_of_add_eq h
  apply Prod.ext
  · change Q.1 - orbit W.1 X.2 - (T.1 - orbit X.1 W.2) = -orbit p _
    rw [hQ]
    ext <;> coords
  · change Q.2 - (1/2 : ℝ) • cross X.2 W.2 - (T.2 - (1/2 : ℝ) • cross W.2 X.2) =
        Q.2 - T.2 - cross X.2 W.2
    ext <;> coords

private theorem vertical_algebra (p : E) (X W Q : Total)
    (hm : orbitAdj p W.1 = (2 : ℝ) • W.2)
    (hd : orbitAdj p Q.1 + orbitAdj (X.1 + orbit p X.2) W.1 = (2 : ℝ) • Q.2)
    (a : Vec) : pair (Q - spin X.2 W) (vertical p a) = dot (defect X W) a := by
  let B := Q - spin X.2 W
  have derivation :
      orbitAdj (X.1 + orbit p X.2) W.1 + orbitAdj p (orbit W.1 X.2) =
        orbitAdj X.1 W.1 + cross X.2 (orbitAdj p W.1) := by
    ext <;> coords
  have hB : (2 : ℝ) • B.2 - orbitAdj p B.1 = defect X W := by
    calc
      _ = ((2 : ℝ) • Q.2 - orbitAdj p Q.1) + orbitAdj p (orbit W.1 X.2) -
            cross X.2 W.2 := by
          dsimp only [B, spin, Prod.fst_sub, Prod.snd_sub]
          ext <;> coords
      _ = (orbitAdj X.1 W.1 + cross X.2 (orbitAdj p W.1)) - cross X.2 W.2 := by
          rw [← derivation, ← hd, add_sub_cancel_left]
      _ = _ := by
          rw [hm]
          unfold defect
          ext <;> coords
  change pair B (vertical p a) = _
  rw [pair_vertical, ← hB]
  coords

private theorem radial_algebra (p x w q a : Vec)
    (h : dot p q = -dot (x + cross a p) w) :
    dot p (q - cross a w) = -dot x w := by
  calc
    _ = dot p q + dot (x + cross a p) w - dot x w := by coords
    _ = _ := by rw [h]; ring

/-- Antisymmetric, vertical, and radial parts of the derivative of a horizontal lift. -/
theorem lift_derivatives (q : E → E) (Y : E → E → Total)
    (hq : ContDiff ℝ ∞ q) (hy : ∀ v, ContDiff ℝ ∞ (Y v))
    (hproj : ∀ v z, (Y v z).1 + orbit (q z) (Y v z).2 = fderiv ℝ q z v)
    (hperp : ∀ v z, tangentAt (q z) (Y v z).1)
    (hm : ∀ v z, orbitAdj (q z) (Y v z).1 = (2 : ℝ) • (Y v z).2)
    (u v z : E) :
    let X := Y u z
    let W := Y v z
    let B := second Y u v z
    B - second Y v u z = vertical (q z) (twist (omega Y u) (omega Y v) u v z) ∧
    (∀ a : Vec, pair B (vertical (q z) a) = dot (defect X W) a) ∧
    dot (q z).1 B.1.1 = -dot X.1.1 W.1.1 ∧
    dot (q z).2 B.1.2 = -dot X.1.2 W.1.2 := by
  let X := Y u z
  let W := Y v z
  let Q := fderiv ℝ (Y v) z u
  let T := fderiv ℝ (Y u) z v
  have hp := (hq.differentiable (by simp) z).hasFDerivAt
  have hw (w : E) := ((hy w).differentiable (by simp) z).hasFDerivAt
  have hω (w d : E) : fderiv ℝ (omega Y w) z d = (fderiv ℝ (Y w) z d).2 :=
    congrArg (fun l : E →L[ℝ] Vec ↦ l d) (hw w).snd.fderiv
  have hs := (hq.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) u v
  have comm := ((proj_direction q Y hq hy hproj u v z).trans hs).trans
    (proj_direction q Y hq hy hproj v u z).symm
  rw [← hproj u z, ← hproj v z] at comm
  have dm := eq_direction u (derivBilinear adjMap hp (hw v).fst)
    ((hw v).snd.const_smul (2 : ℝ)) (hm v)
  change orbitAdj (q z) Q.1 + orbitAdj (fderiv ℝ q z u) W.1 = (2 : ℝ) • Q.2 at dm
  rw [← hproj u z] at dm
  have h₁ := tangency_direction hp.fst (hw v).fst.fst (fun t ↦ (hperp v t).1) u
  have h₂ := tangency_direction hp.snd (hw v).fst.snd (fun t ↦ (hperp v t).2) u
  change dot (q z).1 Q.1.1 = -dot (fderiv ℝ q z u).1 W.1.1 at h₁
  change dot (q z).2 Q.1.2 = -dot (fderiv ℝ q z u).2 W.1.2 at h₂
  rw [← hproj u z] at h₁ h₂
  refine ⟨?_, vertical_algebra (q z) X W Q (hm v z) dm, ?_, ?_⟩
  · unfold twist
    rw [hω, hω]
    exact torsion_algebra (q z) X W Q T comm
  · exact radial_algebra (q z).1 X.1.1 W.1.1 Q.1.1 X.2 h₁
  · exact radial_algebra (q z).2 X.1.2 W.1.2 Q.1.2 X.2 h₂

end Hopf.Ambient.Cheeger
