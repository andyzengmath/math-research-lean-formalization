import Hopf.CoeffMode
import Hopf.CoeffPath

/-!
# Bending and correction coefficients for the two auxiliary paths
-/

noncomputable section

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Cheeger.Parametric Surface

private abbrev reflected (J : E →L[ℝ] E) (z : Anchor) : Anchor := (J z.1, z.2)

/-- The sign describes the action in the normal coordinates after swapping the two entries. -/
private structure ReflectedFrame (J : E →L[ℝ] E) (z : Anchor) (σ : ℝ) : Prop where
  mem : reflected J z ∈ anchors
  along_map (i : Param) : J (along z i) = along (reflected J z) i
  across_map (n : Param) : J (across z n) = σ • across (reflected J z) n.swap
  cosine : cAxis (reflected J z) = -cAxis z
  sine : sAxis (reflected J z) = -sAxis z

private theorem longitude_neg (m x : Vec) (t : ℝ) :
    -scale3 t (cross m x) = scale3 t (cross m (-x)) := by
  ext <;> dsimp [scale3, cross] <;> ring

private theorem axis_dot_neg (m x : Vec) : dot m (-x) = -dot m x := by
  dsimp [dot]; ring

private theorem reflect_y {z : Anchor} (hz : z ∈ anchors) : ReflectedFrame antipodeY z 1 where
  mem := by
    refine ⟨⟨hz.1.1, ?_⟩, hz.2.1, hz.2.2.1, ?_⟩
    · change dot (-z.1.2) (-z.1.2) = 1
      simpa [dot] using hz.1.2
    · change dot z.2 (-z.1.2) = 0
      rw [axis_dot_neg, hz.2.2.2, neg_zero]
  along_map i := Prod.ext rfl (longitude_neg _ _ _)
  across_map n := by
    rw [one_smul]
    change ((n.1 + n.2) • z.2, -((n.1 - n.2) • z.2)) =
      ((n.2 + n.1) • z.2, (n.2 - n.1) • z.2)
    rw [← neg_smul (n.1 - n.2), neg_sub, add_comm n.1 n.2]
  cosine := axis_dot_neg _ _
  sine := axis_dot_neg _ _

private theorem reflect_x {z : Anchor} (hz : z ∈ anchors) : ReflectedFrame antipodeX z (-1) where
  mem := by
    refine ⟨⟨?_, hz.1.2⟩, hz.2.1, ?_, hz.2.2.2⟩
    · change dot (-z.1.1) (-z.1.1) = 1
      simpa [dot] using hz.1.1
    · change dot z.2 (-z.1.1) = 0
      rw [axis_dot_neg, hz.2.2.1, neg_zero]
  along_map i := Prod.ext (longitude_neg _ _ _) rfl
  across_map n := by
    rw [neg_one_smul]
    change (-((n.1 + n.2) • z.2), (n.1 - n.2) • z.2) =
      (-((n.2 + n.1) • z.2), -((n.2 - n.1) • z.2))
    rw [← neg_smul (n.2 - n.1), neg_sub, add_comm n.1 n.2]
  cosine := by
    change dot (-z.1.1) z.1.2 = -dot z.1.1 z.1.2
    rw [dot_comm, axis_dot_neg, dot_comm]
  sine := by
    change dot (cross z.2 (-z.1.1)) z.1.2 = -dot (cross z.2 z.1.1) z.1.2
    dsimp [dot, cross]; ring

/-- Pulling back both slots by a fixed linear map is itself linear in the form. -/
private def pullSlots (J : E →L[ℝ] E) : Form →L[ℝ] Form :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A ↦ A.bilinearComp J J
    map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
    map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl }

private theorem bend_derivative (J : E →L[ℝ] E) (p N u v : E) :
    fderiv ℝ (bendModes J) p N u v =
      fderiv ℝ (mode eA) p N u v + fderiv ℝ (mode eB) (J p) (J N) (J u) (J v) := by
  have ha := ((mode_smooth eA p).differentiableAt (by simp)).hasFDerivAt
  have hb := ((mode_smooth eB (J p)).differentiableAt (by simp)).hasFDerivAt
  have hp := (pullSlots J).hasFDerivAt.comp p (hb.comp p J.hasFDerivAt)
  exact congrArg (fun L : E →L[ℝ] Form ↦ L N u v) (ha.add hp).fderiv

private theorem reflected_mixed {J : E →L[ℝ] E} {z : Anchor} {σ : ℝ} (hz : z ∈ anchors)
    (h : ReflectedFrame J z σ) (i n : Param) :
    bendModes J z.1 (along z i) (across z n) =
      mixedEntry (cAxis z) (sAxis z) (dot eA z.2) (σ * dot eB z.2) i n := by
  change mode eA z.1 _ _ + mode eB (reflected J z).1 (J _) (J _) = _
  rw [mode_mixed hz, h.along_map, h.across_map, map_smul, mode_mixed h.mem, h.cosine, h.sine]
  dsimp only [smul_eq_mul, mixedEntry, reflected]
  ring

private theorem reflected_height {J : E →L[ℝ] E} {z : Anchor} {σ : ℝ} (hz : z ∈ anchors)
    (h : ReflectedFrame J z σ) (n i j : Param) :
    fderiv ℝ (bendModes J) z.1 (across z n) (along z i) (along z j) =
      heightEntry (cAxis z) (sAxis z) (dot eA z.2) (σ * dot eB z.2) n i j := by
  rw [bend_derivative, mode_height hz, h.across_map, h.along_map, h.along_map, map_smul]
  change _ + σ * (fderiv ℝ (mode eB) (reflected J z).1 _ _ _) = _
  rw [mode_height h.mem, h.cosine, h.sine]
  dsimp only [heightEntry, reflected]
  ring

private theorem correction_relation {c : ℝ} (hc : |c| ≤ 1) :
    directCorrection c = 6 * wulleCorrection c + 1/2 := by
  have h : 2 - c ≠ 0 := by linarith [(abs_le.mp hc).2]
  unfold directCorrection wulleCorrection
  field_simp [h]
  ring

theorem wulle_modes : ModeData wulle (bendModes antipodeY)
    (fun p ↦ (3/2 : ℝ) • correction wulleCorrection p)
    (dot eA) (dot eB) (fun _ ↦ 0) where
  path := wulle_path
  formula t p := by simp only [wulle, smul_smul, mul_comm (3/2 : ℝ)]
  mixed hz i n := by simpa only [one_mul] using reflected_mixed hz (reflect_y hz) i n
  height hz n i j := by simpa only [one_mul] using reflected_height hz (reflect_y hz) n i j
  angular {z} hz i j := by
    change 3/2 * correction wulleCorrection z.1 (angularVector z _) (angularVector z _) = _
    rw [correction_angular hz]
    dsimp [paired, angularEntry, cAxis, splitPair]
    ring

theorem direct_modes : ModeData direct (fun p ↦ (6 : ℝ) • bendModes antipodeX p)
    (fun p ↦ (9 : ℝ) • correction directCorrection p)
    (fun m ↦ 6 * dot eA m) (fun m ↦ -6 * dot eB m)
    (fun m ↦ ((dot eA m)^2 + (dot eB m)^2)/2) where
  path := direct_path
  formula t p := by simp only [direct, smul_smul, mul_comm (6 : ℝ), mul_comm (9 : ℝ)]
  mixed {z} hz i n := by
    change 6 * bendModes antipodeX z.1 (along z i) (across z n) = _
    rw [reflected_mixed hz (reflect_x hz)]
    dsimp only [mixedEntry]
    ring
  height {z} hz n i j := by
    change fderiv ℝ ((6 : ℝ) • bendModes antipodeX) z.1 _ _ _ = _
    rw [fderiv_const_smul_field]
    change 6 * fderiv ℝ (bendModes antipodeX) z.1 (across z n) (along z i) (along z j) = _
    rw [reflected_height hz (reflect_x hz)]
    dsimp only [heightEntry]
    ring
  angular {z} hz i j := by
    change 9 * correction directCorrection z.1 (angularVector z _) (angularVector z _) = _
    rw [correction_angular hz]
    have hc := cAxis_abs hz
    have hm : |-(cAxis z)| ≤ 1 := by simpa only [abs_neg] using hc
    unfold cAxis at hc hm
    unfold paired
    rw [correction_relation hc, correction_relation hm]
    dsimp [angularEntry, cAxis, splitPair]
    ring

end Hopf.Ambient.Reduction.Auxiliary
