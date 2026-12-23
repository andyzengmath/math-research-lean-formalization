import Hopf.ProfileAtlas

/-!
# Coefficients of the two auxiliary paths on a common great-circle torus
-/

noncomputable section

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation

def wulleWeight (C : ℝ) : ℝ := (11 - C) / (96 * (4 + C))

def directWeight (C : ℝ) : ℝ := (11 - C) / (8 * (4 + C))

def paired (j : ℝ → ℝ) (z : Anchor) : ℝ :=
  (dot eA z.2)^2 * j (dot z.1.1 z.1.2) + (dot eB z.2)^2 * j (-dot z.1.1 z.1.2)

private theorem paired_lower {j : ℝ → ℝ} {a : ℝ} {z : Anchor} (hz : z ∈ anchors)
    (hj : ∀ C, |C| ≤ 1 → a ≤ j C) : a * tiltSq z ≤ paired j z := by
  have hc := cosine_le hz
  unfold paired tiltSq
  rw [mul_add]
  exact add_le_add (by rw [mul_comm]; gcongr; exact hj _ hc)
    (by rw [mul_comm]; gcongr; exact hj _ (by simpa only [abs_neg] using hc))

theorem wulle_lower {z : Anchor} (hz : z ∈ anchors) :
    1/48 * tiltSq z ≤ paired wulleWeight z := by
  apply paired_lower hz
  intro C hC
  obtain ⟨hl, hu⟩ := abs_le.mp hC
  apply (le_div_iff₀ (show 0 < 96 * (4 + C) by linarith)).mpr
  linarith

theorem direct_lower {z : Anchor} (hz : z ∈ anchors) :
    1/4 * tiltSq z ≤ paired directWeight z := by
  apply paired_lower hz
  intro C hC
  obtain ⟨hl, hu⟩ := abs_le.mp hC
  apply (le_div_iff₀ (show 0 < 8 * (4 + C) by linarith)).mpr
  linarith

theorem paired_zero (j : ℝ → ℝ) {z : Anchor} (h : tiltSq z = 0) : paired j z = 0 := by
  obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
  simp [paired, ha, hb]

/-- Orthogonal projection onto the line of the unit normal to the great circle. -/
def axisProjection (e m : Vec) : Vec := scale3 (dot e m) m

theorem axisProjection_orthogonal (e : Vec) {m : Vec} (hm : dot m m = 1) :
    dot m (e - axisProjection e m) = 0 := by
  have sub (x y : Vec) : dot m (x - y) = dot m x - dot m y := by simp [dot]; ring
  rw [sub, axisProjection, dot_scale_right, hm, mul_one, dot_comm m e, sub_self]

/-- Euclidean coordinates equip the repository's triples with their geometric norm. -/
def euclideanVector (v : Vec) : EuclideanSpace ℝ (Fin 3) := !₂[v.1, v.2.1, v.2.2]

theorem axisProjection_norm_sq (e : Vec) {m : Vec} (hm : dot m m = 1) :
    ‖euclideanVector (axisProjection e m)‖^2 = (dot e m)^2 := by
  have eucl (v : Vec) : ‖euclideanVector v‖^2 = dot v v := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [euclideanVector, Fin.sum_univ_succ, dot, sq]
    ring
  rw [eucl, axisProjection, dot_scale_right, dot_comm (scale3 _ _) m, dot_scale_right, hm]
  ring

theorem wulle_projection_lengths {z : Anchor} (hz : z ∈ anchors) :
    ‖euclideanVector (axisProjection eA z.2)‖^2 = (dot eA z.2)^2 ∧
      ‖euclideanVector (axisProjection eB z.2)‖^2 = (dot eB z.2)^2 :=
  ⟨axisProjection_norm_sq _ hz.2.1, axisProjection_norm_sq _ hz.2.1⟩

def directCorrection (c : ℝ) : ℝ := (1 - c^2) / (4 * (2 - c)) + c/2

/-- The angular restriction of the label one-form in Li–Petersen (5.1). -/
def angularAlpha (e m : Vec) : (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun X := dot e m * (X.1 + X.2) / 6
  map_add' X Y := by dsimp; ring
  map_smul' r X := by dsimp; ring

/-- The bilinear tensor in angular coordinates, with the factor 9 of (5.1). -/
def directTensor (z : Anchor) : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  let C := dot z.1.1 z.1.2
  let α := angularAlpha eA z.2
  let β := angularAlpha eB z.2
  (9 : ℝ) • (directCorrection C • LinearMap.BilinForm.linMulLin α α +
    directCorrection (-C) • LinearMap.BilinForm.linMulLin β β)

theorem directTensor_apply (z : Anchor) (X Y : ℝ × ℝ) :
    directTensor z X Y =
      paired directCorrection z * (X.1 + X.2) * (Y.1 + Y.2) / 4 := by
  simp [directTensor, angularAlpha, paired]
  ring

theorem directTensor_symm (z : Anchor) (X Y : ℝ × ℝ) :
    directTensor z X Y = directTensor z Y X := by rw [directTensor_apply, directTensor_apply]; ring

theorem directTensor_UU (z : Anchor) :
    directTensor z (1, 1) (1, 1) = paired directCorrection z := by
  rw [directTensor_apply]
  dsimp
  ring

theorem directTensor_congr {z w : Anchor} (hm : z.2 = w.2)
    (hc : dot z.1.1 z.1.2 = dot w.1.1 w.1.2) : directTensor z = directTensor w := by
  simp only [directTensor, hm, hc]

/-- Advance one longitude about m on the plane perpendicular to m. -/
def advance (m x : Vec) (t : ℝ) : Vec := Real.cos t • x + Real.sin t • cross m x

private theorem advance_dot {m x y : Vec} (hm : dot m m = 1) (hx : dot m x = 0)
    (hy : dot m y = 0) (t : ℝ) : dot (advance m x t) (advance m y t) = dot x y := by
  have hc : dot (cross m x) (cross m y) = dot m m * dot x y - dot m x * dot m y := by
    dsimp [dot, cross]
    ring
  have hs : dot (cross m x) y = -dot x (cross m y) := by dsimp [dot, cross]; ring
  have step (u v : Vec) : dot u (advance m v t) =
      Real.cos t * dot u v + Real.sin t * dot u (cross m v) := by simp [advance, dot]; ring
  rw [step, dot_comm (advance m x t) y, step, dot_comm (advance m x t) (cross m y), step,
    dot_comm y x, dot_comm y (cross m x), dot_comm (cross m y) x, dot_comm (cross m y), hc,
    hs, hm, hx, hy]
  linear_combination dot x y * Real.sin_sq_add_cos_sq t

theorem advance_mem {z : Anchor} (hz : z ∈ anchors) (t : ℝ) :
    ((advance z.2 z.1.1 t, advance z.2 z.1.2 t), z.2) ∈ anchors := by
  have perp {x : Vec} (hx : dot z.2 x = 0) : dot z.2 (advance z.2 x t) = 0 := by
    have hc : dot z.2 (cross z.2 x) = 0 := by dsimp [dot, cross]; ring
    change dot z.2 (add3 (scale3 _ x) (scale3 _ (cross z.2 x))) = 0
    rw [dot_add_right, dot_scale_right, dot_scale_right, hx, hc]
    ring
  obtain ⟨⟨hxx, hyy⟩, hm, hx, hy⟩ := hz
  exact ⟨⟨(advance_dot hm hx hx t).trans hxx, (advance_dot hm hy hy t).trans hyy⟩,
    hm, perp hx, perp hy⟩

/-- Along U = (1,1) both longitudes advance by the same angle. All angular entries are constant. -/
theorem directTensor_along_U {z : Anchor} (hz : z ∈ anchors) (t : ℝ) :
    directTensor ((advance z.2 z.1.1 t, advance z.2 z.1.2 t), z.2) = directTensor z :=
  directTensor_congr rfl (advance_dot hz.2.1 hz.2.2.1 hz.2.2.2 t)

end Hopf.Ambient.Reduction.Auxiliary
