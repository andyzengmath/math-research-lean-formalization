import Hopf.FlagVelocity

/-!
# Kernel of the three area velocities

Crossing a momentum velocity with the axis removes the variation of its
angular speed. The two sphere equations and the rotation equation then force
the four remaining vectors to be multiples of a single tilt. We invert only
the matrix of the two frame columns.
-/

noncomputable section
namespace Hopf.Ambient.Cheeger

private theorem common_vector {X Y Z W : Vec} {a b c d : ℝ} (hd : a*d - b*c ≠ 0)
    (hx : a • Y - b • X = 0) (hy : c • W - d • Z = 0)
    (hr : (a+c) • (Y+W) - (b+d) • (X+Z) = 0) :
    ∃ v : Vec, X = a • v ∧ Y = b • v ∧ Z = c • v ∧ W = d • v := by
  have hs : a • W - b • Z = d • X - c • Y := by
    apply sub_eq_zero.mp
    calc
      _ = ((a+c) • (Y+W) - (b+d) • (X+Z)) - (a • Y - b • X) - (c • W - d • Z) := by
        module
      _ = 0 := by rw [hx, hy, hr, sub_zero, sub_zero]
  let v := (a*d-b*c)⁻¹ • (d • X - c • Y)
  have e : (a*d-b*c) • v = d • X - c • Y := smul_inv_smul₀ hd _
  have f := e.trans hs.symm
  have cancel (u : Vec) (k : ℝ) (h : (a*d-b*c) • u = k • ((a*d-b*c) • v)) :
      u = k • v := by
    rw [smul_comm k] at h
    exact (smul_right_injective _ hd) h
  refine ⟨v, cancel X a ?_, cancel Y b ?_, cancel Z c ?_, cancel W d ?_⟩
  · rw [e]
    calc
      _ = a • (d • X - c • Y) + c • (a • Y - b • X) := by module
      _ = _ := by rw [hx, smul_zero, add_zero]
  · rw [e]
    calc
      _ = b • (d • X - c • Y) + d • (a • Y - b • X) := by module
      _ = _ := by rw [hx, smul_zero, add_zero]
  · rw [f]
    calc
      _ = c • (a • W - b • Z) - a • (c • W - d • Z) := by module
      _ = _ := by rw [hy, smul_zero, sub_zero]
  · rw [f]
    calc
      _ = d • (a • W - b • Z) - b • (c • W - d • Z) := by module
      _ = _ := by rw [hy, smul_zero, sub_zero]

private theorem common_turn {m : Vec} {a b c d : ℝ} {dA dB : E} (hd : a*d - b*c ≠ 0)
    (h : areaRate (axial m a c) (axial m b d) dA dB = 0) :
    ∃ v : Vec, cross m dA.1 = a • v ∧ cross m dB.1 = b • v ∧
      cross m dA.2 = c • v ∧ cross m dB.2 = d • v := by
  have eq (u v : Vec) (r s : ℝ) : crossRate (r • m) (s • m) u v =
      r • cross m v - s • cross m u := by
    ext <;> simp [crossRate, cross] <;> ring
  have add (u v : Vec) : cross m (u+v) = cross m u + cross m v := by
    ext <;> simp [cross] <;> ring
  have h₁ := congrArg (fun z : Total ↦ z.1.1) h
  have h₂ := congrArg (fun z : Total ↦ z.1.2) h
  have h₃ := congrArg (fun z : Total ↦ z.2) h
  simp only [areaRate, axial, Prod.fst_zero, Prod.snd_zero, ← add_smul, eq, add] at h₁ h₂ h₃
  exact common_vector hd h₁ h₂ ((smul_eq_zero.mp h₃).resolve_left (by norm_num))

private theorem recover_rate {m : Vec} (hm : dot m m = 1)
    {u v : Vec} {a : ℝ} (h : cross m u = a • v) :
    u = a • cross v m + dot m u • m := by
  calc
    u = cross (cross m u) m + dot m u • m := by
      have h₁ : cross (cross m u) m = dot m m • u - dot m u • m := by
        ext <;> simp [cross, dot] <;> ring
      rw [h₁, hm, one_smul, sub_add_cancel]
    _ = _ := by rw [h]; ext <;> simp [cross] <;> ring

private theorem rate_incidence {dp p m ξ : Vec} {a r : ℝ} (ha : dot m p = 0)
    (h : dot dp (a • m) + dot p (a • ξ + r • m) = 0) :
    a * (dot ξ p + dot m dp) = 0 := by
  have dot_s (x : Vec) (a : ℝ) (y : Vec) : dot x (a • y) = a * dot x y :=
    dot_scale_right a x y
  have dot_a (x y z : Vec) : dot x (y+z) = dot x y + dot x z := dot_add_right x y z
  rw [dot_a, dot_s, dot_s, dot_s, dot_comm dp, dot_comm p ξ, dot_comm p m, ha] at h
  linarith

/-- All four angular momenta vary through a common unit axis to first order. -/
theorem areaRate_kernel {p dp dA dB : E} {m : Vec} {a b c d : ℝ}
    (hm : dot m m = 1) (ha : aligned m p) (hd : a*d - b*c ≠ 0)
    (h : flagRate p (axial m a c) (axial m b d) dp dA dB)
    (hz : areaRate (axial m a c) (axial m b d) dA dB = 0) :
    ∃ (ξ : Vec) (da db dc dd : ℝ), axisRate m ξ p dp ∧
      dA = axial ξ a c + axial m da dc ∧ dB = axial ξ b d + axial m db dd := by
  obtain ⟨v, h₁, h₂, h₃, h₄⟩ := common_turn hd hz
  let ξ := cross v m
  have A : dA = axial ξ a c + axial m (dot m dA.1) (dot m dA.2) :=
    Prod.ext (recover_rate hm h₁) (recover_rate hm h₃)
  have B : dB = axial ξ b d + axial m (dot m dB.1) (dot m dB.2) :=
    Prod.ext (recover_rate hm h₂) (recover_rate hm h₄)
  have u := h.2.1
  have w := h.2.2
  rw [A] at u
  rw [B] at w
  have k := rate_incidence ha.1 u.1
  have l := rate_incidence ha.1 w.1
  have r := rate_incidence ha.2 u.2
  have s := rate_incidence ha.2 w.2
  refine ⟨ξ, _, _, _, _, ⟨?_, ?_, ?_⟩, A, B⟩
  · simp [ξ, dot, cross]
    ring
  · have he : (a*d - b*c) * (dot ξ p.1 + dot m dp.1) = 0 := by
      linear_combination d * k - c * l
    exact (mul_eq_zero.mp he).resolve_left hd
  · have he : (a*d - b*c) * (dot ξ p.2 + dot m dp.2) = 0 := by
      linear_combination a * s - b * r
    exact (mul_eq_zero.mp he).resolve_left hd

end Hopf.Ambient.Cheeger
