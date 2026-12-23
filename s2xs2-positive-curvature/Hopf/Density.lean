import Hopf.Normalized

/-!
# Density of frames over noncollinear pairs

Rotating the second sphere and both second tangent components together preserves the
full Gram matrix. At a collinear pair a coordinate rotation moves the base off both diagonals.
-/

namespace Hopf.Ambient

open Set

/-- The two sphere points are neither equal nor antipodal. -/
def offDiagonal (p : V6 ℝ) : Prop := p.2 ≠ p.1 ∧ p.2 ≠ -p.1

private noncomputable def rotC (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)

private noncomputable def rotS (t : ℝ) : ℝ := 2 * t / (1 + t ^ 2)

private theorem rot_unit (t : ℝ) : rotS t ^ 2 + rotC t ^ 2 = 1 := by
  unfold rotS rotC
  field_simp
  ring

/-- Rotate either the last two or the first two coordinates. -/
private noncomputable def spin (last : Bool) (t : ℝ) (v : V3 ℝ) : V3 ℝ :=
  let c := rotC t
  let s := rotS t
  if last then (v.1, c * v.2.1 - s * v.2.2, s * v.2.1 + c * v.2.2)
  else (c * v.1 - s * v.2.1, s * v.1 + c * v.2.1, v.2.2)

private theorem spin_zero (last : Bool) (v : V3 ℝ) : spin last 0 v = v := by
  cases last <;> simp [spin, rotC, rotS]

private theorem dot_spin (last : Bool) (t : ℝ) (u v : V3 ℝ) :
    dot (spin last t u) (spin last t v) = dot u v := by
  cases last <;> simp only [spin, Bool.false_eq_true, ite_false, ite_true, dot]
  · linear_combination (u.1 * v.1 + u.2.1 * v.2.1) * rot_unit t
  · linear_combination (u.2.1 * v.2.1 + u.2.2 * v.2.2) * rot_unit t

private noncomputable def spinSecond (last : Bool) (t : ℝ) (v : V6 ℝ) : V6 ℝ :=
  (v.1, spin last t v.2)

private noncomputable def spinFrame (last : Bool) (z : V6 ℝ × V6 ℝ × V6 ℝ) (t : ℝ) :
    V6 ℝ × V6 ℝ × V6 ℝ :=
  (spinSecond last t z.1, spinSecond last t z.2.1, spinSecond last t z.2.2)

private theorem spinFrame_mem (last : Bool) (t : ℝ) {z : V6 ℝ × V6 ℝ × V6 ℝ}
    (hz : z ∈ normalFrames) : spinFrame last z t ∈ normalFrames := by
  simpa only [normalFrames, mem_ofPred_eq, spinFrame, spinSecond, tangentAt, unitSphereProduct,
    dot6, dot_spin] using hz

private theorem spinFrame_continuous (last : Bool) (z : V6 ℝ × V6 ℝ × V6 ℝ) :
    Continuous (spinFrame last z) := by
  have hd (x : ℝ) : 1 + x ^ 2 ≠ 0 := by positivity
  have hc : Continuous rotC := by unfold rotC; fun_prop (disch := exact hd)
  have hs : Continuous rotS := by unfold rotS; fun_prop (disch := exact hd)
  cases last <;> unfold spinFrame spinSecond spin <;> dsimp <;> fun_prop

/-- The determinant of the original and rotated two-coordinate vectors rules out every
multiple of a nonzero vector when the sine is positive. -/
private theorem not_multiple (a b c s k : ℝ) (hs : 0 < s) (hab : 0 < a ^ 2 + b ^ 2)
    (hx : c * a - s * b = k * a) (hy : s * a + c * b = k * b) : False := by
  have he : s * (a ^ 2 + b ^ 2) = 0 := by linear_combination a * hy - b * hx
  exact (mul_pos hs hab).ne' he

private def planeSq (last : Bool) (y : V3 ℝ) : ℝ :=
  if last then y.2.1 ^ 2 + y.2.2 ^ 2 else y.1 ^ 2 + y.2.1 ^ 2

private theorem choose_plane {y : V3 ℝ} (hy : dot y y = 1) : ∃ last, 0 < planeSq last y := by
  by_cases h : 0 < y.1 ^ 2 + y.2.1 ^ 2
  · exact ⟨false, h⟩
  · refine ⟨true, ?_⟩
    change 0 < y.2.1 ^ 2 + y.2.2 ^ 2
    unfold dot at hy
    nlinarith [sq_nonneg y.2.1]

private theorem spin_ne_both {last : Bool} {y : V3 ℝ} {t : ℝ} (h : 0 < planeSq last y)
    (hs : 0 < rotS t) : spin last t y ≠ y ∧ spin last t y ≠ -y := by
  have hn (k : ℝ) : spin last t y ≠ k • y := by
    intro he
    cases last with
    | false =>
      exact not_multiple _ _ _ _ k hs h
        (congrArg (fun v : V3 ℝ ↦ v.1) he) (congrArg (fun v : V3 ℝ ↦ v.2.1) he)
    | true =>
      exact not_multiple _ _ _ _ k hs h
        (congrArg (fun v : V3 ℝ ↦ v.2.1) he) (congrArg (fun v : V3 ℝ ↦ v.2.2) he)
  exact ⟨by simpa using hn 1, by simpa using hn (-1)⟩

/-- Each normalized tangent frame is a limit of normalized frames over noncollinear pairs. -/
theorem offDiagonal_dense (z : V6 ℝ × V6 ℝ × V6 ℝ) (hz : z ∈ normalFrames) :
    z ∈ closure {w | w ∈ normalFrames ∧ offDiagonal w.1} := by
  by_cases hoff : offDiagonal z.1
  · exact subset_closure ⟨hz, hoff⟩
  have hcol : z.1.2 = z.1.1 ∨ z.1.2 = -z.1.1 := by
    by_contra! h
    exact hoff h
  obtain ⟨last, hplane⟩ := choose_plane hz.1.2
  have maps : MapsTo (spinFrame last z) (Ioi 0)
      {w | w ∈ normalFrames ∧ offDiagonal w.1} := by
    intro t ht
    refine ⟨spinFrame_mem last t hz, ?_⟩
    change spin last t z.1.2 ≠ z.1.1 ∧ spin last t z.1.2 ≠ -z.1.1
    have ht' : 0 < t := ht
    have hs : 0 < rotS t := by unfold rotS; positivity
    have hne := spin_ne_both hplane hs
    rcases hcol with h | h
    · rwa [← h]
    · have h' : z.1.1 = -z.1.2 := by rw [h, neg_neg]
      rw [h', neg_neg]
      exact hne.symm
  have hzero : (0 : ℝ) ∈ closure (Ioi 0) := by
    rw [closure_Ioi]
    exact le_refl (0 : ℝ)
  simpa only [spinFrame, spinSecond, spin_zero] using
    maps.closure (spinFrame_continuous last z) hzero

end Hopf.Ambient
