import Hopf.FlagVelocity

/-!
# Realizing velocities of sphere flags

Use one centered chart curve for the base and project affine curves for both flags
onto its moving tangent spaces.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Cheeger

theorem derivFst {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → X × Y} {v : X × Y}
    (h : HasDerivAt f v 0) : HasDerivAt (fun s ↦ (f s).1) v.1 0 :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := f 0)).comp_hasDerivAt 0 h

theorem derivSnd {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → X × Y} {v : X × Y}
    (h : HasDerivAt f v 0) : HasDerivAt (fun s ↦ (f s).2) v.2 0 :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := f 0)).comp_hasDerivAt 0 h

theorem derivDot {f g : ℝ → Vec} {u v : Vec}
    (hf : HasDerivAt f u 0) (hg : HasDerivAt g v 0) :
    HasDerivAt (fun s ↦ dot (f s) (g s)) (dot u (g 0) + dot (f 0) v) 0 := by
  have h₁ := (derivFst hf).mul (derivFst hg)
  have h₂ := (derivFst (derivSnd hf)).mul (derivFst (derivSnd hg))
  have h₃ := (derivSnd (derivSnd hf)).mul (derivSnd (derivSnd hg))
  apply ((h₁.add h₂).add h₃).congr_deriv
  dsimp [dot]
  ring

private theorem derivRadialComponent {f g : ℝ → Vec} {u v : Vec}
    (hf : HasDerivAt f u 0) (hg : HasDerivAt g v 0) (h₀ : dot (f 0) (g 0) = 0)
    (h₁ : dot u (g 0) + dot (f 0) v = 0) :
    HasDerivAt (fun s ↦ dot (f s) (g s) • f s) 0 0 := by
  apply ((derivDot hf hg).smul hf).congr_deriv
  simp [h₀, h₁]

private theorem projectedFlag {p dp A dA : E} {P : ℝ → E} (hP : Through P p dp)
    (hA : tangentAt p A) (hr : tangentRate p A dp dA) :
    Through (fun s ↦ proj (P s) (A + s • dA)) A dA := by
  let L : ℝ → E := fun s ↦ A + s • dA
  have hL : HasDerivAt L dA 0 := by
    simpa [L] using ((hasDerivAt_id' (0 : ℝ)).smul_const dA).const_add A
  have hL₀ : L 0 = A := by simp [L]
  have h₁ := derivRadialComponent (derivFst hP.2.2) (derivFst hL)
    (by simpa only [hP.2.1, hL₀] using hA.1)
    (by simpa only [hP.2.1, hL₀] using hr.1)
  have h₂ := derivRadialComponent (derivSnd hP.2.2) (derivSnd hL)
    (by simpa only [hP.2.1, hL₀] using hA.2)
    (by simpa only [hP.2.1, hL₀] using hr.2)
  have hRad : HasDerivAt (fun s ↦ radial (P s) (L s)) (0 : E) 0 := h₁.prodMk h₂
  refine ⟨smooth_proj hP.1 (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)),
    ?_, ?_⟩
  · simp [hP.2.1, proj_eq hA]
  · exact (hL.sub hRad).congr_deriv (sub_zero _)

/-- Every velocity satisfying the linearized flag equations is realized over one base curve. -/
theorem flagRate_realized {p A B dp dA dB : E} (hp : unitSphereProduct p)
    (hA : tangentAt p A) (hB : tangentAt p B) (h : flagRate p A B dp dA dB) :
    ∃ P U V : ℝ → E, Through P p dp ∧ Through U A dA ∧ Through V B dB ∧
      (∀ s, unitSphereProduct (P s)) ∧ (∀ s, tangentAt (P s) (U s)) ∧
        (∀ s, tangentAt (P s) (V s)) := by
  let P : ℝ → E := fun s ↦ chart p (s • dp)
  have hLine : HasDerivAt (fun s : ℝ ↦ s • dp) dp 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const dp
  have hs : ContDiffAt ℝ ∞ (chart p) 0 :=
    smooth_chart (p := fun _ ↦ p) contDiffAt_const (z := fun z ↦ z) contDiffAt_id
  have hP : Through P p dp := by
    refine ⟨smooth_chart contDiffAt_const (contDiffAt_id.smul contDiffAt_const), by simp [P], ?_⟩
    rw [← chart_fderiv_zero p dp]
    exact (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)
  have hUnit (s : ℝ) : unitSphereProduct (P s) := by
    apply chart_unit _ _ hp
    change dot p.1 (scale3 s dp.1) = 0 ∧ dot p.2 (scale3 s dp.2) = 0
    simp [dot_scale_right, h.1.1, h.1.2]
  exact ⟨P, _, _, hP, projectedFlag hP hA h.2.1, projectedFlag hP hB h.2.2, hUnit,
    fun s ↦ proj_tangent (hUnit s) _, fun s ↦ proj_tangent (hUnit s) _⟩

end Hopf.Ambient.Cheeger
