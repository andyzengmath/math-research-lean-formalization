import Hopf.Initial
import Hopf.Compact

/-!
# The real two-parameter metric

For the lowered derivative of L use the first-kind Christoffel formula
with the ambient extension of g_τ. The directional derivative of the linear
field L along U is L(U). All three slots of the derivative of the metric
are independent ambient vectors, held fixed when differentiating.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient

def dInitial (t : ℝ) (p w u v : E) : ℝ :=
  fderiv ℝ (fun y ↦ initial t y u v) p w

/-- Lowered coordinate formula for (6.1). -/
def lowerL (t : ℝ) (p U N : E) : ℝ :=
  initial t p (L U) N +
  (dInitial t p U (L p) N + dInitial t p (L p) U N - dInitial t p N U (L p)) / 2

/-- The signed metric (1.1), including the choice (6.2) of both perturbations. -/
def g (t r : ℝ) (p u v : E) : ℝ := deformed t r p (lowerL t p) u v

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {p u v w : X → E} {t r : X → ℝ}

@[fun_prop]
theorem smooth_dInitial (ht : ContDiffAt ℝ ∞ t x) (hp : ContDiffAt ℝ ∞ p x)
    (hw : ContDiffAt ℝ ∞ w x) (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x)
    (hd : denominator (p x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun z ↦ dInitial (t z) (p z) (w z) (u z) (v z)) x := by
  let f := fun z y ↦ initial (t z) y (u z) (v z)
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) (x, p x) :=
    smooth_initial ht.fst' contDiffAt_snd hu.fst' hv.fst' hd
  exact (hf.fderiv hp (by simp)).clm_apply hw

@[fun_prop]
theorem smooth_lowerL (ht : ContDiffAt ℝ ∞ t x) (hp : ContDiffAt ℝ ∞ p x)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (hd : denominator (p x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun z ↦ lowerL (t z) (p z) (u z) (v z)) x := by
  unfold lowerL L
  fun_prop (disch := assumption)

private theorem smooth_correction (hp : ContDiffAt ℝ ∞ p x) :
    ContDiffAt ℝ ∞ (fun z ↦ height (p z) (correction (p z)).xs.v (correction (p z)).xt.v) x ∧
    ContDiffAt ℝ ∞ (fun z ↦ height (p z) (correction (p z)).ys.v (correction (p z)).yt.v) x ∧
    ContDiffAt ℝ ∞ (fun z ↦ height (p z) (correction (p z)).zs.v (correction (p z)).zt.v) x := by
  simp only [height, zs, zt, correction, Rotation.fourW, Rotation.constant,
    Rotation.jet_mul, Rotation.jet_add, Rotation.jet_neg, Rotation.jet_sub, Rotation.jet_num]
  refine ⟨?_, ?_, ?_⟩ <;> fun_prop

private theorem smooth_heightL (ht : ContDiffAt ℝ ∞ t x) (hp : ContDiffAt ℝ ∞ p x)
    (hu : ContDiffAt ℝ ∞ u x) (hd : denominator (p x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun z ↦ height (p z)
      (lowerL (t z) (p z) (u z) (Ns (p z))) (lowerL (t z) (p z) (u z) (Nt (p z)))) x := by
  unfold height Ns Nt zs zt
  fun_prop (disch := assumption)

theorem smooth_pTerm (ht : ContDiffAt ℝ ∞ t x) (hp : ContDiffAt ℝ ∞ p x)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (hd : denominator (p x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun z ↦ pTerm (t z) (p z) (lowerL (t z) (p z)) (u z) (v z)) x := by
  obtain ⟨h₁, h₂, h₃⟩ := smooth_correction hp
  have hU := smooth_heightL ht hp (u := fun z ↦ Eu (p z)) (by unfold Eu; fun_prop) hd
  have hV := smooth_heightL ht hp (u := fun z ↦ Ev (p z)) (by unfold Ev; fun_prop) hd
  have ht4 : ContDiffAt ℝ ∞ (fun z ↦ (t z)^2 / 4) x := by fun_prop
  have hX : ContDiffAt ℝ ∞ (fun z ↦ lam (p z) (u z)) x := by unfold lam; fun_prop
  have hY : ContDiffAt ℝ ∞ (fun z ↦ lam (p z) (v z)) x := by unfold lam; fun_prop
  have hZ : ContDiffAt ℝ ∞ (fun z ↦ rhoY eC (p z) (u z)) x := by unfold rhoY; fun_prop
  have hW : ContDiffAt ℝ ∞ (fun z ↦ rhoY eC (p z) (v z)) x := by unfold rhoY; fun_prop
  have huu := (contDiffAt_const (c := (2 : ℝ)) |>.mul hU).add (ht4.mul h₁)
  have huv := hV.add (ht4.mul h₂)
  have hvv := ht4.mul h₃
  exact (contDiffAt_const (c := (-2 : ℝ))).mul
    ((((huu.mul hX).mul hY).add (huv.mul ((hX.mul hW).add (hZ.mul hY)))).add
      ((hvv.mul hZ).mul hW))

@[fun_prop]
theorem smooth_g (ht : ContDiffAt ℝ ∞ t x) (hr : ContDiffAt ℝ ∞ r x)
    (hp : ContDiffAt ℝ ∞ p x) (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x)
    (hd : denominator (p x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun z ↦ g (t z) (r z) (p z) (u z) (v z)) x := by
  have hq : ContDiffAt ℝ ∞ (fun z ↦ qTerm (t z) (p z) (u z) (v z)) x := by
    unfold qTerm L lam
    fun_prop (disch := assumption)
  exact ((smooth_initial ht hp hu hv hd).add
    (hr.mul (smooth_pTerm ht hp hu hv hd))).add ((hr.pow 2).mul hq)

theorem g_smooth_at (t r : ℝ) (p u v : E) (hp : unitSphereProduct p) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × E × E × E ↦
      g z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2) ((t, r), p, u, v) := by
  have hd := (denominator_pos p hp).ne'
  fun_prop (disch := exact hd)

theorem g_origin (p u v : E) : g 0 0 p u v = star p u v :=
  deformed_origin p _ u v

theorem g_initial (t : ℝ) (p u v : E) : g t 0 p u v = initial t p u v := by
  simp [g, deformed]

theorem g_symm (t r : ℝ) (p u v : E) : g t r p u v = g t r p v u :=
  deformed_symm t r p _ u v

theorem g_linear (t r : ℝ) (p u v w : E) (a b : ℝ) :
    g t r p u (a • v + b • w) = a * g t r p u v + b * g t r p u w :=
  deformed_linear t r p (lowerL t p) u v w a b

theorem g_add (t r : ℝ) (p u v w : E) :
    g t r p u (v + w) = g t r p u v + g t r p u w := by
  simpa using g_linear t r p u v w 1 1

theorem g_smul (t r : ℝ) (p u v : E) (a : ℝ) : g t r p u (a • v) = a * g t r p u v := by
  simpa using g_linear t r p u v v a 0

theorem g_homogeneous (t r : ℝ) (p : E) (a : ℝ) (u : E) :
    g t r p (scale6 a u) (scale6 a u) = a^2 * g t r p u u := by
  change g t r p (a • u) (a • u) = _
  rw [g_smul, g_symm, g_smul, sq, mul_assoc]

/-- A single open square works on the whole product, including all tangent spaces. -/
theorem g_uniform_positive :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t r : ℝ, |t| < δ → |r| < δ →
      ∀ p, unitSphereProduct p → ∀ u, u ≠ 0 → 0 < g t r p u u := by
  apply uniform_positive g
  · intro p hp u hu
    rw [g_origin]
    exact star_pos p hp u hu
  · exact fun t r p _ ↦ g_homogeneous t r p
  · intro p hp u
    apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := ∞)
    fun_prop (disch := exact (denominator_pos p hp).ne')

end Hopf.Ambient
