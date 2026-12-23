import Hopf.Background
import Hopf.Analysis

/-!
# Centered stereographic charts on the product of two unit spheres

For a unit pair `p`, the image of its tangent space under `chart p` consists of the unit
pairs satisfying `chartPatch p`. Both formulas are ambient extensions, so derivatives can
be taken in the fixed normed vector space `V6 ℝ`.
-/

namespace Hopf.Ambient

noncomputable section

open scoped ContDiff

/-- Centered stereographic parametrization of one sphere, extended to all ambient vectors. -/
def chart3 (x z : V3 ℝ) : V3 ℝ :=
  (1 + dot z z / 4)⁻¹ • ((1 - dot z z / 4) • x + z)

/-- The product parametrization with center `p` and tangent parameter `z`. -/
def chart (p z : V6 ℝ) : V6 ℝ := (chart3 p.1 z.1, chart3 p.2 z.2)

/-- The ambient open set on which both inverse formulas have nonzero denominators. -/
def chartPatch (p y : V6 ℝ) : Prop :=
  1 + dot p.1 y.1 ≠ 0 ∧ 1 + dot p.2 y.2 ≠ 0

/-- The inverse coordinate on one sphere, using the tangent component of `y`. -/
def chartInv3 (x y : V3 ℝ) : V3 ℝ :=
  (2 / (1 + dot x y)) • (y - dot x y • x)

/-- Inverse coordinates on the product patch. -/
def chartInv (p y : V6 ℝ) : V6 ℝ := (chartInv3 p.1 y.1, chartInv3 p.2 y.2)

private theorem chartDen_ne (z : V3 ℝ) : 1 + dot z z / 4 ≠ 0 := by
  have h := dot_self_nonneg z
  linarith

private theorem pair_smul (x y : V3 ℝ) (s : ℝ) :
    dot x (s • y) = s * dot x y := dot_scale_right s x y

private theorem pair_smul_left (x y : V3 ℝ) (s : ℝ) :
    dot (s • x) y = s * dot x y := by rw [dot_comm, pair_smul, dot_comm]

private theorem pair_add (x y z : V3 ℝ) : dot x (y + z) = dot x y + dot x z :=
  dot_add_right x y z

private theorem pair_add_left (x y z : V3 ℝ) : dot (x + y) z = dot x z + dot y z := by
  rw [dot_comm, pair_add, dot_comm z x, dot_comm z y]

private theorem pair_sub (x y z : V3 ℝ) : dot x (y - z) = dot x y - dot x z := by
  dsimp [dot]
  ring

private theorem pair_sub_left (x y z : V3 ℝ) : dot (x - y) z = dot x z - dot y z := by
  rw [dot_comm, pair_sub, dot_comm z x, dot_comm z y]

@[simp] theorem chart_zero (p : V6 ℝ) : chart p 0 = p := by
  simp [chart, chart3, dot]

private theorem chart3_unit (x z : V3 ℝ) (hx : dot x x = 1) (hz : dot x z = 0) :
    dot (chart3 x z) (chart3 x z) = 1 := by
  have hzx : dot z x = 0 := (dot_comm z x).trans hz
  simp only [chart3, pair_smul_left, pair_smul, pair_add_left, pair_add, hx, hz, hzx]
  generalize ha : dot z z / 4 = a
  have hd : 1 + a ≠ 0 := ha ▸ chartDen_ne z
  have hzz : dot z z = 4 * a := by linarith
  rw [hzz]
  field_simp [hd]
  ring

/-- Tangent parameters give unit sphere pairs. -/
theorem chart_unit (p z : V6 ℝ) (hp : unitSphereProduct p) (hz : tangentAt p z) :
    unitSphereProduct (chart p z) :=
  ⟨chart3_unit _ _ hp.1 hz.1, chart3_unit _ _ hp.2 hz.2⟩

private theorem pair_chart3 (x z : V3 ℝ) (hx : dot x x = 1) (hz : dot x z = 0) :
    dot x (chart3 x z) = (1 - dot z z / 4) / (1 + dot z z / 4) := by
  simp [chart3, pair_smul, pair_add, hx, hz, div_eq_mul_inv, mul_comm]

private theorem chart3_invDen (x z : V3 ℝ) (hx : dot x x = 1) (hz : dot x z = 0) :
    1 + dot x (chart3 x z) = 2 / (1 + dot z z / 4) := by
  rw [pair_chart3 x z hx hz]
  generalize ha : dot z z / 4 = a
  have hd : 1 + a ≠ 0 := ha ▸ chartDen_ne z
  field_simp [hd]
  ring

/-- The image avoids both inverse singularities. -/
theorem chart_mem_patch (p z : V6 ℝ) (hp : unitSphereProduct p) (hz : tangentAt p z) :
    chartPatch p (chart p z) := by
  constructor
  · rw [show (chart p z).1 = chart3 p.1 z.1 from rfl, chart3_invDen _ _ hp.1 hz.1]
    exact div_ne_zero (by norm_num) (chartDen_ne _)
  · rw [show (chart p z).2 = chart3 p.2 z.2 from rfl, chart3_invDen _ _ hp.2 hz.2]
    exact div_ne_zero (by norm_num) (chartDen_ne _)

private theorem chartInv3_chart3 (x z : V3 ℝ) (hx : dot x x = 1) (hz : dot x z = 0) :
    chartInv3 x (chart3 x z) = z := by
  rw [chartInv3, chart3_invDen x z hx hz, pair_chart3 x z hx hz, chart3]
  generalize ha : dot z z / 4 = a
  have hd : 1 + a ≠ 0 := ha ▸ chartDen_ne z
  match_scalars <;> field_simp [hd]
  ring

/-- Inverse coordinates recover the tangent parameter in both factors. -/
theorem chartInv_chart (p z : V6 ℝ) (hp : unitSphereProduct p) (hz : tangentAt p z) :
    chartInv p (chart p z) = z :=
  Prod.ext (chartInv3_chart3 _ _ hp.1 hz.1) (chartInv3_chart3 _ _ hp.2 hz.2)

private theorem chartInv3_tangent (x y : V3 ℝ) (hx : dot x x = 1) :
    dot x (chartInv3 x y) = 0 := by simp [chartInv3, pair_smul, pair_sub, hx]

/-- At a unit center the inverse formula takes values in the fixed tangent space. -/
theorem chartInv_tangent (p y : V6 ℝ) (hp : unitSphereProduct p) : tangentAt p (chartInv p y) :=
  ⟨chartInv3_tangent _ _ hp.1, chartInv3_tangent _ _ hp.2⟩

private theorem chartInv3_radius (x y : V3 ℝ) (hx : dot x x = 1) (hy : dot y y = 1)
    (hd : 1 + dot x y ≠ 0) :
    dot (chartInv3 x y) (chartInv3 x y) / 4 = (1 - dot x y) / (1 + dot x y) := by
  simp only [chartInv3, pair_smul_left, pair_smul, pair_sub_left, pair_sub, hx, hy, dot_comm y x]
  field_simp [hd]
  ring

private theorem chart3_chartInv3 (x y : V3 ℝ) (hx : dot x x = 1) (hy : dot y y = 1)
    (hd : 1 + dot x y ≠ 0) : chart3 x (chartInv3 x y) = y := by
  rw [chart3, chartInv3_radius x y hx hy hd, chartInv3]
  generalize hc : dot x y = c at *
  have hsum : 1 + (1 - c) / (1 + c) = 2 / (1 + c) := by
    field_simp [hd]
    ring
  rw [hsum]
  match_scalars <;> field_simp [hd]
  ring

/-- Forward coordinates recover every sphere pair in the patch. -/
theorem chart_chartInv (p y : V6 ℝ) (hp : unitSphereProduct p) (hy : unitSphereProduct y)
    (hd : chartPatch p y) : chart p (chartInv p y) = y :=
  Prod.ext (chart3_chartInv3 _ _ hp.1 hy.1 hd.1) (chart3_chartInv3 _ _ hp.2 hy.2 hd.2)

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

private theorem contDiffAt_pair {f g : X → V3 ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y ↦ dot (f y) (g y)) x :=
  ((hf.fst.mul hg.fst).add (hf.snd.fst.mul hg.snd.fst)).add (hf.snd.snd.mul hg.snd.snd)

private theorem contDiffAt_chart3 {f g : X → V3 ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y ↦ chart3 (f y) (g y)) x := by
  have hq := (contDiffAt_pair hg hg).div_const 4
  exact ((contDiffAt_const.add hq).inv (chartDen_ne (g x))).smul
    (((contDiffAt_const.sub hq).smul hf).add hg)

/-- The ambient chart is jointly smooth in its center and parameter. -/
theorem smooth_chart {p z : X → V6 ℝ} (hp : ContDiffAt ℝ ∞ p x) (hz : ContDiffAt ℝ ∞ z x) :
    ContDiffAt ℝ ∞ (fun y ↦ chart (p y) (z y)) x :=
  (contDiffAt_chart3 hp.fst hz.fst).prodMk (contDiffAt_chart3 hp.snd hz.snd)

private theorem contDiffAt_chartInv3 {f g : X → V3 ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hd : 1 + dot (f x) (g x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y ↦ chartInv3 (f y) (g y)) x := by
  have hc := contDiffAt_pair hf hg
  exact (contDiffAt_const.div (contDiffAt_const.add hc) hd).smul (hg.sub (hc.smul hf))

/-- The inverse coordinates are jointly smooth throughout the ambient patch. -/
theorem smooth_chartInv {p y : X → V6 ℝ} (hp : ContDiffAt ℝ ∞ p x) (hy : ContDiffAt ℝ ∞ y x)
    (hd : chartPatch (p x) (y x)) : ContDiffAt ℝ ∞ (fun t ↦ chartInv (p t) (y t)) x :=
  (contDiffAt_chartInv3 hp.fst hy.fst hd.1).prodMk (contDiffAt_chartInv3 hp.snd hy.snd hd.2)

end Smooth

/-- The patch is open in ambient coordinates, hence relatively open on the sphere product. -/
theorem isOpen_chartPatch (p : V6 ℝ) : IsOpen {y | chartPatch p y} := by
  have hc₁ : Continuous (fun y : V6 ℝ ↦ 1 + dot p.1 y.1) := by unfold dot; fun_prop
  have hc₂ : Continuous (fun y : V6 ℝ ↦ 1 + dot p.2 y.2) := by unfold dot; fun_prop
  exact (isOpen_ne_fun hc₁ continuous_const).inter (isOpen_ne_fun hc₂ continuous_const)

section Derivative

private theorem curve_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {v : E × F} {t : ℝ}
    (h : HasDerivAt f v t) : HasDerivAt (fun s ↦ (f s).1) v.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := f t)).comp_hasDerivAt t h

private theorem curve_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {v : E × F} {t : ℝ}
    (h : HasDerivAt f v t) : HasDerivAt (fun s ↦ (f s).2) v.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := f t)).comp_hasDerivAt t h

private theorem curve_dot_self {f : ℝ → V3 ℝ} {v : V3 ℝ} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s ↦ dot (f s) (f s)) (2 * dot (f t) v) t := by
  have h₁ := curve_fst h
  have h₂ := curve_fst (curve_snd h)
  have h₃ := curve_snd (curve_snd h)
  apply (((h₁.mul h₁).add (h₂.mul h₂)).add (h₃.mul h₃)).congr_deriv
  dsimp [dot]
  ring

private theorem chart3_radial_deriv (x u : V3 ℝ) :
    HasDerivAt (fun t : ℝ ↦ chart3 x (t • u)) u 0 := by
  have hu : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const u
  have hq : HasDerivAt (fun t : ℝ ↦ dot (t • u) (t • u) / 4) 0 0 := by
    simpa [dot] using (curve_dot_self hu).div_const 4
  have h₁ := hasDerivAt_const (0 : ℝ) (1 : ℝ)
  have hinv := (h₁.add hq).inv (show (1 : ℝ) + dot ((0 : ℝ) • u) (0 • u) / 4 ≠ 0 by simp [dot])
  apply (hinv.smul (((h₁.sub hq).smul_const x).add hu)).congr_deriv
  simp [dot]

private theorem chart_line_deriv (p z u : V6 ℝ) :
    HasDerivAt (fun t : ℝ ↦ chart p (z + t • u)) (fderiv ℝ (chart p) z u) 0 := by
  have hu : HasDerivAt (fun t : ℝ ↦ z + t • u) u 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add z
  have hs : ContDiffAt ℝ ∞ (chart p) z := smooth_chart (p := fun _ ↦ p) contDiffAt_const
    (z := fun y ↦ y) contDiffAt_id
  exact (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by simp)

/-- The derivative in the parameter at zero is the identity on the whole ambient space. -/
theorem chart_fderiv_zero (p u : V6 ℝ) : fderiv ℝ (chart p) 0 u = u := by
  have h : HasDerivAt (fun t : ℝ ↦ chart p (t • u)) (fderiv ℝ (chart p) 0 u) 0 := by
    simpa using chart_line_deriv p 0 u
  exact Prod.ext ((curve_fst h).unique (chart3_radial_deriv p.1 u.1))
    ((curve_snd h).unique (chart3_radial_deriv p.2 u.2))

private theorem tangent_of_unit_curve {f : ℝ → V3 ℝ} {v : V3 ℝ} (h : HasDerivAt f v 0)
    (hu : ∀ t, dot (f t) (f t) = 1) : dot (f 0) v = 0 := by
  have hk : HasDerivAt (fun t ↦ dot (f t) (f t)) 0 0 := by
    simpa only [hu] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  have he := (curve_dot_self h).unique hk
  linarith

/-- At each tangent parameter, the derivative maps tangent directions to tangent directions. -/
theorem chart_fderiv_tangent (p z u : V6 ℝ) (hp : unitSphereProduct p)
    (hz : tangentAt p z) (hu : tangentAt p u) :
    tangentAt (chart p z) (fderiv ℝ (chart p) z u) := by
  have hunit (t : ℝ) : unitSphereProduct (chart p (z + t • u)) := by
    apply chart_unit _ _ hp
    constructor
    · change dot p.1 (z.1 + t • u.1) = 0
      simp [pair_add, pair_smul, hz.1, hu.1]
    · change dot p.2 (z.2 + t • u.2) = 0
      simp [pair_add, pair_smul, hz.2, hu.2]
  have h := chart_line_deriv p z u
  constructor
  · simpa using tangent_of_unit_curve (curve_fst h) (fun t ↦ (hunit t).1)
  · simpa using tangent_of_unit_curve (curve_snd h) (fun t ↦ (hunit t).2)

end Derivative

end

end Hopf.Ambient
