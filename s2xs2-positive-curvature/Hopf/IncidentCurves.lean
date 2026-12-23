import Hopf.FlagVelocity

/-!
# Realizing the velocity of an incident axis and two sphere points

A reflection in the plane normal to `m + (s / 2) • ξ` carries a pair of unit
curves in the fixed plane normal to `m` to the required moving plane.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Cheeger

private theorem dot_add_r (x y z : Vec) : dot x (y + z) = dot x y + dot x z :=
  dot_add_right x y z

private theorem dot_add_l (x y z : Vec) : dot (x + y) z = dot x z + dot y z := by
  rw [dot_comm, dot_add_r, dot_comm z x, dot_comm z y]

private theorem dot_smul_r (x y : Vec) (a : ℝ) : dot x (a • y) = a * dot x y :=
  dot_scale_right a x y

private theorem dot_smul_l (x y : Vec) (a : ℝ) : dot (a • x) y = a * dot x y := by
  rw [dot_comm, dot_smul_r, dot_comm]

private theorem dot_sub_r (x y z : Vec) : dot x (y - z) = dot x y - dot x z := by
  dsimp [dot]
  ring

private theorem dot_sub_l (x y z : Vec) : dot (x - y) z = dot x z - dot y z := by
  rw [dot_comm, dot_sub_r, dot_comm z x, dot_comm z y]

private theorem dot_neg_l (x y : Vec) : dot (-x) y = -dot x y := by
  dsimp [dot]
  ring

private def midNormal (m ξ : Vec) (s : ℝ) : Vec := m + (s / 2) • ξ

private def midDen (ξ : Vec) (s : ℝ) : ℝ := 1 + (s / 2) ^ 2 * dot ξ ξ

private theorem midDen_ne (ξ : Vec) (s : ℝ) : midDen ξ s ≠ 0 := by
  have ha := dot_self_nonneg ξ
  unfold midDen
  positivity

private theorem midNorm {m ξ : Vec} (hm : dot m m = 1) (hξ : dot m ξ = 0) (s : ℝ) :
    dot (midNormal m ξ s) (midNormal m ξ s) = midDen ξ s := by
  simp only [midNormal, midDen, dot_add_l, dot_add_r, dot_smul_l, dot_smul_r, hm, hξ,
    dot_comm ξ m]
  ring

private def reflectAlong (w u : Vec) : Vec := u - (2 * dot w u / dot w w) • w

private theorem reflect_dot (w u v : Vec) (hw : dot w w ≠ 0) :
    dot (reflectAlong w u) (reflectAlong w v) = dot u v := by
  simp only [reflectAlong, dot_sub_l, dot_sub_r, dot_smul_l, dot_smul_r, dot_comm u w]
  field_simp [hw]
  ring

/-- On the fixed plane this form exhibits the first-order change of the reflection. -/
private def carryPoint (m ξ : Vec) (s : ℝ) (x : Vec) : Vec :=
  x - s • ((dot ξ x / midDen ξ s) • midNormal m ξ s)

private theorem carry_eq_reflect {m ξ x : Vec} (hm : dot m m = 1) (hξ : dot m ξ = 0)
    (hx : dot m x = 0) (s : ℝ) :
    carryPoint m ξ s x = reflectAlong (midNormal m ξ s) x := by
  have hw : dot (midNormal m ξ s) x = (s / 2) * dot ξ x := by
    simp [midNormal, dot_add_l, dot_smul_l, hx]
  rw [carryPoint, reflectAlong, hw, midNorm hm hξ s, smul_smul]
  congr 2
  ring

private theorem axis_eq_reflect {m ξ : Vec} (hm : dot m m = 1) (hξ : dot m ξ = 0) (s : ℝ) :
    chart3 m (s • ξ) = reflectAlong (midNormal m ξ s) (-m) := by
  have hw : dot (midNormal m ξ s) (-m) = -1 := by
    rw [dot_comm, dot_neg_l]
    simp [midNormal, dot_add_r, dot_smul_r, hm, hξ]
  have hplus : 1 + dot (s • ξ) (s • ξ) / 4 = midDen ξ s := by
    simp only [midDen, dot_smul_l, dot_smul_r]
    ring
  have hminus : 1 - dot (s • ξ) (s • ξ) / 4 = 2 - midDen ξ s := by linarith
  rw [chart3, hplus, hminus, reflectAlong, hw, midNorm hm hξ s, midNormal]
  match_scalars <;> field_simp [midDen_ne ξ s]
  ring

private theorem radial_through (x v : Vec) : Through (fun s : ℝ ↦ chart3 x (s • v)) x v := by
  let p : E := (x, x)
  let q : E := (v, v)
  have hc : ContDiffAt ℝ ∞ (chart p) 0 :=
    smooth_chart (p := fun _ ↦ p) contDiffAt_const (z := fun z ↦ z) contDiffAt_id
  have hq : HasDerivAt (fun s : ℝ ↦ s • q) q 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const q
  have hd : HasDerivAt (fun s : ℝ ↦ chart p (s • q)) (fderiv ℝ (chart p) 0 q) 0 :=
    (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hq (by simp)
  rw [chart_fderiv_zero] at hd
  refine ⟨?_, by simp [chart3, dot], ?_⟩
  · exact (smooth_chart (p := fun _ : ℝ ↦ p) contDiffAt_const
      (z := fun s ↦ s • q) (contDiffAt_id.smul contDiffAt_const)).fst
  · exact (hasFDerivAt_fst (𝕜 := ℝ) (p := chart p (0 • q))).comp_hasDerivAt 0 hd

private theorem carry_through {g : ℝ → Vec} {x q : Vec} (hg : Through g x q) (m ξ : Vec) :
    Through (fun s ↦ carryPoint m ξ s (g s)) x (q - dot ξ x • m) := by
  let c (s : ℝ) := (dot ξ (g s) / midDen ξ s) • midNormal m ξ s
  have hdot : ContDiffAt ℝ ∞ (fun s ↦ dot ξ (g s)) 0 := by
    have hs := hg.1
    exact ((contDiffAt_const.mul hs.fst).add
      (contDiffAt_const.mul hs.snd.fst)).add (contDiffAt_const.mul hs.snd.snd)
  have hc : ContDiffAt ℝ ∞ c 0 := by
    have hd : ContDiffAt ℝ ∞ (midDen ξ) 0 := by unfold midDen; fun_prop
    have hw : ContDiffAt ℝ ∞ (midNormal m ξ) 0 := by unfold midNormal; fun_prop
    exact (hdot.div hd (midDen_ne ξ 0)).smul hw
  refine ⟨hg.1.sub (contDiffAt_id.smul hc), by simp [carryPoint, hg.2.1], ?_⟩
  have hder := (hasDerivAt_id' (0 : ℝ)).smul (hc.differentiableAt (by simp)).hasDerivAt
  have hc0 : c 0 = dot ξ x • m := by simp [c, midDen, midNormal, hg.2.1]
  change HasDerivAt (fun s ↦ g s - s • c s) _ 0
  apply (hg.2.2.sub hder).congr_deriv
  simp [hc0]

private theorem point_curve {m ξ x v : Vec} (hm : dot m m = 1) (hξ : dot m ξ = 0)
    (hx : dot x x = 1) (hax : dot m x = 0) (hv : dot x v = 0)
    (hr : dot ξ x + dot m v = 0) :
    ∃ f : ℝ → Vec, Through f x v ∧ (∀ s, dot (f s) (f s) = 1) ∧
      ∀ s, dot (chart3 m (s • ξ)) (f s) = 0 := by
  let q := v + dot ξ x • m
  have ht : dot x q = 0 := by simp [q, dot_add_r, dot_smul_r, dot_comm x m, hax, hv]
  have hq : dot m q = 0 := by
    simp only [q, dot_add_r, dot_smul_r, hm, mul_one]
    linarith
  let g (s : ℝ) := chart3 x (s • q)
  have hal (s : ℝ) : dot m (g s) = 0 := by
    simp [g, chart3, dot_smul_r, dot_add_r, hq, hax]
  have hu (s : ℝ) : dot (g s) (g s) = 1 :=
    (chart_unit (x, x) (s • q, s • q) ⟨hx, hx⟩
      ⟨by simp only [dot_smul_r, ht, mul_zero], by simp only [dot_smul_r, ht, mul_zero]⟩).1
  refine ⟨fun s ↦ carryPoint m ξ s (g s), ?_, ?_, ?_⟩
  · simpa only [q, add_sub_cancel_right] using carry_through (radial_through x q) m ξ
  · intro s
    dsimp only
    rw [carry_eq_reflect hm hξ (hal s) s, reflect_dot _ _ _ (midNorm hm hξ s ▸ midDen_ne ξ s)]
    exact hu s
  · intro s
    dsimp only
    rw [carry_eq_reflect hm hξ (hal s) s, axis_eq_reflect hm hξ s,
      reflect_dot _ _ _ (midNorm hm hξ s ▸ midDen_ne ξ s), dot_neg_l, hal s, neg_zero]

/-- Every solution of the differentiated axis-incidence equations is the velocity
of a pair of sphere curves incident to one shared unit-axis curve. -/
theorem axisRate_realized {p dp : E} {m ξ : Vec} (hp : unitSphereProduct p)
    (hm : dot m m = 1) (ha : aligned m p) (hd : tangentAt p dp) (h : axisRate m ξ p dp) :
    ∃ (P : ℝ → E) (M : ℝ → Vec), Through P p dp ∧ Through M m ξ ∧
      (∀ s, unitSphereProduct (P s)) ∧ (∀ s, dot (M s) (M s) = 1) ∧
        (∀ s, aligned (M s) (P s)) := by
  obtain ⟨f, hf, uf, af⟩ := point_curve hm h.1 hp.1 ha.1 hd.1 h.2.1
  obtain ⟨g, hg, ug, ag⟩ := point_curve hm h.1 hp.2 ha.2 hd.2 h.2.2
  refine ⟨fun s ↦ (f s, g s), fun s ↦ chart3 m (s • ξ), ?_, radial_through m ξ,
    fun s ↦ ⟨uf s, ug s⟩, ?_, fun s ↦ ⟨af s, ag s⟩⟩
  · exact ⟨hf.1.prodMk hg.1, Prod.ext hf.2.1 hg.2.1, hf.2.2.prodMk hg.2.2⟩
  · intro s
    dsimp only
    rw [axis_eq_reflect hm h.1 s, reflect_dot _ _ _ (midNorm hm h.1 s ▸ midDen_ne ξ s),
      dot_neg_l, dot_comm m (-m), dot_neg_l, neg_neg, hm]

end Hopf.Ambient.Cheeger
