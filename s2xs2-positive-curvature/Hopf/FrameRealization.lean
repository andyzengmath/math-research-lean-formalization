import Hopf.FlagCurves
import Hopf.FrameVelocity

/-!
# Smooth frame curves from flags

Independence of the two projected columns holds on an interval around zero.
Extending by the starting frame wherever independence fails gives a path of
actual frames on the whole real line, smooth at zero.
-/

noncomputable section
open scoped ContDiff
open Filter Topology

namespace Hopf.Ambient.Cheeger

attribute [local irreducible] chartMetric projectFlags flags

theorem independent_near_columns {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {t : X}
    {z : Frame ℝ} {y : X → Columns} (h : ContDiffAt ℝ ∞ y t) (h₀ : y t = columns z) :
    ∀ᶠ s in 𝓝 t, Independent (y s).2.1 (y s).2.2 := by
  let G := chartMetric 0 0 z.p 0
  let u := G z.u
  let v := G z.v
  let D := fun s ↦ u (y s).2.1 * v (y s).2.2 - v (y s).2.1 * u (y s).2.2
  have hD : ContinuousAt D t :=
    (((u.continuous.continuousAt).comp h.snd.fst.continuousAt).mul
      (v.continuous.continuousAt.comp h.snd.snd.continuousAt)).sub
        ((v.continuous.continuousAt.comp h.snd.fst.continuousAt).mul
          (u.continuous.continuousAt.comp h.snd.snd.continuousAt))
  have hs : G z.v z.u = G z.u z.v := chartMetric_symm 0 0 z.p 0 z.v z.u
  have hpos : D t ≠ 0 := by
    simp only [D, h₀, columns, u, v, hs, ← sq]
    exact (frame_area_pos admissible_zero z).ne'
  filter_upwards [hD.eventually_ne hpos] with s hne
  intro a b he
  change a • (y s).2.1 + b • (y s).2.2 = 0 at he
  have f := congrArg u he
  have g := congrArg v he
  simp only [map_add, map_smul, smul_eq_mul, map_zero] at f g
  refine ⟨?_, ?_⟩
  · have hz : D s * a = 0 := by
      unfold D
      linear_combination v (y s).2.2 * f - u (y s).2.2 * g
    exact (mul_eq_zero.mp hz).resolve_left hne
  · have hz : D s * b = 0 := by
      unfold D
      linear_combination u (y s).2.1 * g - v (y s).2.1 * f
    exact (mul_eq_zero.mp hz).resolve_left hne

private theorem columns_inj {x y : Frame ℝ} (he : columns x = columns y) : x = y :=
  Frame.ext (congrArg Prod.fst he) (congrArg (fun t ↦ t.2.1) he) (congrArg (fun t ↦ t.2.2) he)

theorem project_curve {z : Frame ℝ} {P U V : ℝ → E} {dp dA dB : E}
    (hp : Through P z.p dp) (hu : Through U (flags z.p z.u) dA)
    (hv : Through V (flags z.p z.v) dB) (hP : ∀ s, unitSphereProduct (P s))
    (hU : ∀ s, tangentAt (P s) (U s)) (hV : ∀ s, tangentAt (P s) (V s)) :
    ∃ x : ℝ → Frame ℝ, FrameCurve x ∧ x 0 = z ∧ flagSpeed x = (dp, dA, dB) ∧
      ∀ s, x s = z ∨ columns (x s) = decode (P s, U s, V s) := by
  classical
  let q : ℝ → Columns := fun s ↦ (P s, U s, V s)
  let y := decode ∘ q
  have h₀ : q 0 = angularColumns z := Prod.ext hp.2.1 (Prod.ext hu.2.1 hv.2.1)
  have hy₀ : y 0 = columns z := (congrArg decode h₀).trans (decode_flags z)
  have hs : ContDiffAt ℝ ∞ q 0 := hp.1.prodMk (hu.1.prodMk hv.1)
  have hy : ContDiffAt ℝ ∞ y 0 := (decode_smooth (q 0)).comp 0 hs
  let x : ℝ → Frame ℝ := fun s ↦
    if h : Independent (y s).2.1 (y s).2.2 then
      ⟨P s, (y s).2.1, (y s).2.2, hP s,
        projectFlags_tangent _ (U s), projectFlags_tangent _ (V s), h⟩
    else z
  have he : (fun s ↦ columns (x s)) =ᶠ[𝓝 (0 : ℝ)] y := by
    filter_upwards [independent_near_columns hy hy₀] with s h
    dsimp only [x]
    rw [dite_eq_left h]
    rfl
  have hk : (fun s ↦ angularColumns (x s)) =ᶠ[𝓝 (0 : ℝ)] q := by
    filter_upwards [he] with s h
    change encode (columns (x s)) = q s
    rw [h]
    simp only [y, Function.comp_apply, decode, encode, q, flags_project (hP s) (hU s),
      flags_project (hP s) (hV s)]
  have dq : HasDerivAt q (dp, dA, dB) 0 := hp.2.2.prodMk (hu.2.2.prodMk hv.2.2)
  refine ⟨x, (columns_smooth_iff x).mp (hy.congr_of_eventuallyEq he),
    columns_inj (he.eq_of_nhds.trans hy₀), (dq.congr_of_eventuallyEq hk).deriv, ?_⟩
  intro s
  by_cases h : Independent (y s).2.1 (y s).2.2
  · right
    rw [show x s = _ from dite_eq_left h]
    rfl
  · left
    exact dite_eq_right h

/-- Each solution of the differentiated flag equations is attained by a smooth frame germ. -/
theorem flagSpeed_realized {z : Frame ℝ} {dp dA dB : E}
    (h : flagRate z.p (flags z.p z.u) (flags z.p z.v) dp dA dB) :
    ∃ x : ℝ → Frame ℝ, FrameCurve x ∧ x 0 = z ∧ flagSpeed x = (dp, dA, dB) := by
  obtain ⟨_, _, _, a, b, c, e, f, g⟩ :=
    flagRate_realized z.hp (flags_tangent _ _) (flags_tangent _ _) h
  obtain ⟨x, hx, h₀, hv, _⟩ := project_curve a b c e f g
  exact ⟨x, hx, h₀, hv⟩

end Hopf.Ambient.Cheeger
