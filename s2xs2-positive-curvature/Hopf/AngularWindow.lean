import Hopf.TorusBound
import Hopf.AreaScreen
import Hopf.FrameVelocity

/-!
# A compact coefficient window for angular frames

Over an anchor, the two angular directions form a Euclidean orthonormal pair. The lengths
and Gram determinant of nearby columns therefore bound their angular coefficients.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Set Cheeger Filter
open scoped ContDiff Topology

/-- Two bounded rows with a uniform lower bound on their squared determinant. -/
def angularWindow : Set Four :=
  {a | a.1^2 + a.2.1^2 ≤ 2 ∧ a.2.2.1^2 + a.2.2.2^2 ≤ 2 ∧
    1/2 ≤ (a.1 * a.2.2.2 - a.2.1 * a.2.2.1)^2}

/-- The point and the two angular columns specified by the coefficient rows. -/
def angularData (z : Anchor) (a : Four) : Columns :=
  (z.1, a.1 • U z + a.2.1 • V z, a.2.2.1 • U z + a.2.2.2 • V z)

theorem compact_angularWindow : IsCompact angularWindow := by
  apply (isCompact_closedBall (0 : Four) 2).of_isClosed_subset
  · unfold angularWindow
    repeat' apply IsClosed.and
    all_goals exact isClosed_le (by fun_prop) (by fun_prop)
  · rintro ⟨a, b, c, d⟩ ⟨hab, hcd, _⟩
    rw [mem_closedBall_zero_iff]
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    change a^2 + b^2 ≤ 2 at hab
    change c^2 + d^2 ≤ 2 at hcd
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply abs_le_of_sq_le_sq _ (by norm_num)
    all_goals nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

theorem smooth_angularData (q : Anchor × Four) :
    ContDiffAt ℝ ∞ (fun p : Anchor × Four ↦ angularData p.1 p.2) q := by
  have hu := (smooth_U q.1).comp q (contDiffAt_fst : ContDiffAt ℝ ∞ Prod.fst q)
  have hv := (smooth_V q.1).comp q (contDiffAt_fst : ContDiffAt ℝ ∞ Prod.fst q)
  exact contDiffAt_fst.fst.prodMk (((contDiffAt_snd.fst.smul hu).add
    (contDiffAt_snd.snd.fst.smul hv)).prodMk ((contDiffAt_snd.snd.snd.fst.smul hu).add
    (contDiffAt_snd.snd.snd.snd.smul hv)))

private theorem angular_components (z : Anchor) (a b : ℝ) :
    a • U z + b • V z = (scale3 a (cross z.2 z.1.1), scale3 b (cross z.2 z.1.2)) := by
  apply Prod.ext <;> simp [U, V, torusU, torusV, show (zero3 : Vec) = 0 from rfl] <;> rfl

private theorem angular_dot {z : Anchor} (hz : z ∈ anchors) (a b c d : ℝ) :
    dot6 (a • U z + b • V z) (c • U z + d • V z) = a*c + b*d := by
  have entry (x : Vec) (hx : dot x x = 1) (hmx : dot z.2 x = 0) (s t : ℝ) :
      dot (scale3 s (cross z.2 x)) (scale3 t (cross z.2 x)) = s*t := by
    have unit : dot (cross z.2 x) (cross z.2 x) = 1 := by
      simpa only [crossSq, hz.2.1, hx, hmx, one_mul, zero_pow (by decide : 2 ≠ 0), sub_zero]
        using Cheeger.lagrange z.2 x
    rw [dot_scale_right, dot_comm, dot_scale_right, unit, mul_one, mul_comm]
  rw [angular_components, angular_components, dot6]
  exact congrArg₂ (· + ·) (entry _ hz.1.1 hz.2.2.1 a c) (entry _ hz.1.2 hz.2.2.2 b d)

private theorem angular_conditions (z : Anchor) (a b : ℝ) :
    tangentAt z.1 (a • U z + b • V z) ∧ aligned z.2 (a • U z + b • V z) := by
  have h : dot z.1.1 (cross z.2 z.1.1) = 0 ∧ dot z.1.2 (cross z.2 z.1.2) = 0 :=
    orbit_tangent z.1 z.2
  have axis (x : Vec) : dot z.2 (cross z.2 x) = 0 := by simp only [dot, cross]; ring
  rw [angular_components]
  exact ⟨⟨by rw [dot_scale_right, h.1, mul_zero], by rw [dot_scale_right, h.2, mul_zero]⟩,
    ⟨by rw [dot_scale_right, axis, mul_zero], by rw [dot_scale_right, axis, mul_zero]⟩⟩

private theorem angular_basis_independent {z : Anchor} (hz : z ∈ anchors)
    (a b c d : ℝ) (hd : a*d - b*c ≠ 0) :
    Independent (a • U z + b • V z) (c • U z + d • V z) := by
  intro r s h
  have combine : (r*a + s*c) • U z + (r*b + s*d) • V z =
      r • (a • U z + b • V z) + s • (c • U z + d • V z) := by
    simp only [smul_add, add_smul, smul_smul]
    ac_rfl
  obtain ⟨hu, hv⟩ := (angularFrame z hz).independent _ _ (combine.trans h)
  have hr : r * (a*d - b*c) = 0 := by linear_combination d * hu - c * hv
  have hs : s * (a*d - b*c) = 0 := by linear_combination a * hv - b * hu
  exact ⟨(mul_eq_zero.mp hr).resolve_right hd, (mul_eq_zero.mp hs).resolve_right hd⟩

theorem angularData_frame {z : Anchor} (hz : z ∈ anchors) {a : Four} (ha : a ∈ angularWindow) :
    ∃ x : Frame ℝ, angularData z a = columns x ∧ aligned z.2 x.u ∧ aligned z.2 x.v := by
  obtain ⟨a, b, c, d⟩ := a
  obtain ⟨_, _, hdet⟩ := ha
  have hd : a*d - b*c ≠ 0 := by
    change 1/2 ≤ (a*d - b*c)^2 at hdet
    intro e
    norm_num [e] at hdet
  obtain ⟨htu, hau⟩ := angular_conditions z a b
  obtain ⟨htv, hav⟩ := angular_conditions z c d
  exact ⟨⟨z.1, _, _, hz.1, htu, htv, angular_basis_independent hz a b c d hd⟩, rfl, hau, hav⟩

theorem angularData_near {q : Columns} (hq : q ∈ normalFrames) :
    ∀ᶠ p in 𝓝 q, ∀ x : Frame ℝ, columns x = p → OnTorus x →
      ∃ z ∈ anchors, ∃ a ∈ angularWindow, angularData z a = p := by
  let A (p : Columns) := dot6 p.2.1 p.2.1
  let B (p : Columns) := dot6 p.2.1 p.2.2
  let C (p : Columns) := dot6 p.2.2 p.2.2
  have hA : ContinuousAt A q := by unfold A dot6 dot; fun_prop
  have hB : ContinuousAt B q := by unfold B dot6 dot; fun_prop
  have hC : ContinuousAt C q := by unfold C dot6 dot; fun_prop
  obtain ⟨_, _, _, ha, hb, hc⟩ := hq
  have h₁ : ∀ᶠ p in 𝓝 q, A p < 2 :=
    hA.eventually_lt continuousAt_const (by change dot6 q.2.1 q.2.1 < 2; rw [ha]; norm_num)
  have h₂ : ∀ᶠ p in 𝓝 q, C p < 2 :=
    hC.eventually_lt continuousAt_const (by change dot6 q.2.2 q.2.2 < 2; rw [hc]; norm_num)
  have h₃ : ∀ᶠ p in 𝓝 q, 1/2 < A p * C p - B p^2 :=
    continuousAt_const.eventually_lt ((hA.mul hC).sub (hB.pow 2)) (by
      change 1/2 < dot6 q.2.1 q.2.1 * dot6 q.2.2 q.2.2 - (dot6 q.2.1 q.2.2)^2
      rw [ha, hb, hc]
      norm_num)
  filter_upwards [h₁, h₂, h₃] with p l₁ l₂ l₃
  rintro x rfl ⟨m, hm, hp, hu, hv⟩
  have hz : (x.p, m) ∈ anchors := ⟨x.hp, hm, hp⟩
  obtain ⟨a, b, c, d, e, f, _⟩ := angular_basis hm hp hu hv
  refine ⟨(x.p, m), hz, (a, b, c, d), ?_, Prod.ext rfl (Prod.ext e.symm f.symm)⟩
  change dot6 x.u x.u < 2 at l₁
  change dot6 x.v x.v < 2 at l₂
  change 1/2 < dot6 x.u x.u * dot6 x.v x.v - (dot6 x.u x.v)^2 at l₃
  simp only [e, f, angular_dot hz] at l₁ l₂ l₃
  change a^2 + b^2 ≤ 2 ∧ c^2 + d^2 ≤ 2 ∧ 1/2 ≤ (a*d - b*c)^2
  exact ⟨by nlinarith only [l₁], by nlinarith only [l₂], by nlinarith only [l₃]⟩

end Hopf.Ambient.Deformation
