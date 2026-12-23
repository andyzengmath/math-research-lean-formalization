import Hopf.Planes
import Hopf.Compact
import Hopf.Analysis

/-!
# Euclidean orthonormal tangent frames on the sphere product

Every independent tangent pair admits an upper-triangular change to an orthonormal pair.
Minimizing on this compact slice gives a minimum over all frames for any continuous
formula invariant under these basis changes.
-/

namespace Hopf.Ambient

open Set Metric

/-- The Euclidean orthonormal tangent pairs over the whole sphere product. -/
def normalFrames : Set (V6 ℝ × V6 ℝ × V6 ℝ) :=
  {z | unitSphereProduct z.1 ∧ tangentAt z.1 z.2.1 ∧ tangentAt z.1 z.2.2 ∧
    dot6 z.2.1 z.2.1 = 1 ∧ dot6 z.2.1 z.2.2 = 0 ∧ dot6 z.2.2 z.2.2 = 1}

private theorem mem_unitBall {u : V6 ℝ} (hu : dot6 u u = 1) :
    u ∈ closedBall (0 : V6 ℝ) 1 := by
  rw [mem_closedBall_zero_iff]
  simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one]
  unfold dot6 dot at hu
  have h₁ := mul_self_nonneg u.1.1
  have h₂ := mul_self_nonneg u.1.2.1
  have h₃ := mul_self_nonneg u.1.2.2
  have h₄ := mul_self_nonneg u.2.1
  have h₅ := mul_self_nonneg u.2.2.1
  have h₆ := mul_self_nonneg u.2.2.2
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- Tangency and the Gram matrix equations cut out a compact slice. -/
theorem compact_normalFrames : IsCompact normalFrames := by
  have hB := isCompact_closedBall (0 : V6 ℝ) 1
  apply (compact_product.prod (hB.prod hB)).of_isClosed_subset
  · unfold normalFrames unitSphereProduct tangentAt
    repeat' apply IsClosed.and
    all_goals
      apply isClosed_eq _ continuous_const
      simp only [dot6, dot]
      fun_prop
  · rintro z ⟨hp, _, _, hu, _, hv⟩
    exact ⟨hp, mem_unitBall hu, mem_unitBall hv⟩

private theorem dot6_smul (x : V6 ℝ) (s : ℝ) (y : V6 ℝ) :
    dot6 x (s • y) = s * dot6 x y :=
  dot6_scale_right s x y

private theorem dot6_smul_left (s : ℝ) (x y : V6 ℝ) :
    dot6 (s • x) y = s * dot6 x y := by
  rw [dot6_comm, dot6_smul, dot6_comm y x]

private theorem dot6_add (x y z : V6 ℝ) : dot6 x (y + z) = dot6 x y + dot6 x z :=
  dot6_add_right x y z

private theorem dot6_zero (x : V6 ℝ) : dot6 x 0 = 0 := by
  simp [dot6, dot]

/-- Every orthonormal pair satisfies the independence condition of an ambient frame. -/
theorem normal_frame (z : V6 ℝ × V6 ℝ × V6 ℝ) (hz : z ∈ normalFrames) :
    Independent z.2.1 z.2.2 := by
  obtain ⟨_, _, _, huu, huv, hvv⟩ := hz
  intro a b hab
  change a • z.2.1 + b • z.2.2 = 0 at hab
  constructor
  · simpa [dot6_add, dot6_smul, dot6_zero, huu, huv] using congrArg (dot6 z.2.1) hab
  · have hvu := (dot6_comm z.2.2 z.2.1).trans huv
    simpa [dot6_add, dot6_smul, dot6_zero, hvu, hvv] using congrArg (dot6 z.2.2) hab

private theorem tangent_smul {p u : V6 ℝ} (hu : tangentAt p u) (s : ℝ) :
    tangentAt p (s • u) := by
  change tangentAt p (scale6 s u)
  simp [tangentAt, scale6, dot_scale_right, hu.1, hu.2]

private theorem tangent_add {p u v : V6 ℝ} (hu : tangentAt p u) (hv : tangentAt p v) :
    tangentAt p (u + v) := by
  change tangentAt p (add6 u v)
  simp [tangentAt, add6, dot_add_right, hu.1, hu.2, hv.1, hv.2]

private theorem unit_smul {u : V6 ℝ} (hu : u ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ dot6 (c • u) (c • u) = 1 := by
  have hpos := dot6_self_pos u hu
  refine ⟨(Real.sqrt (dot6 u u))⁻¹, inv_ne_zero (Real.sqrt_pos.2 hpos).ne', ?_⟩
  rw [dot6_smul_left, dot6_smul, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hpos.le,
    inv_mul_cancel₀ hpos.ne']

/-- Gram–Schmidt changes the two generators at fixed base point, with nonzero diagonal. -/
theorem normalize_frame (x : Frame ℝ) :
    ∃ a b c : ℝ, a ≠ 0 ∧ c ≠ 0 ∧ (x.p, a • x.u, b • x.u + c • x.v) ∈ normalFrames := by
  have hu : x.u ≠ 0 := by
    intro h
    apply one_ne_zero ((x.independent 1 0 ?_).1)
    change (1 : ℝ) • x.u + (0 : ℝ) • x.v = 0
    simp [h]
  let k := -dot6 x.u x.v / dot6 x.u x.u
  let w := k • x.u + x.v
  have hw : w ≠ 0 := by
    intro h
    apply one_ne_zero ((x.independent k 1 ?_).2)
    change k • x.u + (1 : ℝ) • x.v = 0
    simpa only [one_smul] using h
  have huw : dot6 x.u w = 0 := by
    change dot6 x.u (k • x.u + x.v) = 0
    rw [dot6_add, dot6_smul, show k * dot6 x.u x.u = -dot6 x.u x.v from
      div_mul_cancel₀ _ (dot6_self_pos x.u hu).ne', neg_add_cancel]
  obtain ⟨a, ha, hau⟩ := unit_smul hu
  obtain ⟨c, hc, hcw⟩ := unit_smul hw
  refine ⟨a, c * k, c, ha, hc, ?_⟩
  rw [show (c * k) • x.u + c • x.v = c • w by simp only [w, smul_add, smul_smul]]
  refine ⟨x.hp, tangent_smul x.hu a, tangent_smul (tangent_add (tangent_smul x.hu k) x.hv) c,
    hau, ?_, hcw⟩
  simp only [dot6_smul_left, dot6_smul, huw, mul_zero]

/-- A continuous formula on the normalized slice, invariant under the indicated changes
of generators, achieves its minimum over all independent tangent frames. -/
theorem frame_minimum (F : V6 ℝ → V6 ℝ → V6 ℝ → ℝ)
    (cont : ContinuousOn (fun z : V6 ℝ × V6 ℝ × V6 ℝ ↦ F z.1 z.2.1 z.2.2) normalFrames)
    (basis : ∀ (x : Frame ℝ) (a b c : ℝ), a ≠ 0 → c ≠ 0 →
      F x.p (a • x.u) (b • x.u + c • x.v) = F x.p x.u x.v) :
    ∃ x : Frame ℝ, ∀ y : Frame ℝ, F x.p x.u x.v ≤ F y.p y.u y.v := by
  obtain ⟨a, b, c, _, _, hz₀⟩ := normalize_frame (testFrame : Frame ℝ)
  obtain ⟨z, hz, hmin⟩ := compact_normalFrames.exists_isMinOn ⟨_, hz₀⟩ cont
  refine ⟨⟨z.1, z.2.1, z.2.2, hz.1, hz.2.1, hz.2.2.1, normal_frame z hz⟩, ?_⟩
  intro y
  obtain ⟨a', b', c', ha, hc, hy⟩ := normalize_frame y
  exact (isMinOn_iff.mp hmin _ hy).trans_eq (basis y a' b' c' ha hc)

end Hopf.Ambient
