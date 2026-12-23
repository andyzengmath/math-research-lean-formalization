import Hopf.TubeBasic

/-!
# Quadratic growth from a uniform fiber Hessian bound
-/

noncomputable section

open Set
open scoped ContDiff

namespace Hopf.Tube

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → ℝ} {b r : ℝ} {u v : V}

private theorem monotoneOn_unit_of_hasDerivAt {g g' : ℝ → ℝ}
    (hd : ∀ s ∈ Icc 0 1, HasDerivAt g (g' s) s)
    (hn : ∀ s ∈ Icc 0 1, 0 ≤ g' s) : MonotoneOn g (Icc 0 1) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ hn s (interior_subset hs))

theorem quadratic_growth (h : StrongBall r b f) (hu : RootIn r f u) (hv : ‖v‖ < r) :
    f u + b * ‖v - u‖ ^ 2 ≤ f v := by
  let d := v - u
  let p (s : ℝ) := u + s • d
  let c := b * ‖d‖ ^ 2
  let g (s : ℝ) := f (p s) - c * s ^ 2
  let g' (s : ℝ) := fderiv ℝ f (p s) d - (2 * c) * s
  have hp (s : ℝ) : HasDerivAt p d s := by
    simpa [p] using ((hasDerivAt_id s).smul_const d).const_add u
  have hball (s : ℝ) (hs : s ∈ Icc 0 1) : ‖p s‖ < r :=
    mem_ball_zero_iff.mp <| (convex_ball (0 : V) r).add_smul_sub_mem
      (mem_ball_zero_iff.mpr hu.1) (mem_ball_zero_iff.mpr hv) hs
  have hg (s : ℝ) (hs : s ∈ Icc 0 1) : HasDerivAt g (g' s) s := by
    have hf := ((h _ (hball s hs)).1.differentiableAt (by simp)).hasFDerivAt
    have hq := ((hasDerivAt_id s).pow 2).const_mul c
    simpa [g, g', mul_comm, mul_left_comm, mul_assoc] using
      (hf.comp_hasDerivAt s (hp s)).fun_sub hq
  have hg' (s : ℝ) (hs : s ∈ Icc 0 1) :
      HasDerivAt g' (hess f (p s) d d - 2 * c) s := by
    have hf := ((h _ (hball s hs)).1.fderiv_right (m := 1) (by simp)).differentiableAt_one
    have hd := (hf.hasFDerivAt.comp_hasDerivAt s (hp s)).clm_apply (hasDerivAt_const s d)
    simpa [g', hess] using hd.fun_sub (hasDerivAt_const_mul (2 * c) (x := s))
  have hm' := monotoneOn_unit_of_hasDerivAt hg' fun s hs ↦ by
    have hh := (h _ (hball s hs)).2 d
    dsimp [c]
    linarith
  have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have ho : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hm := monotoneOn_unit_of_hasDerivAt hg fun s hs ↦ by
    simpa [g', p, hu.2] using hm' hz hs hs.1
  have he := hm hz ho zero_le_one
  simpa [g, p, c, d, le_sub_iff_add_le] using he

theorem root_unique (hb : 0 < b) (h : StrongBall r b f) (hu : RootIn r f u)
    (hv : RootIn r f v) : u = v := by
  by_contra hne
  have h₁ := quadratic_growth h hu hv.1
  have h₂ := quadratic_growth h hv hu.1
  rw [norm_sub_rev u v] at h₂
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  linarith [mul_pos hb (sq_pos_of_pos hn)]

end Hopf.Tube
