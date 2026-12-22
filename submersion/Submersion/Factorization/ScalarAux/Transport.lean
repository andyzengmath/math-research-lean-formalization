module

public import Submersion.Factorization.ScalarAux.Bridge
public import Submersion.Factorization.ScalarAux.Matching
public import Submersion.Factorization.ScalarAux.Decay

/-!
# Freezing the normalized remainder at the inner end

The profile is constant at the inner end and equal to the identity at
the outer end. The quotient of the two model values cancels the radius
exactly, leaving a smooth coefficient at radius zero.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.ScalarAux

def freeze (s : ℝ) : ℝ := 1 + Real.smoothTransition (s-1) * (s-1)

theorem freeze_smooth : ContDiff ℝ ∞ freeze := by
  have a : ContDiff ℝ ∞ (fun s : ℝ ↦ s-1) := contDiff_id.sub contDiff_const
  exact contDiff_const.add ((Real.smoothTransition.contDiff.comp a).mul a)

theorem freeze_inner {s : ℝ} (h : s ≤ 1) : freeze s = 1 := by
  simp [freeze, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]

theorem freeze_outer {s : ℝ} (h : 2 ≤ s) : freeze s = s := by
  rw [freeze, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

def region : Set ℝ := Icc 0 3

theorem freeze_region {s : ℝ} (h : s ∈ region) : 0 < freeze s ∧ freeze s ∈ region := by
  rcases le_total s 1 with e | e
  · rw [freeze_inner e]
    norm_num [region]
  have d := sub_nonneg.mpr e
  have p : 0 < freeze s := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (Real.smoothTransition.nonneg _) d)
  refine ⟨p, p.le, ?_⟩
  exact (add_le_add_right (mul_le_of_le_one_left d (Real.smoothTransition.le_one _)) 1
    ).trans (by linarith [show s ≤ 3 from h.2])

def core (z : ℝ) (l : ℕ) (H : ℝ → ℂ) (r s : ℝ) : ℂ := s^l • H (z + r*s)

def coeff (z : ℝ) (l : ℕ) (H : ℝ → ℂ) (q : Point) : ℂ :=
  core z l H q.1 q.2.2 * (core z l H q.1 (freeze q.2.2))⁻¹ * bridge q.2.1 q.2.2

variable {m l : ℕ} {v H : ℝ → ℂ} {r z s : ℝ} {y : ℂ}

theorem core_ne (p : s ∈ region) (ne : H (z + r * freeze s) ≠ 0) :
    core z l H r (freeze s) ≠ 0 :=
  smul_ne_zero (pow_ne_zero l (freeze_region p).1.ne') ne

theorem core_model (z : ℝ) (l : ℕ) (H : ℝ → ℂ) (r s : ℝ) :
    model z l H (z+r*s) = r^l • core z l H r s := by
  rw [model, add_sub_cancel_left, mul_pow, mul_smul, core]

theorem core_smooth (h : ContDiff ℝ ∞ H) (z : ℝ) (l : ℕ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ core z l H q.1 q.2) := by
  unfold core
  exact (contDiff_snd.pow l).smul (h.comp (by fun_prop :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ z + q.1 * q.2)))

theorem coeff_smooth (h : ContDiff ℝ ∞ H) {q : Point}
    (ne : core z l H q.1 (freeze q.2.2) ≠ 0) (b : segment q.2.1 q.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (coeff z l H) q := by
  have c := core_smooth h z l
  have f : ContDiff ℝ ∞ (fun q : Point ↦ core z l H q.1 q.2.2) :=
    c.comp (f := fun w : Point ↦ (w.1,w.2.2)) (by fun_prop)
  have g : ContDiff ℝ ∞ (fun q : Point ↦ core z l H q.1 (freeze q.2.2)) :=
    c.comp (f := fun w : Point ↦ (w.1,freeze w.2.2))
      (contDiff_fst.prodMk (freeze_smooth.comp (contDiff_snd.comp contDiff_snd)))
  have d : ContDiffAt ℝ ∞ (fun w : Point ↦ bridge w.2.1 w.2.2) q :=
    (bridge_smooth (t := q.2) b).comp (f := Prod.snd) q contDiffAt_snd
  have i := (g.contDiffAt (x := q)).inv ne
  exact ((f.contDiffAt (x := q)).mul i).mul d

theorem coeff_near (h : ContDiff ℝ ∞ H) (nz : H z ≠ 0) (l : ℕ)
    (hy : y ∈ arc) (p : s ∈ region) :
    ∀ᶠ q in 𝓝 (0, y, s), ContDiffAt ℝ ∞ (coeff z l H) q := by
  let D (q : Point) := core z l H q.1 (freeze q.2.2)
  have d : Continuous D := (core_smooth h z l).continuous.comp
    (continuous_fst.prodMk (freeze_smooth.continuous.comp (continuous_snd.comp continuous_snd)))
  have ne : D (0,y,s) ≠ 0 := core_ne p (by simpa using nz)
  have cs := segment_smooth.continuous.comp (continuous_snd (X := ℝ))
  filter_upwards [d.continuousAt.eventually_ne ne,
    (cs.continuousAt (x := (0,y,s))).eventually_ne (segment_ne hy s)] with q a b
  exact coeff_smooth h a b

end Submersion.Factorization.ScalarAux
