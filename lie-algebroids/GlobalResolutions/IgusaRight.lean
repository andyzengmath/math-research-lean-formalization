module

public import GlobalResolutions.IgusaPath
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# Right velocities of the Igusa path

After fixing the heights every coordinate is affine on a short
right-hand interval. At a tie the larger of two slopes gives the
right slope of the maximum. This supplies the derivative needed
for the fundamental theorem at knots and pauses as well.
-/

open Filter Set
open scoped Topology

namespace GlobalResolutions.Kernel.Igusa

section Slopes

variable {x : ℝ} {f g : ℝ → ℝ}

private def RightAffine (x : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a : ℝ, ∀ᶠ t in 𝓝[≥] x, f t = f x + a * (t - x)

private theorem RightAffine.const (x c : ℝ) : RightAffine x (fun _ => c) :=
  ⟨0, Eventually.of_forall fun _ => by simp⟩

private theorem RightAffine.neg (hf : RightAffine x f) : RightAffine x (fun t => -f t) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨-a, ?_⟩
  filter_upwards [ha] with t ht
  rw [ht]
  ring

private theorem RightAffine.sup (hf : RightAffine x f) (hg : RightAffine x g) :
    RightAffine x (fun t => max (f t) (g t)) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  have hfa : ContinuousAt (fun t => f x + a * (t - x)) x := by fun_prop
  have hgb : ContinuousAt (fun t => g x + b * (t - x)) x := by fun_prop
  rcases lt_trichotomy (f x) (g x) with h | h | h
  · refine ⟨b, ?_⟩
    filter_upwards [ha, hb, (hfa.eventually_lt hgb (by simpa using h)).filter_mono
      nhdsWithin_le_nhds] with t ht hu hv
    rw [ht, hu, max_eq_right hv.le, max_eq_right h.le]
  · refine ⟨max a b, ?_⟩
    filter_upwards [ha, hb, self_mem_nhdsWithin] with t ht hu hv
    rw [ht, hu, h, max_self, max_mul_of_nonneg a b (sub_nonneg.mpr hv), add_max]
  · refine ⟨a, ?_⟩
    filter_upwards [ha, hb, (hgb.eventually_lt hfa (by simpa using h)).filter_mono
      nhdsWithin_le_nhds] with t ht hu hv
    rw [ht, hu, max_eq_left hv.le, max_eq_left h.le]

private theorem RightAffine.inf (hf : RightAffine x f) (hg : RightAffine x g) :
    RightAffine x (fun t => min (f t) (g t)) := by
  simpa only [max_neg_neg, neg_neg] using (hf.neg.sup hg.neg).neg

private theorem RightAffine.derivative (hf : RightAffine x f) :
    ∃ a : ℝ, HasDerivWithinAt f a (Ioi x) x := by
  obtain ⟨a, ha⟩ := hf
  have hd : HasDerivAt (fun t => f x + a * (t - x)) a x := by
    simpa using (((hasDerivAt_id' x).sub_const x).const_mul a).const_add (f x)
  exact ⟨a, (hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ha (mem_Ici.mpr le_rfl)).mono
    Ioi_subset_Ici_self⟩

end Slopes

variable {d : ℕ}

private theorem coordinate_right (z : Times d) (x : ℝ) (j : Fin (d + 1)) :
    RightAffine x (fun t => coordinate (t, z) j) := by
  refine (RightAffine.const x (heights z j)).inf ((RightAffine.const x 0).sup ?_)
  refine ⟨-((d : ℝ) + 1), Eventually.of_forall fun t => ?_⟩
  dsimp [ramp]
  ring

private theorem theta_right (z : Times d) (x : ℝ) (i : Fin (d + 1)) :
    RightAffine x (fun t => theta (t, z) i) := by
  let f := fun j : Fin (d + 1) => fun t => coordinate (t, z) j
  have he : (fun t => theta (t, z) i) = (Finset.Ici i).sup' Finset.nonempty_Ici f := by
    funext t
    rw [Finset.sup'_apply]
    rfl
  rw [he]
  exact Finset.sup'_induction _ f (p := RightAffine x)
    (fun _ ha _ hb => ha.sup hb) (fun j _ => coordinate_right z x j)

/-- Right derivative for every time and height, including heights on switching walls. -/
theorem hasDerivWithinAt_right (z : Times d) (s : ℝ) :
    HasDerivWithinAt (fun t : ℝ => theta (t, z))
      (derivWithin (fun t : ℝ => theta (t, z)) (Ioi s) s) (Ioi s) s := by
  choose v hv using fun i => (theta_right z s i).derivative
  have h : HasDerivWithinAt (fun t : ℝ => theta (t, z)) v (Ioi s) s :=
    hasDerivWithinAt_pi.mpr hv
  rw [h.derivWithin (uniqueDiffWithinAt_Ioi s)]
  exact h

end GlobalResolutions.Kernel.Igusa
