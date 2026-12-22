module

public import Submersion.Factorization.GramJets.Stability

/-!
# Smoothness on a common pivot neighborhood

The pivot entry stays positive and its column ratios stay below two
on a neighborhood in the ambient space of all real matrices.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.GramJets

open Submersion.Interval

variable {p n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}
  {f : V → Mat p p} {Q R : V → Mat p n} {k : Fin p}

theorem entry_smooth (h : ContDiffAt ℝ ∞ Q x) (i j) :
    ContDiffAt ℝ ∞ (fun t ↦ Q t i j) x :=
  contDiffAt_pi.mp (contDiffAt_pi.mp h i) j

theorem gram_smooth (h : ContDiffAt ℝ ∞ Q x) :
    ContDiffAt ℝ ∞ (fun t ↦ gram (Q t)) x :=
  contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦
    ContDiffAt.sum fun l _ ↦ (entry_smooth h i l).mul (entry_smooth h j l)

theorem weight_smooth (h : ContDiffAt ℝ ∞ f x) (pos : 0 < f x k k) (i) :
    ContDiffAt ℝ ∞ (fun t ↦ weight (f t) k i) x :=
  (entry_smooth h i k).div ((entry_smooth h k k).sqrt pos.ne')
    (Real.sqrt_pos_of_pos pos).ne'

theorem residual_smooth (h : ContDiffAt ℝ ∞ f x) (pos : 0 < f x k k) :
    ContDiffAt ℝ ∞ (fun t ↦ residual (f t) k) x :=
  contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦
    (entry_smooth h i j).sub ((weight_smooth h pos i).mul (weight_smooth h pos j))

theorem direction_smooth (h : ContDiffAt ℝ ∞ Q x) (pos : 0 < gram (Q x) k k) :
    ContDiffAt ℝ ∞ (fun t ↦ direction (Q t) k) x :=
  (((entry_smooth (gram_smooth h) k k).sqrt pos.ne').inv
    (Real.sqrt_pos_of_pos pos).ne').smul (contDiffAt_pi.mp h k)

theorem shrink_smooth (h : ContDiffAt ℝ ∞ Q x) (pos : 0 < gram (Q x) k k) :
    ContDiffAt ℝ ∞ (fun t ↦ shrink (Q t) k) x :=
  contDiffAt_pi.mpr fun i ↦ (contDiffAt_pi.mp h i).sub
    ((weight_smooth (gram_smooth h) pos i).smul (direction_smooth h pos))

theorem rebuild_smooth (sf : ContDiffAt ℝ ∞ f x) (pf : 0 < f x k k)
    (sq : ContDiffAt ℝ ∞ Q x) (pq : 0 < gram (Q x) k k) (sr : ContDiffAt ℝ ∞ R x) :
    ContDiffAt ℝ ∞ (fun t ↦ rebuild (f t) (Q t) (R t) k) x :=
  contDiffAt_pi.mpr fun i ↦ (contDiffAt_pi.mp sr i).add
    ((weight_smooth sf pf i).smul (direction_smooth sq pq))

theorem good_near {A : Mat p p} (h : Good k A) : ∀ᶠ B in 𝓝 A, Good k B := by
  have u (i j : Fin p) : ContinuousAt (fun B : Mat p p ↦ B i j) A :=
    (entry_smooth (Q := id) contDiffAt_id i j).continuousAt
  refine (continuousAt_const.eventually_lt (u k k) h.1).and (eventually_all.mpr ?_)
  intro i
  exact (u i k).abs.eventually_lt (continuousAt_const.mul (u k k)) (h.2 i)

end Submersion.Factorization.GramJets
