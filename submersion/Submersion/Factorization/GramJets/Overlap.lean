module

public import Submersion.Factorization.GramJets.Correction
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth continuation across a single overlap

A cutoff keeps the old parameter inside the known germ. The correction
restores the current Gram matrix and agrees with the old factor on a
neighborhood of the seam.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.GramJets

open Submersion.Interval

variable {p n k : ℕ} {G : ℝ → Mat p p} {Q R : ℝ → Mat p n} {x y : ℝ}

def Stable (G : ℝ → Mat p p) (k : ℕ) (x : ℝ) :=
  ContDiffAt ℝ ∞ G x ∧ PSD (G x) ∧ rank (G x) = k

def LiftAt (G : ℝ → Mat p p) (Q : ℝ → Mat p n) (x : ℝ) :=
  ContDiffAt ℝ ∞ Q x ∧ gram (Q x) = G x

def Around (G : ℝ → Mat p p) (Q : ℝ → Mat p n) (x : ℝ) :=
  ∀ᶠ t in 𝓝 x, LiftAt G Q t

theorem Around.congr (h : Around G Q x) (e : R =ᶠ[𝓝 x] Q) : Around G R x := by
  filter_upwards [h, e.eventuallyEq_nhds] with t ht eq
  exact ⟨ht.1.congr_of_eventuallyEq eq, by rw [eq.eq_of_nhds, ht.2]⟩

def splice (x : ℝ) (Q R : ℝ → Mat p n) (t : ℝ) := if t ≤ x then Q t else R t

theorem splice_left (e : Q =ᶠ[𝓝 x] R) (l : y ≤ x) :
    splice x Q R =ᶠ[𝓝 y] Q := by
  rcases l.eq_or_lt with rfl | lt
  · filter_upwards [e] with t eq
    simp [splice, eq]
  filter_upwards [gt_mem_nhds lt] with t ht using ite_eq_left (le_of_lt ht)

theorem splice_right (e : Q =ᶠ[𝓝 x] R) (l : x ≤ y) :
    splice x Q R =ᶠ[𝓝 y] R := by
  rcases l.eq_or_lt with rfl | lt
  · filter_upwards [e] with t eq
    simp [splice, eq]
  filter_upwards [lt_mem_nhds lt] with t ht using ite_eq_right (not_le_of_gt ht)

theorem clamp_germ {P : ℝ → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ s =ᶠ[𝓝 x] id ∧ ∀ t, P (s t) := by
  obtain ⟨δ, d, b⟩ := Metric.eventually_nhds_iff.mp h
  let u : ContDiffBump x := ⟨δ/2, δ, by linarith, by linarith⟩
  refine ⟨fun t ↦ u t * (t-x) + x,
    (u.contDiff.mul (contDiff_id.sub contDiff_const)).add contDiff_const, ?_, ?_⟩
  · filter_upwards [u.eventuallyEq_one] with t ht
    simp [ht]
  intro t
  by_cases l : dist t x < δ
  · apply b
    rw [Real.dist_eq, add_sub_cancel_right, abs_mul, abs_of_nonneg u.nonneg]
    rw [Real.dist_eq] at l
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) u.le_one) l
  dsimp only
  rw [u.zero_of_le_dist (le_of_not_gt l), zero_mul, zero_add]
  exact h.self_of_nhds

theorem on_chart {U : Set (Mat p p)} {T : Corrector p n} (c : Chart k U T)
    (near : ∀ᶠ t in 𝓝 x, Stable G k t ∧ G t ∈ U) (f : Around G Q x) :
    ∃ R, R =ᶠ[𝓝 x] Q ∧ ∀ t, Stable G k t → G t ∈ U → LiftAt G R t := by
  obtain ⟨s, sm, id, covers⟩ := clamp_germ (near.and f)
  refine ⟨fun t ↦ T (G t) (Q (s t)), ?_, ?_⟩
  · filter_upwards [near, f, id] with t ht hq eq
    rw [eq]
    exact c.fixes ht.2 ht.1.2.1 ht.1.2.2.le hq.2
  intro t ht u
  obtain ⟨⟨_, g⟩, l, e⟩ := covers t
  have m : gram (Q (s t)) ∈ U := e.symm ▸ g
  exact ⟨c.compose (g := Q ∘ s) u m ht.1 (l.comp t sm.contDiffAt),
    (c.exact_factor _ u ht.2.1 ht.2.2.le _ m).1⟩

end Submersion.Factorization.GramJets
