module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Global representatives for finite jets on a compact collar
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.ScalarAux

variable {K U : Set ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n : WithTop ℕ∞} {φ : ℝ → ℝ} {u : ℝ → V}

structure Cutoff (K U : Set ℝ) (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  inside : tsupport φ ⊆ U
  compact : HasCompactSupport φ
  one : ∀ x ∈ K, φ =ᶠ[𝓝 x] fun _ ↦ 1

theorem cutoff (c : IsCompact K) (op : IsOpen U) (sub : K ⊆ U) :
    ∃ φ, Cutoff K U φ := by
  obtain ⟨S, os, inside, inc, cs⟩ := exists_open_between_and_isCompact_closure c op sub
  obtain ⟨T, ot, covers, small⟩ := normal_exists_closure_subset c.isClosed os inside
  obtain ⟨φ, s, _, e, o⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) os isClosed_closure small
  have val : tsupport φ = closure S := congrArg closure e
  refine ⟨φ, s, val.symm ▸ inc, show IsCompact (tsupport φ) from val.symm ▸ cs, ?_⟩
  intro x hx
  filter_upwards [ot.eventually_mem (covers hx)] with y hy
  exact (o y).mp (subset_closure hy)

theorem Cutoff.mul (h : Cutoff K U φ) (r : n ≤ ∞)
    (s : ∀ x ∈ U, ContDiffAt ℝ n u x) : ContDiff ℝ n (φ • u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport φ
  · exact (h.smooth.contDiffAt.of_le r).smul (s x (h.inside hx))
  apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  simp [hy]

theorem Cutoff.same (h : Cutoff K U φ) (u : ℝ → V) {x : ℝ} (hx : x ∈ K) :
    φ • u =ᶠ[𝓝 x] u := by
  filter_upwards [h.one _ hx] with y hy
  simp [hy]

theorem smooth_germ {x : ℝ} (s : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ u t) :
    ∃ g, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] u := by
  obtain ⟨U, inc, op, hx⟩ := mem_nhds_iff.mp s
  obtain ⟨φ, h⟩ := cutoff isCompact_singleton op (singleton_subset_iff.mpr hx)
  exact ⟨φ • u, h.mul le_rfl (fun t ht ↦ inc ht), h.same _ (mem_singleton _)⟩

end Submersion.Factorization.ScalarAux
