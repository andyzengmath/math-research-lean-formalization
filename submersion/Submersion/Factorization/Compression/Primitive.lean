module

public import Submersion.Factorization.Compression.Unit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A C² primitive on each component of an open set

The additive constants of the phases are chosen independently. This
covers both punctured sides with a single function.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compression

open MeasureTheory

variable {h φ : ℝ → ℝ} {I : Set ℝ}

structure Phase (I : Set ℝ) (h φ : ℝ → ℝ) : Prop where
  op : IsOpen I
  speed : ContDiffOn ℝ 1 h I
  regular : ContDiffOn ℝ 2 φ I
  slope : ∀ x ∈ I, HasDerivAt φ (h x) x

theorem phase_exists (op : IsOpen I) (s : ContDiffOn ℝ 1 h I) : ∃ φ, Phase I h φ := by
  classical
  let anchor (S : Set ℝ) := if a : S.Nonempty then a.choose else 0
  let start (x : ℝ) := anchor (connectedComponentIn I x)
  let φ (x) := ∫ t in start x..x, h t
  have d (x) (hx : x ∈ I) : HasDerivAt φ (h x) x := by
    have mem := mem_connectedComponentIn hx
    have ne : (connectedComponentIn I x).Nonempty := ⟨x,mem⟩
    have first : start x ∈ connectedComponentIn I x := by
      simp only [start, anchor, dite_eq_left ne]
      exact ne.choose_spec
    have seg : uIcc (start x) x ⊆ I :=
      (isPreconnected_connectedComponentIn.ordConnected.uIcc_subset first mem).trans
        (connectedComponentIn_subset _ _)
    apply (intervalIntegral.integral_hasDerivAt_right
      (s.continuousOn.mono seg).intervalIntegrable
      (s.continuousOn.stronglyMeasurableAtFilter op x hx)
      (s.continuousOn.continuousAt (op.mem_nhds hx))).congr_of_eventuallyEq
    filter_upwards [op.connectedComponentIn.eventually_mem mem] with t ht
    simp only [φ, start, connectedComponentIn_eq ht]
  refine ⟨φ, op, s, ?_, d⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen op]
  exact ⟨fun x hx ↦ (d x hx).differentiableAt.differentiableWithinAt, by simp,
    s.congr fun x hx ↦ (d x hx).deriv⟩

end Submersion.Factorization.Compression
