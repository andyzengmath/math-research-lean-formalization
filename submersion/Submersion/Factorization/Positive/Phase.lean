module

public import Submersion.Factorization.Positive.Speed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating smooth angular speed separately on the two sides of zero

The integral always starts at an interior point on the same side as
its endpoint. No integrability at the singular point is required.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

variable {I : Set ℝ} {v φ : ℝ → ℝ}

structure Phase (I : Set ℝ) (v φ : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ φ (I \ {0})
  rate : ∀ x ∈ I \ {0}, HasDerivAt φ (v x) x

theorem primitive (c : I.OrdConnected) (op : IsOpen I) (mem : 0 ∈ I)
    (s : ContDiffOn ℝ ∞ v (I \ {0})) : ∃ φ, Phase I v φ := by
  obtain ⟨l, r, h, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds mem)
  obtain ⟨a, al, na⟩ := exists_between h.1
  obtain ⟨b, pb, br⟩ := exists_between h.2
  have ma := sub (show a ∈ Ioo l r from ⟨al, na.trans h.2⟩)
  have mb := sub (show b ∈ Ioo l r from ⟨h.1.trans pb, br⟩)
  have o : IsOpen (I \ {0}) := op.sdiff isClosed_singleton
  let φ (x : ℝ) := if 0 < x then ∫ t in b..x, v t else ∫ t in a..x, v t
  have d (x) (hx : x ∈ I \ {0}) : HasDerivAt φ (v x) x := by
    have der (y : ℝ) (hy : uIcc y x ⊆ I \ {0}) :
        HasDerivAt (fun u ↦ ∫ t in y..u, v t) (v x) x :=
      intervalIntegral.integral_hasDerivAt_right
        (s.continuousOn.mono hy).intervalIntegrable
        (s.continuousOn.stronglyMeasurableAtFilter o x hx)
        (s.continuousOn.continuousAt (o.mem_nhds hx))
    rcases lt_or_gt_of_ne (show x ≠ 0 from hx.2) with n | p
    · have neg := ordConnected_Iio.uIcc_subset (show a ∈ Iio 0 from na) (show x ∈ Iio 0 from n)
      apply (der a fun y hy ↦ ⟨c.uIcc_subset ma hx.1 hy, ne_of_lt (neg hy)⟩).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds n] with z hz
      exact ite_eq_right (not_lt.mpr (le_of_lt (show z < 0 from hz)))
    · have pos := ordConnected_Ioi.uIcc_subset (show b ∈ Ioi 0 from pb) (show x ∈ Ioi 0 from p)
      apply (der b fun y hy ↦ ⟨c.uIcc_subset mb hx.1 hy, ne_of_gt (pos hy)⟩).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds p] with z hz
      exact ite_eq_left hz
  have dif : DifferentiableOn ℝ φ (I \ {0}) :=
    fun x hx ↦ (d x hx).differentiableAt.differentiableWithinAt
  refine ⟨φ, contDiffOn_infty.mpr ?_, d⟩
  rintro (_ | n)
  · simpa using dif.continuousOn
  · rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen o]
    exact ⟨dif, by simp, (contDiffOn_infty.mp s n).congr fun x hx ↦ (d x hx).deriv⟩

end Submersion.Factorization.Positive
