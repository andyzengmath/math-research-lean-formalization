module

public import Submersion.Division.Parameterized

/-!
# Local division with a common product neighborhood

A compactly supported cutoff is applied to the full vector before
division. The target may in particular be a finite product of copies
of the scalars, giving a common base divisor for a finite family.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Submersion.Division

variable {D E P V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem flat_cutoff {u S : Set D} {χ : D → ℝ} {f : D → V} (op : IsOpen u)
    (support : tsupport χ ⊆ u) (sc : ContDiff ℝ ∞ χ)
    (sf : ContDiffOn ℝ ∞ f u) (flat : FlatAlong (u ∩ S) f) :
    ContDiff ℝ ∞ (fun y ↦ χ y • f y) ∧ FlatAlong S (fun y ↦ χ y • f y) := by
  have off (x) (hx : x ∉ u) : (fun y ↦ χ y • f y) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@support x) hx)] with y hy
    change χ y = 0 at hy
    rw [hy, zero_smul]
  have sm := sc.contDiffOn.fun_smul sf
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ u
    · exact sm.contDiffAt (op.mem_nhds hx)
    exact contDiffAt_const.congr_of_eventuallyEq (off _ hx)
  intro x hx j
  by_cases inside : x ∈ u
  · have b := norm_iteratedFDerivWithin_smul_le sc.contDiffOn sf op.uniqueDiffOn inside
      (n := j) (by simp)
    have z (i : ℕ) : iteratedFDerivWithin ℝ i f u x = 0 :=
      (iteratedFDerivWithin_of_isOpen i op inside).trans (flat x ⟨inside, hx⟩ i)
    rw [iteratedFDerivWithin_of_isOpen j op inside] at b
    apply norm_le_zero_iff.mp
    simpa only [z, norm_zero, mul_zero, Finset.sum_const_zero] using b
  exact flat_of_local (off _ inside) j

theorem extend_flat [FiniteDimensional ℝ D] {u S : Set D} {p : D} {f : D → V}
    (hu : u ∈ 𝓝 p) (sf : ContDiffOn ℝ ∞ f u) (flat : FlatAlong (u ∩ S) f) :
    ∃ g : D → V, ContDiff ℝ ∞ g ∧ FlatAlong S g ∧ g =ᶠ[𝓝 p] f := by
  obtain ⟨r, pr, sub⟩ := Metric.mem_nhds_iff.mp hu
  let χ : ContDiffBump p :=
    ⟨r/2/2, r/2, half_pos (half_pos pr), half_lt_self (half_pos pr)⟩
  have supp : tsupport χ ⊆ ball p r := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (half_lt_self pr)
  obtain ⟨s, h⟩ := flat_cutoff (S := S) isOpen_ball supp χ.contDiff (sf.mono sub)
    (fun y hy ↦ flat y ⟨sub hy.1, hy.2⟩)
  refine ⟨_, s, h, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with y hy
  change χ y = 1 at hy
  rw [hy, one_smul]

theorem product_neighborhood [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    {U : Set E} {W : Set P} {p : E} {z : P} {f : E × P → V}
    (hu : U ∈ 𝓝 p) (hw : W ∈ 𝓝 z) (sf : ContDiffOn ℝ ∞ f (U ×ˢ W))
    (flat : FlatAlong ((U ×ˢ W) ∩ over P {p}) f) :
    ∃ (r : E → ℝ) (g : E × P → V), ContDiff ℝ ∞ r ∧ (∀ x, 0 ≤ r x) ∧
      (∀ x, r x = 0 ↔ x = p) ∧ FlatAlong {p} r ∧ ContDiff ℝ ∞ g ∧
      FlatAlong (over P {p}) g ∧
      ∃ u ∈ 𝓝 p, ∃ w ∈ 𝓝 z, u ⊆ U ∧ w ⊆ W ∧
        ∀ x ∈ u, ∀ y ∈ w, f (x,y) = r x • g (x,y) := by
  obtain ⟨F, s, h, eq⟩ := extend_flat (p := (p,z))
    (mem_nhds_prod_iff.mpr ⟨U, hu, W, hw, Subset.rfl⟩) sf flat
  obtain ⟨r, g, sr, nn, zero, fr, sg, fg, prod⟩ := parameterized isClosed_singleton s h
  obtain ⟨u, h₁, w, h₂, sub⟩ := mem_nhds_prod_iff.mp eq
  refine ⟨r, g, sr, nn, zero, fr, sg, fg, u ∩ U, inter_mem h₁ hu, w ∩ W, inter_mem h₂ hw,
    inter_subset_right, inter_subset_right, ?_⟩
  intro x hx y hy
  have val : F (x,y) = f (x,y) := sub (show (x,y) ∈ u ×ˢ w from ⟨hx.1, hy.1⟩)
  exact val.symm.trans (prod x y)

end Submersion.Division
