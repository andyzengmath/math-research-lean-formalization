module

public import GlobalResolutions.PauseNull
import GlobalResolutions.StokesCoordinates

@[expose] public section

/-!
# Cutting the ordered time simplex at a fixed seam

The first l times lie at or above the seam and the remaining times
at or below it. Distinct closed pieces overlap only when at least one
sample time equals the seam.
-/

open Set MeasureTheory

namespace GlobalResolutions.Kernel.Upper

/-- A cut after l ordered times, with all heights retained. -/
def part (N d l : ℕ) (c : ℝ) : Set (Times N × Times d) :=
  {w | w ∈ domain N d ∧ ∀ i : Fin N, (i.val < l → c ≤ w.1 i) ∧ (l ≤ i.val → w.1 i ≤ c)}

theorem part_subset_domain (N d l : ℕ) (c : ℝ) : part N d l c ⊆ domain N d :=
  fun _ hw => hw.1

theorem isClosed_part (N d l : ℕ) (c : ℝ) : IsClosed (part N d l c) := by
  rw [part, ofPred_and, ofPred_forall]
  refine (Stokes.isCompact_domain N d).isClosed.inter (isClosed_iInter fun i => ?_)
  have hi : Continuous (fun w : Times N × Times d => w.1 i) :=
    (continuous_apply i).comp continuous_fst
  rw [ofPred_and, ofPred_forall, ofPred_forall]
  exact (isClosed_iInter fun _ => isClosed_le continuous_const hi).inter
    (isClosed_iInter fun _ => isClosed_le hi continuous_const)

theorem measurableSet_part (N d l : ℕ) (c : ℝ) : MeasurableSet (part N d l c) :=
  (isClosed_part N d l c).measurableSet

/-- Counting all times at or above c gives a cut even in the presence of ties. -/
theorem iUnion_part (N d : ℕ) (c : ℝ) :
    (⋃ l : Fin (N + 1), part N d l.val c) = domain N d := by
  refine Subset.antisymm (iUnion_subset fun l => part_subset_domain N d l.val c) ?_
  intro w hw
  let s := Finset.univ.filter fun i : Fin N => c ≤ w.1 i
  have hs : s.card ≤ N := by simpa using Finset.card_le_univ s
  refine mem_iUnion.mpr ⟨⟨s.card, Nat.lt_succ_of_le hs⟩, hw, fun i => ⟨?_, ?_⟩⟩
  · intro hi
    by_contra h
    have hsub : s ⊆ Finset.Iio i := by
      intro k hk
      apply Finset.mem_Iio.mpr
      by_contra hki
      exact h ((Finset.mem_filter.mp hk).2.trans (hw.1.2 (le_of_not_gt hki)))
    exact hi.not_ge ((Finset.card_le_card hsub).trans_eq (Fin.card_Iio i))
  · intro hi
    by_contra! h
    have hsub : Finset.Iic i ⊆ s := fun k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.le.trans (hw.1.2 (Finset.mem_Iic.mp hk))⟩
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hc
    exact hi.not_gt hc

private theorem aedisjoint_of_lt {N : ℕ} (d : ℕ) (c : ℝ) {l k : Fin (N + 1)} (h : l < k) :
    AEDisjoint volume (part N d l.val c) (part N d k.val c) := by
  let i : Fin N := ⟨l.val, h.trans_le (Fin.le_last k)⟩
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [Pause.ae_times_ne N d c] with w hw
  rintro ⟨hl, hk⟩
  exact hw i (le_antisymm ((hl.2 i).2 le_rfl) ((hk.2 i).1 h))

theorem pairwise_aedisjoint_part (N d : ℕ) (c : ℝ) :
    Pairwise fun l k : Fin (N + 1) => AEDisjoint volume (part N d l.val c) (part N d k.val c) := by
  intro l k h
  rcases lt_or_gt_of_ne h with hl | hk
  · exact aedisjoint_of_lt d c hl
  · exact (aedisjoint_of_lt d c hk).symm

/-- Integrate over the closed seam pieces, including the two extreme cuts. -/
theorem integral_parts {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Times N × Times d → E} (c : ℝ) (hg : Integrable g (measure N d)) :
    (∫ w, g w ∂measure N d) = ∑ l : Fin (N + 1), ∫ w in part N d l.val c, g w := by
  have h : IntegrableOn g (⋃ l : Fin (N + 1), part N d l.val c) volume := by
    rw [iUnion_part]
    exact hg
  have he := integral_iUnion_ae (fun l : Fin (N + 1) =>
    (measurableSet_part N d l.val c).nullMeasurableSet) (pairwise_aedisjoint_part N d c) h
  rw [iUnion_part, tsum_fintype] at he
  exact he

end GlobalResolutions.Kernel.Upper
