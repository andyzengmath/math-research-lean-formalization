module

public import GlobalResolutions.PauseNull
public import GlobalResolutions.PauseOrder
import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Image of the moving time domain

The strictly increasing time change on the moving set preserves and
reflects the weak time order. Its image omits exactly the tuples with
at least one time equal to the collapsed instant.
-/

open Set MeasureTheory

namespace GlobalResolutions.Kernel.Pause

variable {m : ℕ} (N : ℕ) (j : Fin (m + 1))

theorem mapsTo_collapse : MapsTo (collapse N j) (active N j) (domain N m) := by
  rintro w ⟨⟨⟨ht, ho⟩, hz⟩, hm⟩
  refine ⟨⟨fun i hi => erase_mem j (ht i hi), ?_⟩, hz⟩
  intro i k hik
  exact (strictMonoOn_erase j).monotoneOn (hm k) (hm i) (ho hik)

theorem injOn_collapse : InjOn (collapse N j) (active N j) := by
  intro v hv w hw h
  have ht := congrArg Prod.fst h
  have hz := congrArg Prod.snd h
  refine Prod.ext (funext fun i => ?_) hz
  exact (strictMonoOn_erase j).injOn (hv.2 i) (hw.2 i) (congrFun ht i)

theorem mem_image_collapse_iff {w : Times N × Times m} :
    w ∈ collapse N j '' active N j ↔ w ∈ domain N m ∧ ∀ i, w.1 i ≠ cut j := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨mapsTo_collapse N j hv, fun i => ?_⟩
    rcases hv.2 i with h | h
    · exact (erase_lt_cut h).ne
    · exact (cut_lt_erase h).ne'
  · rintro ⟨hw, hn⟩
    choose t ht hm he using fun i => exists_erase j (hw.1.1 i (mem_univ _)) (hn i)
    have ho : Antitone t := by
      intro i k hik
      rw [← (strictMonoOn_erase j).le_iff_le (hm k) (hm i), he k, he i]
      exact hw.1.2 hik
    have hd : (t, w.2) ∈ domain N m := ⟨⟨fun i _ => ht i, ho⟩, hw.2⟩
    exact ⟨(t, w.2), ⟨hd, hm⟩, Prod.ext (funext he) rfl⟩

theorem image_collapse_ae : collapse N j '' active N j =ᵐ[volume] domain N m := by
  filter_upwards [ae_times_ne N m (cut j)] with w hw
  exact (mem_image_collapse_iff N j).trans (and_iff_left hw)

end GlobalResolutions.Kernel.Pause
