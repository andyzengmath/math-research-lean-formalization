module

public import Submersion.Fiber.Analysis
public import Submersion.Fiber.Summation

/-!
# Synthesis with one or two frequency indices

The integer tag controls both coordinate frequencies. Derivatives in
any joint direction therefore have summable bounds after localization.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Fiber

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Double (E : Type) := (E × ℝ) × ℝ

def cost (v : ℤ × ℤ) := freq (tag v)

theorem cost_one (v : ℤ × ℤ) : 1 ≤ cost v := freq_ge _

theorem cost_sum : SummableWeight cost := summable_freq.comp_injective tag.injective

def tones (a : ℤ × ℤ → E → ℂ) (v : ℤ × ℤ) (z : Double E) :=
  wave v.1 z.2 * (wave v.2 z.1.2 * a v z.1.1)

def play (a : ℤ × ℤ → E → ℂ) (z : Double E) := ∑' v, tones a v z

def signal (a : ℤ × ℤ → E → ℂ) (z : E × ℝ) :=
  synth (fun n ↦ a (tag.symm n) z.1) z.2

variable {a : ℤ × ℤ → E → ℂ}

theorem Rapid.tones (h : Rapid cost a) : Rapid cost (Fiber.tones a) := by
  let L := ContinuousLinearMap.fst ℝ (E × ℝ) ℝ
  let P := ContinuousLinearMap.fst ℝ E ℝ
  let Q := ContinuousLinearMap.snd ℝ E ℝ
  have one := (h.comp (P.comp L)).modulate (Q.comp L) Prod.snd (fun i ↦ (projections i).2)
  exact one.modulate (ContinuousLinearMap.snd ℝ (E × ℝ) ℝ) Prod.fst
    (fun i ↦ (projections i).1)

theorem Rapid.tagged (h : Rapid cost a) : Rapid freq (fun n ↦ a (tag.symm n)) := by
  exact h.reindex tag.symm freq_ge (by norm_num : (0:ℝ) ≤ 1) 1 (by simp [cost])

theorem Rapid.signal_terms (h : Rapid cost a) :
    Rapid freq (fun n (z : E × ℝ) ↦ wave n z.2 * a (tag.symm n) z.1) := by
  apply (h.tagged.comp (ContinuousLinearMap.fst ℝ E ℝ)).modulate
    (ContinuousLinearMap.snd ℝ E ℝ) id
  intro i
  change freq i ≤ 2 * freq i
  linarith [freq_pos i]

theorem Rapid.play_summable (h : Rapid cost a) (z : Double E) :
    Summable (fun v ↦ Fiber.tones a v z) := h.tones.summable cost_sum z

theorem Rapid.signal_summable (h : Rapid cost a) (z : E × ℝ) :
    Summable (fun n ↦ wave n z.2 * a (tag.symm n) z.1) :=
  h.signal_terms.summable summable_freq z

variable [FiniteDimensional ℝ E]

theorem Rapid.play_smooth (h : Rapid cost a) : ContDiff ℝ ∞ (play a) :=
  h.tones.sum cost_sum

theorem Rapid.signal_smooth (h : Rapid cost a) : ContDiff ℝ ∞ (signal a) :=
  h.signal_terms.sum summable_freq

end Submersion.Fiber
