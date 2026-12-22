module

public import Submersion.Fiber.Linearity
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth endpoint correction for arbitrary line data

Use the next period near zero and the current period near one.
Periodic data pass through unchanged. The two pieces agree as
germs at the identified endpoints for every input.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Fiber

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def switch (t : ℝ) : ℂ := Real.smoothTransition (3*t-1)

def fold (g : E × ℝ → ℂ) (z : E × ℝ) :=
  switch z.2 * g z + (1 - switch z.2) * g (z.1,z.2+1)

theorem smooth_switch : ContDiff ℝ ∞ switch :=
  Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem smooth_fold {g : E × ℝ → ℂ} (s : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fold g) :=
  ((smooth_switch.comp contDiff_snd).mul s).add
    ((contDiff_const.sub (smooth_switch.comp contDiff_snd)).mul
      (s.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem fold_joined (g : E × ℝ → ℂ) : Joined (fold g) := by
  intro x
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1/4:ℝ) < 0)
    (by norm_num : (0:ℝ) < 1/4)] with t ht
  have a : switch t = 0 := by
    rw [switch, Real.smoothTransition.zero_of_nonpos (by linarith [ht.2]), Complex.ofReal_zero]
  have b : switch (t+1) = 1 := by
    rw [switch, Real.smoothTransition.one_of_one_le (by linarith [ht.1]), Complex.ofReal_one]
  simp [fold, a, b]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem fold_signal {a : ℤ × ℤ → E → ℂ} {g : E × ℝ → ℂ}
    (eq : ∀ x t, t ∈ Icc (0:ℝ) 2 → g (x,t) = signal a (x,t)) :
    ∀ x t, t ∈ Ioc (0:ℝ) 1 → fold g (x,t) = signal a (x,t) := by
  intro x t ht
  have p : t ∈ Icc (0:ℝ) 2 := ⟨ht.1.le, by linarith [ht.2]⟩
  have q : t+1 ∈ Icc (0:ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e : signal a (x,t+1) = signal a (x,t) := periodic_synth _ _
  simp only [fold, eq _ _ p, eq _ _ q, e]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem fold_add (g h : E × ℝ → ℂ) : fold (g+h) = fold g + fold h := by
  funext z
  simp only [fold, Pi.add_apply]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem fold_scale (a : E → ℂ) (g : E × ℝ → ℂ) :
    fold (fun y ↦ a y.1 * g y) = fun z ↦ a z.1 * fold g z := by
  funext z
  simp only [fold]
  ring

end Submersion.Fiber
