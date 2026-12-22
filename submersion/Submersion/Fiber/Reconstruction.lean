module

public import Submersion.Fiber.Synthesis

/-!
# Exact recovery on a square

Coefficient extraction undoes the reindexing on the line. The
absolutely convergent double sum can then be evaluated one
variable at a time on the original square.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Fiber

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def spectrum (f : Double E → ℂ) (v : ℤ × ℤ) := analyze v.2 (analyze v.1 f)
def read (g : E × ℝ → ℂ) (v : ℤ × ℤ) := analyze (tag v) g

structure Square (f : Double E → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  outer : Joined f
  inner : ∀ n, Joined (analyze n f)

variable {f : Double E → ℂ} {g : E × ℝ → ℂ}

theorem Square.rapid (h : Square f) : Rapid cost (spectrum f) := by
  have r := (rapid_analyze h.smooth h.outer).analyze h.inner
  exact r.reindex id cost_one (by norm_num : (0:ℝ) ≤ 4) 2 tag_bound

theorem read_rapid (s : ContDiff ℝ ∞ g) (h : Joined g) : Rapid cost (read g) :=
  (rapid_analyze s h).reindex tag cost_one (by norm_num : (0:ℝ) ≤ 1) 1 (by simp [cost])

theorem read_signal {a : ℤ × ℤ → E → ℂ} (h : Rapid cost a)
    (eq : ∀ x t, t ∈ Ioc (0:ℝ) 1 → g (x,t) = signal a (x,t)) : read g = a := by
  funext v x
  have s := h.tagged.summable summable_freq x
  have e := analyze_synth s (tag v)
  rw [Equiv.symm_apply_apply] at e
  exact (coeff_congr (f := fun t ↦ g (x,t)) (g := fun t ↦ signal a (x,t))
    (fun t ht ↦ eq _ _ ht) (tag v)).trans e

theorem invert_at (s : ContDiff ℝ ∞ g) (h : Joined g) (x : E) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) : synth (fun m ↦ analyze m g x) t = g (x,t) :=
  invert (f := fun y ↦ g (x,y)) (s.continuous.comp
    ((continuous_const (y := x)).prodMk continuous_id)) (h.ends x).symm
    ((rapid_analyze s h).summable summable_freq x) ht

theorem Square.invert (h : Square f) (x : E) {t u : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) (hu : u ∈ Ioc (0:ℝ) 1) :
    play (spectrum f) ((x,t),u) = f ((x,t),u) := by
  rw [play, (h.rapid.play_summable _).tsum_prod]
  refine Eq.trans ?_ (invert_at h.smooth h.outer (x,t) hu)
  apply tsum_congr
  intro n
  change (∑' m, wave n u * (wave m t * analyze m (analyze n f) x)) =
    wave n u * analyze n f (x,t)
  rw [tsum_mul_left]
  exact congrArg (wave n u * ·) (invert_at (smooth_analyze h.smooth n) (h.inner n) x ht)

end Submersion.Fiber
