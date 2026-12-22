module

public import Submersion.Fiber.Slots

/-!
# Retrieving each signal on two adjacent periods

Read the two real coordinates at translated points. This operation
is smooth and linear in arbitrary line data, so the endpoint
correction always applies.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Fiber

open Metric

variable {E : Type}

def atSlot (i : Slot) (z : E × ℝ) := (z.1, z.2 - 1 + location i)

def sample (g : E × ℝ → ℝ) (n : ℕ) (z : E × ℝ) : ℂ :=
  g (atSlot (false,n) z) + g (atSlot (true,n) z) * Complex.I

theorem take_part (g : Signals E) (i : Slot) (x : E) {t : ℝ} (h : t ∈ Icc (0:ℝ) 2) :
    send g (atSlot i (x,t)) = part i.1 (g i.2 (x,t)) := by
  have b : dist (t-1 + location i) (location i) ≤ 1 := by
    rw [Real.dist_eq, add_sub_cancel_right, abs_le]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [near g (i := i) (z := atSlot i (x,t)) (b.trans_lt (by norm_num))]
  have e : cutoff i (t-1 + location i) = 1 := (cutoff i).one_of_mem_closedBall b
  simp only [emit, atSlot, e, add_sub_cancel_right, sub_add_cancel, one_mul]

theorem sample_send (g : Signals E) (n : ℕ) (x : E) {t : ℝ} (h : t ∈ Icc (0:ℝ) 2) :
    sample (send g) n (x,t) = g n (x,t) := by
  rw [sample, take_part g _ _ h, take_part g _ _ h]
  exact Complex.re_add_im _

theorem sample_add (g h : E × ℝ → ℝ) (n : ℕ) :
    sample (g+h) n = sample g n + sample h n := by
  funext z
  simp only [sample, Pi.add_apply, Complex.ofReal_add]
  ring

theorem sample_scale (a : E → ℝ) (g : E × ℝ → ℝ) (n : ℕ) :
    sample (fun z ↦ a z.1 * g z) n = fun z ↦ (a z.1:ℂ) * sample g n z := by
  funext z
  simp only [sample, atSlot, Complex.ofReal_mul]
  ring

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_sample {g : E × ℝ → ℝ} (s : ContDiff ℝ ∞ g) (n : ℕ) :
    ContDiff ℝ ∞ (sample g n) := by
  have a (i) : ContDiff ℝ ∞ (atSlot (E := E) i) := by unfold atSlot; fun_prop
  have b (i) := Complex.ofRealCLM.contDiff.comp (s.comp (a i))
  exact (b (false,n)).add ((b (true,n)).mul contDiff_const)

end Submersion.Fiber
