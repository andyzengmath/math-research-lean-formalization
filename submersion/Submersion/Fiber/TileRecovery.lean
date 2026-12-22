module

public import Submersion.Fiber.Transmit

/-!
# Reading each ball from arbitrary smooth line data

The folded samples have matching germs at the endpoints. They
therefore define a smooth inverse Fourier series in two variables.
On encoded data the result agrees with the original on the ball.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Fiber

open Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def position (n : ℕ) (z : E × Plane) : Double E :=
  ((z.1,(shrink (size n) z.2).1),(shrink (size n) z.2).2)

def output (g : Smooth (E × ℝ)) (n : ℕ) (z : E × Plane) : ℝ :=
  (decode (fold (sample g.val n)) (position n z)).re

theorem folded (g : Smooth (E × ℝ)) (n : ℕ) : ContDiff ℝ ∞ (fold (sample g.val n)) :=
  smooth_fold (smooth_sample g.property n)

theorem output_add (g h : Smooth (E × ℝ)) (n : ℕ) (z : E × Plane) :
    output (g+h) n z = output g n z + output h n z := by
  have e : (g+h).val = g.val + h.val := rfl
  rw [output, e, sample_add, fold_add, decode_add (folded g n) (folded h n)
    (fold_joined _) (fold_joined _), Complex.add_re]
  rfl

theorem output_scale (a : Smooth E) (g : Smooth (E × ℝ)) (n : ℕ) (z : E × Plane) :
    output (projection E ℝ a * g) n z = a.val z.1 * output g n z := by
  have e : (projection E ℝ a * g).val = fun w ↦ a.val w.1 * g.val w := rfl
  rw [output, e, sample_scale, fold_scale (fun x ↦ (a.val x:ℂ)),
    decode_scale (fun x ↦ (a.val x:ℂ))]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

variable [FiniteDimensional ℝ E]

theorem smooth_output (g : Smooth (E × ℝ)) (n : ℕ) : ContDiff ℝ ∞ (output g n) := by
  have h := (smooth_shrink (size n)).comp (contDiff_snd (E := E))
  have p : ContDiff ℝ ∞ (position (E := E) n) := (contDiff_fst.prodMk h.fst).prodMk h.snd
  have d : ContDiff ℝ ∞ (decode (fold (sample g.val n))) :=
    (read_rapid (folded g n) (fold_joined _)).play_smooth
  exact Complex.reCLM.contDiff.comp (d.comp p)

theorem recovered (f : Smooth (E × Plane)) (n : ℕ) (z : E × Plane)
    (hz : z.2 ∈ ball (0:Plane) (size n)) : output (transmit f) n z = f.val z := by
  have sampled (x) (t) (ht : t ∈ Icc (0:ℝ) 2) :
      sample (transmit f).val n (x,t) = signal (spectrum (tile (size n) f)) (x,t) :=
    sample_send (signals f) n x ht
  have eq := fold_signal sampled
  obtain ⟨a,b⟩ := inside (size_pos n) hz
  have e := decode_encode (tile_square (size n) f) eq z.1 a b
  rw [on_tile (size_pos n) f z.1 hz] at e
  exact (congrArg Complex.re e).trans (Complex.ofReal_re _)

end Submersion.Fiber
