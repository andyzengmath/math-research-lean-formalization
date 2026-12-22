module

public import Submersion.Fiber.Reconstruction

/-!
# Linearity with respect to functions of the base variables

The changes of frequency and both synthesis operations are fixed.
Every scalar depending only on the base passes through the
integrals and sums.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Fiber

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem analyze_add {f g : E × ℝ → ℂ} (s : ContDiff ℝ ∞ f) (t : ContDiff ℝ ∞ g) (n : ℤ) :
    analyze n (f+g) = analyze n f + analyze n g := by
  funext x
  exact coeff_add (s.continuous.comp ((continuous_const (y := x)).prodMk continuous_id))
    (t.continuous.comp ((continuous_const (y := x)).prodMk continuous_id)) n

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem analyze_scale (a : E → ℂ) (g : E × ℝ → ℂ) (n : ℤ) :
    analyze n (fun z ↦ a z.1 * g z) = fun x ↦ a x * analyze n g x :=
  funext fun x ↦ coeff_scale (a x) (fun t ↦ g (x,t)) n

def encode (f : Double E → ℂ) := signal (spectrum f)
def decode (g : E × ℝ → ℂ) := play (read g)

theorem encode_add {f g : Double E → ℂ} (s : Square f) (t : Square g) (z : E × ℝ) :
    encode (f+g) z = encode f z + encode g z := by
  have e (v) : spectrum (f+g) v = spectrum f v + spectrum g v := by
    rw [spectrum, analyze_add s.smooth t.smooth]
    exact analyze_add (smooth_analyze s.smooth _) (smooth_analyze t.smooth _) _
  simp only [encode, signal, synth, e, Pi.add_apply, mul_add]
  exact (s.rapid.signal_summable z).tsum_add (t.rapid.signal_summable z)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem encode_scale (a : E → ℂ) (f : Double E → ℂ) (z : E × ℝ) :
    encode (fun y ↦ a y.1.1 * f y) z = a z.1 * encode f z := by
  have e (v) : spectrum (fun y ↦ a y.1.1 * f y) v =
      fun x ↦ a x * spectrum f v x := by
    rw [spectrum, analyze_scale (fun y : E × ℝ ↦ a y.1)]
    exact analyze_scale a (analyze v.1 f) v.2
  simp only [encode, signal, synth, e, mul_left_comm (wave _ _) (a _), tsum_mul_left]

theorem decode_add {g h : E × ℝ → ℂ} (s : ContDiff ℝ ∞ g) (t : ContDiff ℝ ∞ h)
    (j : Joined g) (l : Joined h) (z : Double E) :
    decode (g+h) z = decode g z + decode h z := by
  have e (v) : read (g+h) v = read g v + read h v := analyze_add s t _
  simp only [decode, play, tones, e, Pi.add_apply, mul_add]
  exact ((read_rapid s j).play_summable z).tsum_add ((read_rapid t l).play_summable z)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem decode_scale (a : E → ℂ) (g : E × ℝ → ℂ) (z : Double E) :
    decode (fun y ↦ a y.1 * g y) z = a z.1.1 * decode g z := by
  simp only [decode, play, tones, read, analyze_scale a,
    mul_left_comm (wave _ _) (a _), tsum_mul_left]

theorem decode_encode {f : Double E → ℂ} (s : Square f) {g : E × ℝ → ℂ}
    (eq : ∀ x t, t ∈ Ioc (0:ℝ) 1 → g (x,t) = encode f (x,t)) (x : E) {t u : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) (hu : u ∈ Ioc (0:ℝ) 1) :
    decode g ((x,t),u) = f ((x,t),u) := by
  rw [decode, read_signal s.rapid eq, s.invert x ht hu]

end Submersion.Fiber
