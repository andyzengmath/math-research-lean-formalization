import Hopf.CoeffBend
import Hopf.CoeffLine
import Hopf.CoeffPathRate

/-!
# Lowered shape entries of the two modes
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

open Surface

variable {z : Anchor}

/-- Differentiate the mixed covector in the angular direction i. -/
def bendRate (c : ℝ) (i j n : Param) : ℝ :=
  i.2 * ((2*c-1)*nWeight (-c)^2*j.1*n.2/6 - (1+2*c)*nWeight c^2*j.2*n.1/2)

theorem weight_pos {c : ℝ} (h : |c| ≤ 1) : 0 < 2+c := by
  linarith [(abs_le.mp h).1]

private theorem signed_weight {C S : ℝ → ℝ} (i : Param)
    (hc : HasDerivAt C (2*S 0*i.2) 0) (hs : HasDerivAt S (-2*C 0*i.2) 0)
    (h : |C 0| ≤ 1) (he : C 0^2 + S 0^2 = 1) :
    HasDerivAt (fun t ↦ S t * nWeight (C t))
      (-2*(1+2*C 0)*nWeight (C 0)^2*i.2) 0 := by
  have hn := (weight_pos h).ne'
  have hd := hs.fun_mul ((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_div (hc.const_add 2) hn)
  apply hd.congr_deriv
  dsimp only [nWeight]
  field_simp
  linear_combination -2 * i.2 * he

private theorem single_rate {C S : ℝ → ℝ} (i j n : Param)
    (hc : HasDerivAt C (2*S 0*i.2) 0) (hs : HasDerivAt S (-2*C 0*i.2) 0)
    (h : |C 0| ≤ 1) (he : C 0^2 + S 0^2 = 1) :
    HasDerivAt (fun t ↦ bendEntry (C t) (S t) j n) (bendRate (C 0) i j n) 0 := by
  have hm := signed_weight i hc hs h he
  have hp := signed_weight (C := fun t ↦ -C t) (S := fun t ↦ -S t) i
    (by simpa [Pi.neg_def] using hc.neg) (by simpa [Pi.neg_def] using hs.neg)
    (by simpa using h) (by simpa using he)
  have hd := (hp.mul_const (j.1*n.2/12)).fun_add (hm.mul_const (j.2*n.1/4))
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)
  · dsimp only [bendRate,neg_neg]
    ring
  · dsimp only [bendEntry]
    ring

private theorem single_shape {c : ℝ} (hc : |c| ≤ 1) (s : ℝ) (i j n : Param) :
    (bendRate c i j n + bendRate c j i n - bendHeight c s n i j)/2 =
      shapeEntry c s i j n := by
  have he : nWeight c = (2+c)*nWeight c^2 := by
    have h := (weight_pos hc).ne'
    unfold nWeight
    field_simp
  have hw : (- (1+2*c)*nWeight c^2/2 + (1-c)*nWeight c/4) = shapeV c := by
    conv_lhs => rhs; lhs; rhs; rw [he]
    unfold shapeV
    ring
  rw [shapeEntry,← hw]
  simp only [bendRate,bendHeight,shapeU,shapeUV]
  ring

def mixedRate (c a b : ℝ) (i j n : Param) : ℝ :=
  a * bendRate c i j n + b * bendRate (-c) i j n.swap

theorem shape_from_rates {c : ℝ} (hc : |c| ≤ 1) (s a b : ℝ) (i j n : Param) :
    (mixedRate c a b i j n + mixedRate c a b j i n -
      heightEntry c s a b n i j)/2 = shapePair c s a b i j n := by
  rw [shapePair,← single_shape hc,← single_shape (by simpa using hc : |-c| ≤ 1)]
  unfold mixedRate heightEntry
  ring

theorem mixed_derivative (hz : z ∈ anchors) (a b : ℝ) (i j n : Param) :
    HasDerivAt (fun t ↦ mixedEntry (cAxis (angleLine z i t)) (sAxis (angleLine z i t))
      a b j n) (mixedRate (cAxis z) a b i j n) 0 := by
  let C (t : ℝ) := cAxis (angleLine z i t)
  let S (t : ℝ) := sAxis (angleLine z i t)
  obtain ⟨hc,hs⟩ := line_rates hz i
  have x := single_rate (C := C) (S := S) i j n (by simpa [S] using hc)
    (by simpa [C] using hs) (by simpa [C] using cAxis_abs hz)
    (by simpa [C,S] using sAxis_sq hz)
  have y := single_rate (C := fun t ↦ -C t) (S := fun t ↦ -S t) i j n.swap
    (by simpa [S,C,Pi.neg_def] using hc.neg) (by simpa [S,C,Pi.neg_def] using hs.neg)
    (by simpa [C] using cAxis_abs hz) (by simpa [C,S] using sAxis_sq hz)
  simpa only [C,S,angleLine_zero,mixedEntry,mixedRate] using (x.const_mul a).fun_add (y.const_mul b)

end Hopf.Ambient.Reduction.Auxiliary
