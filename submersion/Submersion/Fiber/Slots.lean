module

public import Submersion.Fiber.Fold
public import Submersion.Smooth
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A sequence of complex signals in one real variable

Reserve disjoint translated intervals for the two real coordinates
of each signal. The intervals escape to infinity, so arbitrary
growth with the tile number is allowed.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Fiber

open Metric

abbrev Slot := Bool × ℕ
abbrev Signals (E : Type) := ℕ → E × ℝ → ℂ

def location (j : Slot) : ℝ := 8 * (Equiv.boolProdNatEquivNat j : ℝ)
def cutoff (j : Slot) : ContDiffBump (location j) := ⟨1,2,one_pos,one_lt_two⟩

def part : Bool → ℂ →L[ℝ] ℝ
  | false => Complex.reCLM
  | true => Complex.imCLM

theorem slot_distance {i j : Slot} (h : i ≠ j) : 8 ≤ dist (location i) (location j) := by
  let p := Equiv.boolProdNatEquivNat
  have ne : p i ≠ p j := fun e ↦ h (p.injective e)
  rw [Real.dist_eq]
  change 8 ≤ |8 * (p i:ℝ) - 8 * (p j:ℝ)|
  rcases lt_or_gt_of_ne ne with l | l
  · have b : (p i:ℝ)+1 ≤ p j := by exact_mod_cast Nat.succ_le_of_lt l
    linarith [neg_le_abs (8 * (p i:ℝ) - 8 * (p j:ℝ))]
  have b : (p j:ℝ)+1 ≤ p i := by exact_mod_cast Nat.succ_le_of_lt l
  linarith [le_abs_self (8 * (p i:ℝ) - 8 * (p j:ℝ))]

variable {E : Type}

def emit (g : Signals E) (i : Slot) (z : E × ℝ) :=
  cutoff i z.2 * part i.1 (g i.2 (z.1,z.2 - location i + 1))

def send (g : Signals E) (z : E × ℝ) := ∑' i, emit g i z

theorem near (g : Signals E) {i : Slot} {z : E × ℝ} (h : dist z.2 (location i) < 3) :
    send g z = emit g i z := by
  refine tsum_eq_single i fun j hj ↦ mul_eq_zero_of_left ((cutoff j).zero_of_le_dist ?_) _
  change 2 ≤ dist z.2 (location j)
  linarith [(slot_distance hj).trans (dist_triangle_left _ _ z.2)]

theorem far (g : Signals E) {z : E × ℝ} (h : ∀ i, 2 ≤ dist z.2 (location i)) :
    send g z = 0 := by
  simp only [send, emit, fun i ↦ (cutoff i).zero_of_le_dist (h i), zero_mul, tsum_zero]

theorem send_add (g h : Signals E) (z : E × ℝ) :
    send (g+h) z = send g z + send h z := by
  by_cases hit : ∃ i, dist z.2 (location i) < 3
  · obtain ⟨i,hi⟩ := hit
    simp only [near _ (z := z) hi, emit, Pi.add_apply, map_add, mul_add]
  have miss (i) : 2 ≤ dist z.2 (location i) :=
    le_trans (by norm_num) (le_of_not_gt (not_exists.mp hit i))
  simp only [far _ (z := z) miss, add_zero]

theorem send_scale (a : E → ℝ) (g : Signals E) (z : E × ℝ) :
    send (fun n t ↦ (a t.1:ℂ) * g n t) z = a z.1 * send g z := by
  by_cases hit : ∃ i, dist z.2 (location i) < 3
  · obtain ⟨i,hi⟩ := hit
    rw [near _ hi, near g hi]
    simp only [emit, ← Complex.real_smul, map_smul, smul_eq_mul]
    ring
  have miss (i) : 2 ≤ dist z.2 (location i) :=
    le_trans (by norm_num) (le_of_not_gt (not_exists.mp hit i))
  simp only [far _ (z := z) miss, mul_zero]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_emit {g : Signals E} (s : ∀ n, ContDiff ℝ ∞ (g n)) (i : Slot) :
    ContDiff ℝ ∞ (emit g i) := by
  have c : ContDiff ℝ ∞ (fun z : E × ℝ ↦ (z.1,z.2 - location i + 1)) := by fun_prop
  exact ((cutoff i).contDiff.comp contDiff_snd).mul
    ((part i.1).contDiff.comp ((s i.2).comp c))

theorem smooth_send {g : Signals E} (s : ∀ n, ContDiff ℝ ∞ (g n)) : ContDiff ℝ ∞ (send g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hit : ∃ i, dist z.2 (location i) < 3
  · obtain ⟨i,hi⟩ := hit
    apply (smooth_emit s i).contDiffAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.eventually_mem
      (show z.2 ∈ ball (location i) 3 from hi))] with x hx
    exact near g hx
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually (ball_mem_nhds z.2 one_pos)] with y hy
  refine far g (fun i ↦ ?_)
  have b : 3 ≤ dist z.2 (location i) := le_of_not_gt (not_exists.mp hit i)
  have t : dist y.2 z.2 < 1 := hy
  linarith [dist_triangle_left z.2 (location i) y.2]

end Submersion.Fiber
