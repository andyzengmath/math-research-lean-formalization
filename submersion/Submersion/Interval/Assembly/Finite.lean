module

public import Submersion.Interval.Assembly.Banks
public import Submersion.Factorization.Rapid
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The finite-order family premise and the artificial endpoints

A fixed smooth cutoff leaves the final interval intact and kills a
neighborhood of each artificial endpoint. A derivative estimate on the
intermediate compact interval then controls the masked function on the line.
-/

@[expose] public section

noncomputable section

open Set Filter Function Topology Metric
open scoped ContDiff

namespace Submersion.Interval.Assembly

open Factorization

def large : Set ℝ := Ioo (-3/2) (3/2)
def middle : Set ℝ := Icc (-11/8) (11/8)

variable {d n r j : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- One pair of the finite-order family at the end of the finite-type assembly. -/
structure Member (X : ℝ → Rows H d) (j : ℕ) (F : ℝ → Pair H d n) : Prop where
  finite : ContDiffOn ℝ j F large
  smooth : ∀ t ∈ large, ¬ FlatAt X t → ContDiffAt ℝ ∞ F t
  vanish : ∀ t ∈ large, FlatAt X t → ∀ k ≤ j, iteratedDeriv k F t = 0
  valid : ∀ t ∈ large, Represents (X t) (F t)

/-- The finite-order family assertion of the interval paper, §3.5.
The width is fixed before j. The control uses the maximum product norm. -/
def FiniteOrders (d r n : ℕ) : Prop :=
  ∀ j : ℕ, ∃ s : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (X : ℝ → Rows H d), ContDiffOn ℝ ∞ X inputDomain →
      (∀ t ∈ inputDomain, rowRank (X t) ≤ r) →
      ∃ F : ℝ → Pair H d n, Member X j F ∧
        ∀ B, JetBound hsNorm X (Icc (-7/4) (7/4)) s B →
          JetBound norm F middle j (K * √B)

theorem middle_sub : middle ⊆ large := by
  exact Icc_subset_Ioo (by norm_num : (-3:ℝ)/2 < -11/8) (by norm_num : (11:ℝ)/8 < 3/2)

theorem final_sub : factorDomain ⊆ large :=
  Ioo_subset_Ioo (by norm_num : (-3:ℝ)/2 ≤ -9/8) (by norm_num : (9:ℝ)/8 ≤ 3/2)

variable {X : ℝ → Rows H d}

def gaps (s : ContDiffOn ℝ ∞ X inputDomain) : Gaps where
  zeros := {x | x ∈ large ∧ ¬ FlatAt X x}ᶜ
  closed := by
    rw [isClosed_compl_iff, isOpen_iff_mem_nhds]
    rintro t ⟨ht, hf⟩
    obtain ⟨i, hi⟩ := not_forall.mp hf
    have mem : t ∈ inputDomain :=
      Ioo_subset_Ioo (by norm_num : (-2:ℝ) ≤ -3/2) (by norm_num : (3:ℝ)/2 ≤ 2) ht
    have c := ((smooth_jet isOpen_Ioo s i).contDiffAt (isOpen_Ioo.mem_nhds mem)).continuousAt
    filter_upwards [isOpen_Ioo.mem_nhds ht, c.eventually (eventually_ne_nhds hi)] with y hy ne
    exact ⟨hy, fun flat ↦ ne (flat i)⟩
  bounded := by
    rw [compl_compl]
    exact (isCompact_Icc (a := (-3:ℝ)/2) (b := 3/2)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ h ↦ Ioo_subset_Icc_self h.1) isClosed_Icc)

theorem gaps_zero (s : ContDiffOn ℝ ∞ X inputDomain) {x : ℝ} (hx : x ∈ factorDomain)
    (hz : x ∈ (gaps s).zeros) : X x = 0 := by
  have flat : FlatAt X x := by
    by_contra no
    exact hz ⟨final_sub hx, no⟩
  simpa using flat 0

def guardBump : ContDiffBump (0 : ℝ) :=
  ⟨9/8, 5/4, by norm_num, by norm_num⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def masked (f : ℝ → V) (x : ℝ) := guardBump x • f x

theorem mask_eq (f : ℝ → V) {x : ℝ} (hx : x ∈ factorDomain) : masked f x = f x := by
  have mem : x ∈ closedBall 0 guardBump.rIn := by
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    change -9/8 < x ∧ x < 9/8 at hx
    change -(9/8) ≤ x ∧ x ≤ 9/8
    constructor <;> linarith
  rw [masked, guardBump.one_of_mem_closedBall mem, one_smul]

theorem mask_off (f : ℝ → V) {x : ℝ} (hx : x ∉ middle) :
    masked f =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  have off : x ∉ tsupport guardBump := by
    rw [guardBump.tsupport_eq, mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    intro ht
    apply hx
    change -(5/4) ≤ x ∧ x ≤ 5/4 at ht
    change -11/8 ≤ x ∧ x ≤ 11/8
    constructor <;> linarith
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp off] with t ht
  rw [masked, show guardBump t = 0 from ht, zero_smul]

theorem mask_constant (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ∀ k ≤ j, ‖iteratedDeriv k (⇑guardBump) x‖ ≤ K := by
  have bound (k : ℕ) : ∃ B, ∀ x, ‖iteratedDeriv k (⇑guardBump) x‖ ≤ B := by
    have s : ContDiff ℝ ∞ (⇑guardBump) := guardBump.contDiff
    have c := (s.continuous_iteratedFDeriv (m := k) (by simp)).norm
    obtain ⟨B, hB⟩ := c.bddAbove_range_of_hasCompactSupport
      ((guardBump.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) k).comp_left (g := norm) norm_zero)
    refine ⟨B, fun t ↦ ?_⟩
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hB (mem_range_self _)
  choose B b using bound
  refine ⟨∑ k ∈ Finset.range (j+1), |B k|, by positivity, fun x k hk ↦ ?_⟩
  exact ((b k x).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun i ↦ |B i|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_range_succ_iff.mpr hk))

theorem mask_bound {f : ℝ → V} {C B x : ℝ} {k : ℕ}
    (s : ContDiffOn ℝ j f large) (hx : x ∈ middle) (hk : k ≤ j)
    (p : 0 ≤ C) (b : 0 ≤ B) (bound : ∀ i ≤ j, ‖iteratedDeriv i (⇑guardBump) x‖ ≤ C)
    (est : ∀ i ≤ j, ‖iteratedDeriv i f x‖ ≤ B) :
    ‖iteratedDeriv k (masked f) x‖ ≤ 2^j*C*B := by
  have sf : ContDiffAt ℝ k f x :=
    (s.contDiffAt (isOpen_Ioo.mem_nhds (middle_sub hx))).of_le (by exact_mod_cast hk)
  have e := weighted_smul zero_lt_one guardBump.contDiff.contDiffAt sf
    (A := C) (B := B) (fun i hi ↦ by simpa using bound i (hi.trans hk))
    (fun i hi ↦ by simpa using est i (hi.trans hk))
  rw [one_pow, mul_one] at e
  exact e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hk) p) b)

theorem Member.controlled {F : ℝ → Pair H d n} (h : Member X j F)
    (s : ContDiffOn ℝ ∞ X inputDomain) : Controlled (gaps s) j (masked F) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ middle
    · exact guardBump.contDiff.contDiffAt.smul
        (h.finite.contDiffAt (isOpen_Ioo.mem_nhds (middle_sub hx)))
    · exact contDiffAt_const.congr_of_eventuallyEq (mask_off F hx)
  · intro x hz k hk
    by_cases hx : x ∈ middle
    · have flat : FlatAt X x := by
        by_contra no
        exact hz ⟨middle_sub hx, no⟩
      obtain ⟨C, p, bound⟩ := mask_constant j
      apply norm_le_zero_iff.mp
      simpa using mask_bound h.finite hx hk p le_rfl (bound x)
        (fun i hi ↦ by rw [h.vanish x (middle_sub hx) flat i hi, norm_zero])
    · rw [(mask_off F hx).iteratedDeriv_eq]
      simp
  · intro x hx
    have e : x ∈ large ∧ ¬ FlatAt X x := not_not.mp hx
    exact guardBump.contDiff.contDiffAt.smul (h.smooth x e.1 e.2)

end Submersion.Interval.Assembly
