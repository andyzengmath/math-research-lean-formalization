module

public import Submersion.Interval.Assembly.Norms

/-!
# From separate finite-order factors to one smooth image frame

Take the spare power from the finite order m+k+1. A nonzero value of
the outer pair supplies a common scale for all choices of the radii.
This chooses the factors before any upper bound on the input is given.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Submersion.Interval.Assembly

open Factorization

variable {d r n m : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {X : ℝ → Rows H d}

theorem outer_estimate {F : ℝ → Pair H d n} (h : Member X (m+1) F)
    {C M : ℝ} (p : 0 ≤ C) (cut : ∀ x, ∀ j ≤ m+1, ‖iteratedDeriv j (⇑guardBump) x‖ ≤ C)
    (bd : JetBound norm F middle (m+1) M) :
    ∀ j ≤ m, ∀ t, ‖iteratedDeriv j (masked F) t‖ ≤ 2^(m+1) * C * M := by
  intro j hj t
  by_cases ht : t ∈ middle
  · exact mask_bound h.finite ht (by omega) p bd.1 (cut _) (bd.2 t ht)
  · rw [(mask_off F ht).iteratedDeriv_eq]
    simp only [iteratedDeriv_const, ite_self, norm_zero]
    have := bd.1
    positivity

theorem nonzero_outer {F : ℝ → Pair H d n} (h : Member X m F)
    (nonzero : ¬ ∀ t ∈ factorDomain, X t = 0) :
    ∃ x, 0 < ‖masked F x‖ := by
  push Not at nonzero
  obtain ⟨x, hx, hn⟩ := nonzero
  refine ⟨x, norm_pos_iff.mpr ?_⟩
  rw [mask_eq F hx]
  intro z
  apply hn
  funext i
  apply ContinuousLinearMap.ext
  intro v
  rw [(h.valid x (final_sub hx)).product, z]
  simp [applyPair]

theorem frame_of_pair {Z : ℝ → Pair H d n} (s : ContDiff ℝ ∞ Z)
    (rep : ∀ x ∈ factorDomain, Represents (X x) (Z x)) :
    ImageFrame factorDomain X (fun x ↦ (Z x).1) (fun x ↦ (Z x).2) :=
  ⟨s.fst.contDiffOn, s.snd.contDiffOn, fun x hx ↦ (rep x hx).product,
    fun x hx ↦ (rep x hx).image⟩

/-- The prescribed derivative order m uses only the input loss for order
m+1. All other input derivatives can affect the radii but not the constant. -/
theorem upgrade (hw : width r = n+n) (finite : FiniteOrders d r n) :
    SmoothImageFactors d r := by
  intro m
  choose s K pk families using fun k : ℕ ↦ finite (m+k+1)
  obtain ⟨A, pa, cut⟩ := uniform_cutoff m
  obtain ⟨C, pc, bump⟩ := mask_constant (m+1)
  let T := 2^(m+1) * C * K 0
  let L := 2 * lowConstant m A
  have pt : 0 ≤ T := mul_nonneg (by positivity) (pk 0)
  have pl : 0 ≤ L := by unfold L lowConstant; positivity
  have cost : 0 ≤ conversion d (n+n) := by unfold conversion; positivity
  refine ⟨s 0, conversion d (n+n) * (L*T), by positivity, ?_⟩
  intro H _ _ _ X sx rank
  rw [hw]
  by_cases z : ∀ t ∈ factorDomain, X t = 0
  · let Z : ℝ → Pair H d (n+n) := fun _ ↦ 0
    have smooth : ContDiff ℝ ∞ Z := contDiff_const
    have valid (x) (hx : x ∈ factorDomain) : Represents (X x) (Z x) := by
      rw [z x hx]
      exact represents_zero
    refine ⟨_, _, frame_of_pair smooth valid, fun x _ _ ↦ split_flat smooth ?_, ?_⟩
    · intro j
      simp [Z]
    · intro B _
      refine ⟨0, 0, ⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩, ?_⟩
      · intro x _ j _
        simp [Z, frobenius]
      · intro x _ j _
        simp [Z, hsNorm]
      · rw [add_zero]
        positivity
  choose F member bound using fun k ↦ families k H X sx rank
  let G k := masked (F k)
  let D := gaps sx
  have controlled (k) : Controlled D (m+k+1) (G k) := (member k).controlled sx
  obtain ⟨x₀, pos⟩ := nonzero_outer (member 0) z
  obtain ⟨R, fit⟩ := select_radii controlled pos
  let U := bank D R G
  have smooth (p) : ContDiff ℝ ∞ (U p) := (bank_series controlled fit pos.le p).1
  have valid (x) (hx : x ∈ factorDomain) : Represents (X x) (join U x) := by
    refine represents_banks (F := G) D R x ?_ (gaps_zero sx hx)
    intro k
    unfold G
    rw [mask_eq _ hx]
    exact (member k).valid x (final_sub hx)
  refine ⟨_, _, frame_of_pair (join_smooth smooth) valid, ?_, ?_⟩
  · intro x _ flat
    have hz : x ∈ D.zeros := fun h ↦ h.2 flat
    exact split_flat (join_smooth smooth)
      (join_flat smooth fun p ↦ bank_flat controlled fit pos.le p hz)
  · intro B hb
    have low : ∀ j ≤ m, ∀ t, ‖iteratedDeriv j (G 0) t‖ ≤ T * √B := by
      unfold T
      rw [mul_assoc _ (K 0) _]
      exact outer_estimate (member 0) pc bump (bound 0 B hb)
    have le : ‖G 0 x₀‖ ≤ T * √B := by simpa using low 0 (Nat.zero_le _) x₀
    have bj := bank_bound cut pa controlled fit pos.le le low
    have normBound := join_bound smooth (show 0 ≤ L * (T * √B) by positivity) bj
    obtain ⟨a, b, ha, hb, ab⟩ := split_bounds (join_smooth smooth) normBound
    refine ⟨a, b, ha, hb, ?_⟩
    simpa only [mul_assoc] using ab

theorem positive_rank (finite : FiniteOrders d (r+1) (3 * (1 + width r))) :
    SmoothImageFactors d (r+1) :=
  upgrade (by rw [width]; omega) finite

end Submersion.Interval.Assembly
