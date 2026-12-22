module

public import Submersion.Interval.Rational.Linear
public import Submersion.Interval.Rational.Quadratic

/-!
# Iterating the linear and quadratic reductions

At each degree the two derivative orders are chosen before any bounds.
The factors have width p on the full preparation box. Only the final
restriction uses the smaller box in the statement of RationalBlocks.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local.Rational

variable {p d k m n s : ℕ} {a B K J F : ℝ}

theorem scalar_bound (ha : a ∈ Ioo (0:ℝ) (1/4)) (k n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h, Split a k h → Bound (box (2*a)) n h K := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨1, zero_le_one, ?_⟩
      intro h p
      cases p with
      | one => exact constant_bound _ (by simp)
    | succ k =>
      obtain ⟨A, a₀, l⟩ := ih k (Nat.lt_succ_self k)
      obtain ⟨B, _, q⟩ := ih k.pred (Nat.lt_succ_of_le (Nat.pred_le _))
      refine ⟨max (2^n*2*A) (2^n*quadCost n*B), (by positivity), ?_⟩
      intro h p
      cases p with
      | linear z hz tail =>
        exact ((linear_bound ha hz n).smul (l _ tail)).weaken (le_max_left _ _)
      | quadratic z b hz hb tail =>
        exact ((quad_bound ha hz hb n).smul (q _ tail)).weaken (le_max_right _ _)

/-- A solver at fixed input order s and bound B, with no polynomial
restriction on the three nonscalar blocks. -/
def Solver (a : ℝ) (d p k m s : ℕ) (B K : ℝ) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (h : ℝ → ℝ) (Z : ℝ → Mat d p) (Y : ℝ → Rows H p) (W : ℝ → Rows H d),
    Split a k h → Bound (box (2*a)) s Z B → Bound (box (2*a)) s Y B →
    Bound (box (2*a)) s W B →
    (∀ t ∈ box (2*a), Compatible (h t) (Z t) (Y t) (W t)) →
    Solved (box (2*a)) m K h Z Y W

theorem reinsert {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {q h : ℝ → ℝ} {Z U : ℝ → Mat d p}
    {Y R : ℝ → Rows H p} {W : ℝ → Rows H d} {D E : ℝ → Mat p p}
    (sq : Split a n q) (tail : Split a k h) (bh : Bound (box (2*a)) s h F)
    (bz : Bound (box (2*a)) s Z B) (by' : Bound (box (2*a)) s Y B)
    (bw : Bound (box (2*a)) s W B)
    (com : ∀ t ∈ box (2*a), Compatible (q t*h t) (Z t) (Y t) (W t))
    (ex : Extraction (box (2*a)) s K q Z Y D E U R) (le : m ≤ s)
    (next : Solver a d p k m s (max B K) J) :
    Solved (box (2*a)) m (restoreCost p m K J) (fun t ↦ q t*h t) Z Y W := by
  have red := ex.reduce isOpen_Ioo sq bh bz by' bw com
  exact ex.restore le red (next H h U R W tail (ex.left.weaken (le_max_right _ _))
    (ex.right.weaken (le_max_right _ _)) (bw.weaken (le_max_left _ _))
    (fun t ht ↦ (red t ht).compatible))

theorem induction_step (choice : MatrixChoice d p) (ha : a ∈ Ioo (0:ℝ) (1/4)) (m k : ℕ) :
    ∃ s : ℕ, m ≤ s ∧ ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ, 0 ≤ K ∧ Solver a d p k m s B K := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨m, le_rfl, fun B _ ↦ ⟨max 1 B, zero_le_one.trans (le_max_left _ _), ?_⟩⟩
      intro H _ _ _ h Z Y W split bz by' _ com
      cases split with
      | one => exact solved_one bz by' com
    | succ k =>
      obtain ⟨r, mr, step⟩ := ih k (Nat.lt_succ_self k)
      obtain ⟨l, ml, step'⟩ := ih k.pred (Nat.lt_succ_of_le (Nat.pred_le _))
      let s := max (r+1) (quadOrder l)
      have rs : r+1 ≤ s := le_max_left _ _
      have ls : quadOrder l ≤ s := le_max_right _ _
      have ll : l ≤ s := le_trans (by unfold quadOrder; omega) ls
      refine ⟨s, by omega, ?_⟩
      intro B b
      obtain ⟨_, _, sc⟩ := scalar_bound ha k r
      obtain ⟨J, j, realNext⟩ := step (max B (linearCost p r B)) (b.trans (le_max_left _ _))
      obtain ⟨G, g, sc'⟩ := scalar_bound ha k.pred (quadOrder l)
      let A := max B (2^quadOrder l * G * B)
      have ba : B ≤ A := le_max_left _ _
      obtain ⟨C, _, extract⟩ := extract_quadratic choice ha l (b.trans ba)
      obtain ⟨K, _, quadNext⟩ := step' (max B C) (b.trans (le_max_left _ _))
      let L := restoreCost p m (linearCost p r B) J
      let Q := restoreCost p m C K
      have jl : J ≤ L := le_max_left _ _
      refine ⟨max L Q, (j.trans jl).trans (le_max_left _ _), ?_⟩
      intro H _ _ _ h Z Y W split bz by' bw com
      cases split with
      | @linear k' h z hz tail =>
        have center : z ∈ box (2*a) := box_mono (by linarith [ha.1]) hz
        have zero : Compatible 0 (Z z) (Y z) (W z) := by simpa using com z center
        obtain ⟨D, E, U, R, ex⟩ := extract_linear ha hz (bz.lower rs) (by'.lower rs) zero
        have sq : Split a 1 (fun t ↦ t-z) := by
          simpa only [mul_one] using Split.linear z hz (Split.one (a := a))
        have le : r ≤ s := by omega
        exact (reinsert sq tail (sc _ tail) (bz.lower le) (by'.lower le)
          (bw.lower le) com ex mr realNext).weaken (le_max_left _ _)
      | @quadratic k' h z u hz hu tail =>
        have bh := sc' _ tail
        have bt := (bh.smul (bw.lower ls)).weaken (show 2^quadOrder l * G * B ≤ A from
          le_max_right _ _)
        obtain ⟨D, E, U, R, ex⟩ := extract H z hz u hu Z Y _
          ((bz.lower ls).weaken ba) ((by'.lower ls).weaken ba) bt
          (fun t ht ↦ by rw [← equation (com t ht), smul_smul]; rfl)
        have sq : Split a 2 (quad z u) := by
          change Split a (0+2) (fun t ↦ (t-z)^2+u^2)
          simpa only [mul_one] using Split.quadratic z u hz hu (Split.one (a := a))
        exact (reinsert sq tail (bh.lower (by unfold quadOrder; omega))
          (bz.lower ll) (by'.lower ll) (bw.lower ll) com ex ml quadNext).weaken (le_max_right _ _)

theorem finite_blocks (choice : MatrixChoice d p) : FiniteBlocks d p := by
  intro k m a ha
  obtain ⟨s, _, step⟩ := induction_step choice ha m k
  refine ⟨s, fun B p ↦ ?_⟩
  obtain ⟨K, pos, solve⟩ := step B p
  refine ⟨K, pos, ?_⟩
  intro H _ _ _ _ h Z Y W split _ _ _ bz by' bw e
  exact (solve H h Z Y W split bz by' bw e).restrict (box_mono (by linarith [ha.1]))

theorem rational_of_choice (choice : MatrixChoice d p) : RationalBlocks d p :=
  compress (finite_blocks choice)

end Submersion.Interval.Local.Rational
