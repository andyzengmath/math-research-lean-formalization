module

public import Submersion.Interval.Local.Value
public import Submersion.Interval.Local.Rank

/-!
# A uniform lower bound at the first nonzero jet

Remove a common linear factor one order at a time. In the reconstruction
the scalar goes into the left factor, so the image condition also holds
at the root. The derivative order of the first nonzero jet may vary.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

variable {d n m r : ℕ} {a b K B : ℝ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {X Y : ℝ → Rows H d}

def Leading (X : ℝ → Rows H d) (D : ℕ) (c : ℝ) : Prop :=
  ∃ k ≤ D, (∀ j < k, iteratedDeriv j X 0 = 0) ∧ c ≤ hsNorm (iteratedDeriv k X 0)

def LeadingCase (d r n : ℕ) : Prop :=
  ∀ m D : ℕ, ∀ c : ℝ, 0 < c →
    ∃ s : ℕ, ∃ a ∈ Ioo (0:ℝ) 1, ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (X : ℝ → Rows H d), Bound (box 1) s X 1 →
      (∀ t ∈ box 1, rowRank (X t) ≤ r) → Leading X D c → Factors X n m a K

theorem Factors.restrict (h : Factors X n m a K) (sub : b ≤ a) (le : K ≤ B) :
    Factors X n m b B := by
  obtain ⟨C, L, fr, u, v⟩ := h
  have inc := box_mono sub
  exact ⟨C, L, ⟨fr.left.mono inc, fr.right.mono inc,
    fun t ht ↦ fr.product t (inc ht), fun t ht ↦ fr.image t (inc ht)⟩,
    (u.restrict inc).weaken le, (v.restrict inc).weaken le⟩

theorem identity_bound (h : a ≤ 1) (m : ℕ) : Bound (box a) m id 1 := by
  refine ⟨fun _ _ ↦ contDiffAt_id, zero_le_one, ?_⟩
  intro t ht j _
  rw [iteratedDeriv_id]
  split
  · rw [Real.norm_eq_abs]
    exact (abs_lt.mpr ht).le.trans h
  · split <;> simp

theorem Factors.restore (h : Factors Y n m a K) (le : a ≤ 1)
    (eq : ∀ x ∈ box a, X x = x • Y x) :
    Factors X n m a (max (2^m * 1 * K) K) := by
  obtain ⟨C, L, fr, u, v⟩ := h
  have left := (identity_bound le m).smul u
  refine ⟨_, L, ⟨left.on, fr.right, ?_, ?_⟩, left.weaken (le_max_left _ _),
    v.weaken (le_max_right _ _)⟩
  · intro t ht w i
    rw [eq t ht]
    change t * Y t i w = ∑ j, (t * C t i j) * L t j w
    simp only [fr.product t ht, Finset.mul_sum, mul_assoc]
  · intro t ht j
    obtain ⟨u', hu⟩ := fr.image t ht j
    refine ⟨u', fun i ↦ ?_⟩
    rw [eq t ht]
    change t * C t i j = t * Y t i u'
    rw [hu]

private theorem next_jet [CompleteSpace H] {D k s : ℕ} {c : ℝ} (p : 0 < c)
    (b : Bound (box 1) s X 1) (ks : k+1 ≤ s) (kd : k ≤ D)
    (zero : ∀ j < k+1, iteratedDeriv j X 0 = 0) (det : c ≤ hsNorm (iteratedDeriv (k+1) X 0)) :
    Leading (divided 0 X) D (c/(D+1:ℝ)) := by
  have mem : (0:ℝ) ∈ box 1 := by norm_num [box]
  refine ⟨k, kd, fun j hj ↦ ?_, ?_⟩
  · rw [divided_at b mem j (by omega), zero (j+1) (by omega), smul_zero]
  · rw [divided_at b mem k ks, Assembly.hs_scale, Real.norm_of_nonneg (by positivity),
      ← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_left p.le (by positivity) (by exact_mod_cast Nat.succ_le_succ kd)
      ).trans (div_le_div_of_nonneg_right det (by positivity))

theorem leading_case (val : ValueCase d r n) : LeadingCase d r n := by
  intro m D
  induction D with
  | zero =>
    intro c p
    obtain ⟨s, a, ha, K, pk, use⟩ := val m _ p
    refine ⟨s, a, ha, K, pk, ?_⟩
    intro H _ _ _ X b rk h
    obtain ⟨k, l, _, det⟩ := h
    exact use H X b rk (by simpa [show k = 0 by omega] using det)
  | succ D ih =>
    intro c p
    obtain ⟨s, a, ha, K, pk, direct⟩ := val m _ p
    obtain ⟨j, b, hb, L, pl, lower⟩ := ih (c/(D+1:ℝ)) (by positivity)
    have pos : min a b ∈ Ioo (0:ℝ) 1 :=
      ⟨lt_min ha.1 hb.1, (min_le_left _ _).trans_lt ha.2⟩
    refine ⟨max s (max j D + 1), min a b, pos, max K (max (2^m*1*L) L),
      pk.trans (le_max_left _ _), ?_⟩
    intro H _ _ _ X reg rk h
    obtain ⟨k, l, zero, det⟩ := h
    cases k with
    | zero =>
      exact (direct H X (reg.lower (by omega)) rk (by simpa using det)).restrict
        (min_le_left _ _) (le_max_left _ _)
    | succ k =>
      have mem : (0:ℝ) ∈ box 1 := by norm_num [box]
      have z : X 0 = 0 := by simpa using zero 0 (by omega)
      have next := next_jet (D := D) p reg (by omega : k+1 ≤ _) (by omega) zero det
      have F := lower H (divided 0 X) ((reg.lower (by omega : j+1 ≤ _)).divided_bound mem)
        (divided_rank reg.on mem z rk) next
      have eq (x) (hx : x ∈ box b) : X x = x • divided 0 X x := by
        simpa [z] using sub_eq_smul reg.on mem (box_mono hb.2.le hx)
      exact (F.restore hb.2.le eq).restrict (min_le_right _ _) (le_max_right _ _)

/-- Any first nonzero derivative up to D may be used, including the value. -/
theorem leading_finite_type (hyp : SmoothImageFactors d r) :
    LeadingCase (d+1) (r+1) (1 + width r) :=
  leading_case (value_case hyp)

end Submersion.Interval.Local
