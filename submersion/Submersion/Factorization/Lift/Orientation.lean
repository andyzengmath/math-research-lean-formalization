module

public import Submersion.Factorization.RankOne

/-!
# Orienting the column line on a real interval

On an overlap the inner product of two unit sections is a continuous
function with values in {−1, 1}. Anchor the sign at one point and glue on
open intervals. No behavior of this orientation at an endpoint is needed.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Lift

variable {p q : ℕ} {F : Fin p → Fin q → ℝ → ℝ} {s t : Set ℝ} {n m : Fin p → ℝ → ℝ}

/-- A smooth unit section spanning the columns of a nonzero matrix. -/
structure Chart (F : Fin p → Fin q → ℝ → ℝ) (s : Set ℝ) (n : Fin p → ℝ → ℝ) : Prop where
  isOpen : IsOpen s
  interval : s.OrdConnected
  nonzero : ∀ x ∈ s, ∃ i j, F i j x ≠ 0
  smooth : ∀ i, ContDiffOn ℝ ∞ (n i) s
  unit : ∀ x ∈ s, ∑ i, n i x ^ 2 = 1
  span : ∀ x ∈ s, ∀ i k j, n i x * F k j x = n k x * F i j x

namespace Chart

theorem neg (a : Chart F s n) : Chart F s (fun i x ↦ -n i x) where
  isOpen := a.isOpen
  interval := a.interval
  nonzero := a.nonzero
  smooth i := (a.smooth i).neg
  unit x hx := by simpa only [neg_sq] using a.unit x hx
  span x hx i k j := by simp only [neg_mul, a.span x hx i k j]

theorem cross (a : Chart F s n) (b : Chart F t m) {x : ℝ} (hx : x ∈ s ∩ t)
    (i k) : n i x * m k x = n k x * m i x := by
  obtain ⟨r, j, h⟩ := a.nonzero x hx.1
  apply mul_right_cancel₀ (mul_ne_zero h h)
  calc
    _ = (n i x * F r j x) * (m k x * F r j x) := by ring
    _ = (n k x * F r j x) * (m i x * F r j x) := by
      rw [a.span x hx.1 i r j, b.span x hx.2 k r j, a.span x hx.1 k r j, b.span x hx.2 i r j]
      ring
    _ = _ := by ring

def pairing (n m : Fin p → ℝ → ℝ) (x : ℝ) := ∑ i, n i x * m i x

theorem projection (a : Chart F s n) (b : Chart F t m) {x : ℝ} (hx : x ∈ s ∩ t)
    (i) : pairing n m x * m i x = n i x := by
  calc
    _ = ∑ k, n i x * m k x ^ 2 := by
      rw [pairing, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_right_comm, ← a.cross b hx i k]
      ring
    _ = _ := by rw [← Finset.mul_sum, b.unit x hx.2, mul_one]

theorem sign (a : Chart F s n) (b : Chart F t m) {x : ℝ} (hx : x ∈ s ∩ t) :
    pairing n m x = 1 ∨ pairing n m x = -1 := by
  have h : pairing n m x ^ 2 = 1 := by
    calc
      _ = ∑ k, n k x ^ 2 := by
        rw [sq]
        conv_lhs => rhs; unfold pairing
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_left_comm, a.projection b hx k, sq]
      _ = _ := a.unit x hx.1
  exact sq_eq_one_iff.mp h

theorem agree (a : Chart F s n) (b : Chart F t m) {x : ℝ} (hx : x ∈ s ∩ t)
    (h : pairing n m x = 1) : ∀ y ∈ s ∩ t, ∀ i, m i y = n i y := by
  have c : ContinuousOn (pairing n m) (s ∩ t) := by
    apply continuousOn_finsetSum
    exact fun i _ ↦ ((a.smooth i).continuousOn.mono inter_subset_left).mul
      ((b.smooth i).continuousOn.mono inter_subset_right)
  intro y hy i
  rcases a.sign b hy with e | e
  · simpa only [e, one_mul] using a.projection b hy i
  obtain ⟨z, hz, eq⟩ := (a.interval.inter b.interval).isPreconnected.intermediate_value
    hy hx c (show (0 : ℝ) ∈ Icc (pairing n m y) (pairing n m x) by rw [e, h]; norm_num)
  rcases a.sign b hz with p | p <;> linarith

theorem align (a : Chart F s n) (b : Chart F t m) {x : ℝ} (hx : x ∈ s ∩ t) :
    ∃ v, Chart F t v ∧ ∀ y ∈ s ∩ t, ∀ i, v i y = n i y := by
  rcases a.sign b hx with h | h
  · exact ⟨m, b, a.agree b hx h⟩
  refine ⟨_, b.neg, a.agree b.neg hx ?_⟩
  simp only [pairing, mul_neg, Finset.sum_neg_distrib] at h ⊢
  linarith

theorem glue (a : Chart F s n) (b : Chart F t m) {x : ℝ} (hx : x ∈ s ∩ t) :
    ∃ v, Chart F (s ∪ t) v := by
  classical
  obtain ⟨w, c, e⟩ := a.align b hx
  let v (i : Fin p) (y : ℝ) := if y ∈ s then n i y else w i y
  have es (i) : EqOn (v i) (n i) s := fun _ hy ↦ ite_eq_left hy
  have et (i) : EqOn (v i) (w i) t := by
    intro y hy
    by_cases hs : y ∈ s
    · exact (es i hs).trans (e y ⟨hs, hy⟩ i).symm
    · exact ite_eq_right hs
  refine ⟨v, a.isOpen.union b.isOpen,
    (a.interval.isPreconnected.union x hx.1 hx.2 b.interval.isPreconnected).ordConnected,
    fun y hy ↦ hy.elim (a.nonzero y) (b.nonzero y), ?_, ?_, ?_⟩
  · intro i y hy
    rcases hy with h | h
    · exact (((a.smooth i).congr (es i)).contDiffAt
        (a.isOpen.mem_nhds h)).contDiffWithinAt
    · exact (((c.smooth i).congr (et i)).contDiffAt
        (b.isOpen.mem_nhds h)).contDiffWithinAt
  · intro y hy
    rcases hy with h | h
    · simp only [fun i ↦ es i h, a.unit y h]
    · simp only [fun i ↦ et i h, c.unit y h]
  · intro y hy i k j
    rcases hy with h | h
    · rw [es i h, es k h, a.span y h]
    · rw [et i h, et k h, c.span y h]

theorem unique (a : Chart F s n) (b : Chart F t m) {x : ℝ} (hx : x ∈ s ∩ t)
    (h : ∀ i, n i x = m i x) : ∀ y ∈ s ∩ t, ∀ i, m i y = n i y := by
  apply a.agree b hx
  simp only [pairing, h, ← sq, b.unit x hx.2]

/-- Local smooth unit sections extend to a single section on an interval. -/
theorem global (o : IsOpen s) (c : s.OrdConnected) (ne : s.Nonempty)
    (loc : ∀ x ∈ s, ∃ u n, x ∈ u ∧ Chart F u n) :
    ∃ v, Chart F s v := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨u, n, hu, a⟩ := loc x hx
  let P (y z : ℝ) := ∃ u n, y ∈ u ∧ z ∈ u ∧ Chart F u n
  have localP (y) (hy : y ∈ s) : ∀ᶠ z in 𝓝[s] y, P y z := by
    obtain ⟨v, m, hv, b⟩ := loc y hy
    filter_upwards [mem_nhdsWithin_of_mem_nhds (b.isOpen.mem_nhds hv)] with z hz
    exact ⟨v, m, hv, hz, b⟩
  have transP (y z w) (_ : y ∈ s) (_ : z ∈ s) (_ : w ∈ s) : P y z → P z w → P y w := by
    rintro ⟨v, m, hv, hz, b⟩ ⟨t, k, ht, hw, d⟩
    obtain ⟨r, hr⟩ := b.glue d (x := z) ⟨hz, ht⟩
    exact ⟨v ∪ t, r, Or.inl hv, Or.inr hw, hr⟩
  have symmP (y z) (_ : y ∈ s) (_ : z ∈ s) : P y z → P z y := by
    rintro ⟨v, m, hv, hz, b⟩
    exact ⟨v, m, hz, hv, b⟩
  have anchored (y) (hy : y ∈ s) :
      ∃ t m, x ∈ t ∧ y ∈ t ∧ Chart F t m ∧ ∀ i, m i x = n i x := by
    obtain ⟨t, m, ht, hty, b⟩ := c.isPreconnected.induction₂ P localP transP symmP hx hy
    obtain ⟨k, d, e⟩ := a.align b (x := x) ⟨hu, ht⟩
    exact ⟨t, k, ht, hty, d, e x ⟨hu, ht⟩⟩
  choose! t m ht hy b e using anchored
  let v (i : Fin p) (y : ℝ) := m y i y
  refine ⟨v, o, c, fun y h ↦ (b y h).nonzero y (hy y h), ?_,
    fun y h ↦ (b y h).unit y (hy y h), fun y h ↦ (b y h).span y (hy y h)⟩
  intro i y h
  apply ContDiffAt.contDiffWithinAt
  apply ((b y h).smooth i |>.contDiffAt ((b y h).isOpen.mem_nhds (hy y h))).congr_of_eventuallyEq
  filter_upwards [o.mem_nhds h, (b y h).isOpen.mem_nhds (hy y h)] with z hz hzy
  exact (b y h).unique (b z hz) (x := x) ⟨ht y h, ht z hz⟩
    (fun k ↦ (e y h k).trans (e z hz k).symm) z ⟨hzy, hy z hz⟩ i

end Chart

end Submersion.Factorization.Lift
