module

public import GlobalResolutions.ZeroFormSlot
public import GlobalResolutions.SlotDifferential
public import GlobalResolutions.BarDifferential

@[expose] public section

/-!
# A marked time in a homogeneous word

The path derivative in each retained slot is sampled at its own time and
the common heights. The two products on either side of the differentiated
zero-form therefore depend only on the remaining times and heights.
-/

open MeasureTheory
open scoped Classical

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

section Assignments

variable {N : ℕ} {q : Fin N → ℕ}

/-- The argument receiving the marked time belongs to the marked factor. -/
def TakesOwnTime (e : Assignment q d) (i : Fin N) : Prop :=
  ∃ a : Fin (q i), e ⟨i, a⟩ = .inl i

theorem not_takesOwnTime_iff (e : Assignment q d) (i : Fin N) :
    ¬ TakesOwnTime e i ↔ ∃ j : Fin N, i ≠ j ∧ ∃ a : Fin (q j), e ⟨j, a⟩ = .inl i := by
  constructor
  · intro h
    obtain ⟨⟨j, a⟩, ha⟩ := e.surjective (.inl i)
    refine ⟨j, ?_, a, ha⟩
    rintro rfl
    exact h ⟨a, ha⟩
  · rintro ⟨j, hij, a, ha⟩ ⟨b, hb⟩
    exact hij (congrArg Sigma.fst (e.injective (hb.trans ha.symm)))

theorem TakesOwnTime.eq_inl {e : Assignment q d} {i : Fin N} (h : TakesOwnTime e i)
    (hi : q i = 1) (a : Fin (q i)) : e ⟨i, a⟩ = .inl i := by
  obtain ⟨b, hb⟩ := h
  have he : a = b := Fin.ext (by omega)
  rw [he]
  exact hb

variable (f : ∀ i, Coefficient E A d (q i))

theorem blockProduct_foreign_ae (i : Fin N) :
    ∀ᵐ w ∂measure N d, ∀ e : Assignment q d, ¬ TakesOwnTime e i →
      ∀ x, blockProduct f e x w = 0 := by
  filter_upwards [ae_slotPath_time N d] with w hw
  intro e he x
  obtain ⟨j, hij, a, ha⟩ := (not_takesOwnTime_iff e i).mp he
  apply List.prod_eq_zero
  refine List.mem_ofFn.mpr ⟨j, ?_⟩
  unfold block
  apply ContinuousAlternatingMap.map_coord_zero _ a
  rw [ha]
  exact (hw j).2 i hij

/-- Sample the full path jet and project every assigned vector, including
another slot's time vector, onto the variables seen by this factor. -/
def sampledBlock (e : Assignment q d) (j : Fin N) (x : E) (u : ℝ × Times d) : A :=
  f j (x, theta u) (fun a => fderiv ℝ theta u (sampleTime d j (direction (e ⟨j, a⟩))))

theorem block_eq_sampled_ae :
    ∀ᵐ w ∂measure N d, ∀ (e : Assignment q d) j x,
      block f e j x w = sampledBlock f e j x (sampleTime d j w) := by
  filter_upwards [ae_slotPath N d] with w hw
  intro e j x
  apply congrArg (f j (x, slotPath d j w))
  funext a
  exact (hw j).2.2 (direction (e ⟨j, a⟩))

theorem sampledBlock_marked (i : Fin N) (g : Bar.Form E A (d + 1) 0) (hi : q i = 1)
    (hslot : ∀ x z v, f i (x, z) (fun _ => v) = Bar.exteriorDerivative g (x, z) (fun _ => v))
    (e : Assignment q d) (he : TakesOwnTime e i) (x : E) (u : ℝ × Times d) :
    sampledBlock f e i x u =
      Bar.exteriorDerivative g (x, theta u) (fun _ => fderiv ℝ theta u (1, 0)) := by
  rw [sampledBlock, ← hslot]
  apply congrArg (f i (x, theta u))
  funext a
  rw [he.eq_inl hi a]
  simp [direction, sampleTime]

end Assignments

variable {n : ℕ} {q : Fin (n + 1) → ℕ}

private theorem prod_marked {B : Type*} [Monoid B] (v : Fin (n + 1) → B) (i : Fin (n + 1)) :
    (List.ofFn v).prod =
      ((List.ofFn fun j => v (i.succAbove j)).take i.val).prod * v i *
      ((List.ofFn fun j => v (i.succAbove j)).drop i.val).prod := by
  induction n with
  | zero => simp [Fin.eq_zero i]
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      have h : List.ofFn (fun j => v (i.succ.succAbove j)) =
          v 0 :: List.ofFn (fun j => v (i.succAbove j).succ) := by
        rw [List.ofFn_succ]
        simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
      rw [List.ofFn_succ, List.prod_cons, h, Fin.val_succ, List.take_succ_cons,
        List.drop_succ_cons, List.prod_cons, ih (fun j => v j.succ) i]
      simp only [mul_assoc]

variable (f : ∀ i, Coefficient E A d (q i))

/-- The retained list uses the original assignment and the shortened time tuple. -/
def remainingBlocks (e : Assignment q d) (i : Fin (n + 1)) (x : E)
    (tz : Times n × Times d) : List A :=
  List.ofFn fun j : Fin n => sampledBlock f e (i.succAbove j) x (sampleTime d j tz)

def beforeMark (e : Assignment q d) (i : Fin (n + 1)) (x : E) (tz : Times n × Times d) : A :=
  ((remainingBlocks f e i x tz).take i.val).prod

def afterMark (e : Assignment q d) (i : Fin (n + 1)) (x : E) (tz : Times n × Times d) : A :=
  ((remainingBlocks f e i x tz).drop i.val).prod

theorem blockProduct_split_ae (i : Fin (n + 1)) :
    ∀ᵐ w ∂measure (n + 1) d, ∀ (e : Assignment q d) x,
      blockProduct f e x w =
        beforeMark f e i x (i.removeNth w.1, w.2) * sampledBlock f e i x (sampleTime d i w) *
        afterMark f e i x (i.removeNth w.1, w.2) := by
  filter_upwards [block_eq_sampled_ae f] with w hw
  intro e x
  simp only [blockProduct, orderedProduct, hw]
  exact prod_marked (fun j => sampledBlock f e j x (sampleTime d j w)) i

/-- One exceptional set works for every raw assignment and external parameter. -/
theorem blockProduct_marked_ae (i : Fin (n + 1)) (g : Bar.Form E A (d + 1) 0)
    (hi : q i = 1)
    (hslot : ∀ x z v, f i (x, z) (fun _ => v) = Bar.exteriorDerivative g (x, z) (fun _ => v)) :
    ∀ᵐ w ∂measure (n + 1) d, ∀ (e : Assignment q d) x,
      blockProduct f e x w =
        if TakesOwnTime e i then
          beforeMark f e i x (i.removeNth w.1, w.2) *
          Bar.exteriorDerivative g (x, theta (w.1 i, w.2))
            (fun _ => fderiv ℝ theta (w.1 i, w.2) (1, 0)) *
          afterMark f e i x (i.removeNth w.1, w.2)
        else 0 := by
  filter_upwards [blockProduct_split_ae f i, blockProduct_foreign_ae f i] with w hw hz
  intro e x
  by_cases he : TakesOwnTime e i
  · rw [ite_eq_left he, hw e x, sampledBlock_marked f i g hi hslot e he x, sampleTime]
  · rw [ite_eq_right he, hz e he x]

end GlobalResolutions.Kernel.TimeShuffle.Raw
