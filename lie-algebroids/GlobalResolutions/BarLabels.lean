module

public import GlobalResolutions.BarReplacement
public import GlobalResolutions.TwistDegrees

@[expose] public section

/-!
# Ordered labels in a consecutive subword

A structure letter uses the number of morphisms to its right as its
object index. For a morphism the same number is its source index.
Retain both pieces of information when reading a fragment of the word.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

abbrev Address := Bool × ℕ

variable {k : ℕ}

/-- Forget only the bounds on the two types of input. -/
def address : Input k → Address
  | .inl i => (false, i.val)
  | .inr i => (true, i.val)

theorem address_injective : Function.Injective (@address k) := by
  rintro (i | i) (j | j) h <;> simp [address, Fin.ext_iff] at h ⊢ <;> exact h

/-- The offset counts morphisms following the entire fragment. -/
def addresses (base : ℕ) : List Bool → List Address
  | [] => []
  | b :: l => (b, l.count true + base) :: addresses base l

theorem addresses_length (a : ℕ) (l : List Bool) : (addresses a l).length = l.length := by
  induction l <;> simp_all [addresses]

theorem addresses_append (a : ℕ) (u v : List Bool) :
    addresses a (u ++ v) = addresses (v.count true + a) u ++ addresses a v := by
  induction u with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append, addresses, List.count_append, ih, Nat.add_assoc]

theorem addresses_ofFn (l : List Bool) (base : ℕ) :
    List.ofFn (fun i => (isMap l i, Twist.rank l i + base)) = addresses base l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.ofFn_succ, addresses]
    exact congrArg (List.cons (b, l.count true + base)) ih

def labels (j : Counts k) := List.ofFn (input j)

theorem labels_length (j : Counts k) : (labels j).length = (blocks j).length :=
  List.length_ofFn

theorem address_input (j : Counts k) (i : Fin (blocks j).length) :
    address (input j i) = (isMap (blocks j) i, Twist.rank (blocks j) i) := by
  cases he : isMap (blocks j) i <;> simp [input, he, address]

theorem address_labels (j : Counts k) :
    (labels j).map address = addresses 0 (blocks j) := by
  rw [labels, List.map_ofFn, ← addresses_ofFn]
  exact congrArg List.ofFn (funext (address_input j))

variable {marker : List Bool} (u : Occurrence k marker)

theorem Occurrence.addresses_split :
    (labels u.counts).map address =
      addresses (marker.count true + u.back.count true) u.front ++
      (addresses (u.back.count true) marker ++ addresses 0 u.back) := by
  rw [address_labels, ← u.split, addresses_append, addresses_append, List.count_append,
    Nat.add_zero, Nat.add_zero]

theorem Occurrence.front_labels :
    ((labels u.counts).take u.start).map address =
      addresses (marker.count true + u.back.count true) u.front := by
  rw [List.map_take, u.addresses_split]
  exact (show u.start = (addresses (marker.count true + u.back.count true) u.front).length by
    rw [addresses_length, u.length_front]) ▸ List.take_left

theorem Occurrence.back_labels :
    ((labels u.counts).drop (u.start + marker.length)).map address = addresses 0 u.back := by
  rw [List.map_drop, u.addresses_split, ← List.drop_drop]
  have h : (addresses (marker.count true + u.back.count true) u.front).length = u.start :=
    (addresses_length _ _).trans u.length_front
  rw [← h, List.drop_left]
  exact (addresses_length (u.back.count true) marker) ▸ List.drop_left

theorem Occurrence.middle_labels :
    (((labels u.counts).drop u.start).take marker.length).map address =
      addresses (u.back.count true) marker := by
  rw [List.map_take, List.map_drop, u.addresses_split]
  have h : (addresses (marker.count true + u.back.count true) u.front).length = u.start :=
    (addresses_length _ _).trans u.length_front
  rw [← h, List.drop_left]
  exact (addresses_length (u.back.count true) marker) ▸ List.take_left

private theorem unique_rank (l : List Bool) (a : ℕ) (ha : a < l.count true) :
    ∃! i : Fin l.length, isMap l i = true ∧ Twist.rank l i = a := by
  obtain ⟨s, t, rfl, ht⟩ := find_morphism l a ha
  let i : Fin (s ++ true :: t).length := ⟨s.length, by simp⟩
  refine ⟨i, ⟨?_, ?_⟩, ?_⟩
  · change (s ++ true :: t)[s.length] = true
    rw [List.getElem_append_right le_rfl]
    simp
  · change ((s ++ true :: t).drop (s.length + 1)).count true = a
    rw [← List.drop_drop, List.drop_left]
    exact ht
  · rintro j ⟨hj, he⟩
    let l := s ++ true :: t
    have h : l = l.take j.val ++ true :: l.drop (j.val + 1) := by
      have hj' : l[j.val] = true := hj
      have hsplit := List.take_append_drop j.val l
      rw [List.drop_eq_getElem_cons (show j.val < l.length from j.isLt), hj'] at hsplit
      exact hsplit.symm
    have hu := (unique_morphism h (ht.trans he.symm)).1
    have hu' := congrArg List.length hu
    rw [List.length_take, min_eq_left j.isLt.le] at hu'
    exact Fin.ext hu'.symm

/-- Each morphism input occurs once, independently of all structure counts. -/
theorem unique_input (j : Counts k) (a : Fin k) : ∃! i, input j i = .inr a := by
  have he (i) : input j i = .inr a ↔
      (isMap (blocks j) i = true ∧ Twist.rank (blocks j) i = a.val) := by
    rw [← address_injective.eq_iff, address_input, address, Prod.mk.injEq]
  simp_rw [he]
  exact unique_rank (blocks j) a.val (by rw [count_blocks]; exact a.isLt)

end GlobalResolutions.Kernel.Bar
