module

public import GlobalResolutions.BarLabels

@[expose] public section

/-!
# Suspended degree before an operation

Structure letters have suspended degree zero. Before the occurrence
of a marker, each morphism with source index at least the number of
morphisms in the marker and its suffix contributes exactly once.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

variable {k : ℕ} (m : Fin k → ℤ)

/-- Suspended morphism degrees above the boundary at object a. -/
def beforeDegree (a : ℕ) : ℤ :=
  ∑ i : Fin k with a ≤ i.val, (m i - 1)

/-- Suspended degree of the first b letters of an inserted word. -/
def prefixDegree (j : Counts k) (b : ℕ) : ℤ :=
  (((labels j).take b).map (fun i => Sum.elim (fun _ => (0 : ℤ)) (fun z => m z - 1) i)).sum

theorem prefixDegree_eq_slots (j : Counts k) (b : ℕ) :
    prefixDegree m j b =
      ∑ i : Fin (blocks j).length with i.val < b, (slotDegree j m i - 1) := by
  rw [prefixDegree, labels, List.map_take, List.map_ofFn, List.sum_take_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, slotDegree_input]
  cases input j i <;> simp

private theorem sum_addresses (w : ℕ → ℤ) (a : ℕ) (l : List Bool) :
    ((addresses a l).map (fun i => if i.1 then w i.2 else 0)).sum =
      ∑ n ∈ Finset.range (l.count true), w (n + a) := by
  induction l with
  | nil => simp [addresses]
  | cons b l ih =>
    cases b with
    | false => simp [addresses, ih]
    | true =>
      rw [addresses, List.map_cons, List.sum_cons, ih, List.count_cons_self,
        Finset.sum_range_succ, add_comm]
      rfl

/-- The prefix in the unary and binary bar signs depends only on the
number of morphisms at and after the marked position. -/
theorem prefixDegree_eq {marker : List Bool} (u : Occurrence k marker) :
    prefixDegree m u.counts u.start = beforeDegree m (marker.count true + u.back.count true) := by
  let a := marker.count true + u.back.count true
  let w (n : ℕ) := if h : n < k then m ⟨n, h⟩ - 1 else 0
  have hw : (fun i : Input k => Sum.elim (fun _ => (0 : ℤ)) (fun z => m z - 1) i) =
      (fun i : Address => if i.1 then w i.2 else 0) ∘ address := by
    funext i
    cases i <;> simp [address, w]
  rw [prefixDegree, hw, ← List.map_map, u.front_labels, sum_addresses, beforeDegree]
  have count : u.front.count true + a = k := by
    have := u.count
    unfold a
    omega
  have bound (n : ℕ) (hn : n ∈ Finset.range (u.front.count true)) : n + a < k := by
    rw [Finset.mem_range] at hn
    omega
  refine Finset.sum_bij (fun n hn => ⟨n + a, bound n hn⟩) ?_ ?_ ?_ ?_
  · intro n _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_left a n⟩
  · intro i hi j hj h
    exact Nat.add_right_cancel (congrArg Fin.val h)
  · intro i hi
    have ha : a ≤ i.val := (Finset.mem_filter.mp hi).2
    exact ⟨i.val - a, Finset.mem_range.mpr (by omega), Fin.ext (Nat.sub_add_cancel ha)⟩
  · intro n hn
    exact dite_eq_left (bound n hn)

end GlobalResolutions.Kernel.Bar
