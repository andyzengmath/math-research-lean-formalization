module

public import GlobalResolutions.BarOccurrence

@[expose] public section

/-!
# Distinguishing the changed slot

A differential or merger replaces its input by one distinguished letter.
Number this letter by the number of original morphisms on its right.
The new insertion counts, together with this number, recover the occurrence.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {n k : ℕ}

theorem find_morphism (l : List Bool) (a : ℕ) (ha : a < l.count true) :
    ∃ u v, l = u ++ true :: v ∧ v.count true = a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    by_cases h : a < l.count true
    · obtain ⟨u, v, he, hv⟩ := ih h
      exact ⟨b :: u, v, by rw [he]; rfl, hv⟩
    · cases b with
      | false => exact (h (by simpa using ha)).elim
      | true =>
        rw [List.count_cons_self] at ha
        exact ⟨[], l, rfl, by omega⟩

theorem unique_morphism {u v w z : List Bool}
    (h : u ++ true :: v = w ++ true :: z) (hc : v.count true = z.count true) :
    u = w ∧ v = z := by
  induction u generalizing w with
  | nil =>
    cases w with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons b w =>
      have hv : v = w ++ true :: z := (List.cons.inj h).2
      rw [hv, List.count_append, List.count_cons_self] at hc
      omega
  | cons b u ih =>
    cases w with
    | nil =>
      have hz : z = u ++ true :: v := (List.cons.inj h.symm).2
      rw [hz, List.count_append, List.count_cons_self] at hc
      omega
    | cons c w =>
      obtain ⟨hu, hv⟩ := ih (List.cons.inj h).2
      exact ⟨congrArg₂ List.cons (List.cons.inj h).1 hu, hv⟩

namespace Sides

variable (s : Sides n)

/-- Number of morphisms strictly to the right of the distinguished letter. -/
def focus : Fin (n + 1) :=
  ⟨s.back.count true, by have := s.arity; omega⟩

def marked : Counts (n + 1) :=
  (s.insert (marker := [true]) rfl).counts

theorem blocks_marked : blocks s.marked = s.front ++ true :: s.back :=
  s.blocks_insert (marker := [true]) rfl

theorem length_marked :
    (blocks s.marked).length = s.front.length + 1 + s.back.length := by
  rw [s.blocks_marked, List.length_append, List.length_cons]
  omega

end Sides

/-- A tuple of insertion counts with one specified morphism position. -/
def markedEquiv (n : ℕ) : Sides n ≃ Fin (n + 1) × Counts (n + 1) := by
  refine Equiv.ofBijective (fun s => (s.focus, s.marked)) ⟨?_, ?_⟩
  · intro s t h
    have hc : s.back.count true = t.back.count true :=
      congrArg (fun p : Fin (n + 1) × Counts (n + 1) => p.1.val) h
    have hl : blocks s.marked = blocks t.marked := congrArg blocks (congrArg Prod.snd h)
    rw [s.blocks_marked, t.blocks_marked] at hl
    exact Sides.ext (unique_morphism hl hc).1 (unique_morphism hl hc).2
  · rintro ⟨a, j⟩
    obtain ⟨u,v,he,hv⟩ := find_morphism (blocks j) a.val (by rw [count_blocks]; exact a.isLt)
    have hn := count_blocks j
    rw [he, List.count_append, List.count_cons_self] at hn
    let s : Sides n := ⟨u, v, by omega⟩
    refine ⟨s, Prod.ext (Fin.ext hv) ?_⟩
    apply blocks_injective
    exact s.blocks_marked.trans he.symm

/-- For a fixed operation, the actual tuples and eligible positions are in
bijection with all choices of one distinguished letter and the new blocks. -/
def replacementEquiv (k : ℕ) (marker : List Bool) (e : n + marker.count true = k) :
    Occurrence k marker ≃ Fin (n + 1) × Counts (n + 1) :=
  (sidesEquiv k marker e).trans (markedEquiv n)

end GlobalResolutions.Kernel.Bar
