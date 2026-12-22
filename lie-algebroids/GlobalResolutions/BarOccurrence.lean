module

public import GlobalResolutions.BarWords

@[expose] public section

/-!
# Occurrences of a consecutive list in a block word

Keep the original insertion counts and the starting position of the
operation. Equivalently, keep the two pieces on either side of the
specified list. An empty list specifies a cut between letters.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

/-- The starting position is the number of letters preceding the operation. -/
@[ext] structure Occurrence (k : ℕ) (marker : List Bool) where
  counts : Counts k
  start : ℕ
  fits : start + marker.length ≤ (blocks counts).length
  segment : ((blocks counts).drop start).take marker.length = marker

/-- The two surrounding pieces contain a total of n morphisms. -/
@[ext] structure Sides (n : ℕ) where
  front : List Bool
  back : List Bool
  arity : front.count true + back.count true = n

variable {k n : ℕ} {marker : List Bool}

namespace Occurrence

variable (u : Occurrence k marker)

def front := (blocks u.counts).take u.start

def back := (blocks u.counts).drop (u.start + marker.length)

theorem length_front : u.front.length = u.start := by
  have := u.fits
  rw [front, List.length_take, min_eq_left (by omega)]

theorem split : u.front ++ (marker ++ u.back) = blocks u.counts := by
  rw [front, back, ← List.drop_drop]
  have h := List.take_append_drop marker.length ((blocks u.counts).drop u.start)
  rw [u.segment] at h
  rw [h, List.take_append_drop]

theorem count :
    u.front.count true + u.back.count true + marker.count true = k := by
  have h := congrArg (List.count true) u.split
  rw [List.count_append, List.count_append, count_blocks] at h
  omega

include u in
theorem available : marker.count true ≤ k := by
  have := u.count
  omega

def sides (e : n + marker.count true = k) : Sides n :=
  ⟨u.front, u.back, Nat.add_right_cancel (u.count.trans e.symm)⟩

end Occurrence

namespace Sides

variable (s : Sides n) (e : n + marker.count true = k)

include e in
theorem count : (s.front ++ (marker ++ s.back)).count true = k := by
  have := s.arity
  rw [List.count_append, List.count_append]
  omega

/-- Insert at the gap. The proof of the count supplies the original arity. -/
def insert : Occurrence k marker where
  counts := (shapeEquiv k).symm ⟨s.front ++ (marker ++ s.back), s.count e⟩
  start := s.front.length
  fits := by
    rw [blocks_from_shape, List.length_append, List.length_append]
    omega
  segment := by rw [blocks_from_shape, List.drop_left, List.take_left]

theorem blocks_insert :
    blocks (s.insert e).counts = s.front ++ (marker ++ s.back) :=
  blocks_from_shape _ _

theorem sides_insert : (s.insert e).sides e = s := by
  apply Sides.ext
  · change (blocks (s.insert e).counts).take s.front.length = _
    rw [s.blocks_insert, List.take_left]
  · change (blocks (s.insert e).counts).drop (s.front.length + marker.length) = _
    rw [s.blocks_insert, ← List.drop_drop, List.drop_left, List.drop_left]

end Sides

/-- Each occurrence, including repetitions with identical neighboring flags,
is recovered from its two sides. -/
def sidesEquiv (k : ℕ) (marker : List Bool) (e : n + marker.count true = k) :
    Occurrence k marker ≃ Sides n where
  toFun u := u.sides e
  invFun s := s.insert e
  left_inv u := by
    apply Occurrence.ext
    · apply blocks_injective
      exact ((u.sides e).blocks_insert e).trans u.split
    · exact u.length_front
  right_inv s := s.sides_insert e

end GlobalResolutions.Kernel.Bar
