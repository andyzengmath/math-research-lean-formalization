module

public import GlobalResolutions.BarCuts
public import GlobalResolutions.BarLabels

@[expose] public section

/-!
# The two strings of inputs at an interior cut

If a morphisms lie to the right of a cut, the back word starts at
object zero and the front word starts at a. Each may be an object
word. Their concatenated input lists agree with the original one.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {n k : ℕ}

/-- Include a string of n morphisms with source object b. -/
def shiftInput (b : ℕ) (h : n + b ≤ k) : Input n → Input k
  | .inl i => .inl ⟨i.val + b, by omega⟩
  | .inr i => .inr ⟨i.val + b, by omega⟩

private def shiftAddress (b : ℕ) (i : Address) : Address := (i.1, i.2 + b)

private theorem shift_addresses (b : ℕ) (l : List Bool) :
    (addresses 0 l).map (shiftAddress b) = addresses b l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [addresses, shiftAddress, ih]

theorem shift_labels (j : Counts n) (b : ℕ) (h : n + b ≤ k) :
    ((labels j).map (shiftInput b h)).map address = addresses b (blocks j) := by
  have he : address ∘ shiftInput b h = shiftAddress b ∘ address := by
    funext i
    cases i <;> rfl
  rw [List.map_map, he, ← List.map_map, address_labels, shift_addresses]

def frontInput (a : Fin (k + 1)) : Input (k - a.val) → Input k :=
  shiftInput a.val (by omega)

def backInput (a : Fin (k + 1)) : Input a.val → Input k :=
  shiftInput 0 (by omega)

theorem Cut.front_labels (u : Cut k) :
    (labels u.pair.1.val).map (frontInput u.index) = (labels u.val.counts).take u.val.start := by
  apply List.map_injective_iff.mpr address_injective
  rw [frontInput, shift_labels, u.front_pair, u.val.front_labels, List.count_nil, Nat.zero_add]
  rfl

theorem Cut.back_labels (u : Cut k) :
    (labels u.pair.2.val).map (backInput u.index) = (labels u.val.counts).drop u.val.start := by
  apply List.map_injective_iff.mpr address_injective
  rw [backInput, shift_labels, u.back_pair]
  exact u.val.back_labels.symm

theorem Cut.labels_split (u : Cut k) :
    (labels u.pair.1.val).map (frontInput u.index) ++
      (labels u.pair.2.val).map (backInput u.index) = labels u.val.counts := by
  rw [u.front_labels, u.back_labels, List.take_append_drop]

end GlobalResolutions.Kernel.Bar
