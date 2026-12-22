module

public import GlobalResolutions.BarReplacement

@[expose] public section

/-!
# Cutting the inserted word

The number of morphisms on the right specifies the common object at a
cut. A cut within a structure block divides that block between the two
sides. Both sides must contain a letter, even when their arity is zero.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {k : ℕ}

/-- Keep a nonempty inserted word, including words of structure letters alone. -/
abbrev NonemptyCounts (k : ℕ) := {j : Counts k // 0 < (blocks j).length}

/-- Positions strictly between the ends of the word. -/
abbrev Cut (k : ℕ) :=
  {u : Occurrence k [] // 0 < u.start ∧ u.start < (blocks u.counts).length}

/-- Counts for the two independent nonempty words meeting at object a. -/
abbrev CutPair {k : ℕ} (a : Fin (k + 1)) :=
  NonemptyCounts (k - a.val) × NonemptyCounts a.val

namespace Cut

/-- Cut after the front word in the concatenation. -/
def join (a : Fin (k + 1)) (z : CutPair a) : Cut k := by
  let s : Sides k := ⟨blocks z.1.val, blocks z.2.val, by
    rw [count_blocks, count_blocks]
    exact Nat.sub_add_cancel (Nat.le_of_lt_succ a.isLt)⟩
  have e : k + ([] : List Bool).count true = k := rfl
  refine ⟨s.insert e, z.1.property, ?_⟩
  rw [s.blocks_insert e, List.nil_append, List.length_append]
  exact Nat.lt_add_of_pos_right z.2.property

theorem join_blocks (a : Fin (k + 1)) (z : CutPair a) :
    blocks (join a z).val.counts = blocks z.1.val ++ blocks z.2.val :=
  blocks_from_shape _ _

theorem join_front (a : Fin (k + 1)) (z : CutPair a) :
    (join a z).val.front = blocks z.1.val := by
  rw [Occurrence.front, join_blocks]
  exact List.take_left

theorem join_back (a : Fin (k + 1)) (z : CutPair a) :
    (join a z).val.back = blocks z.2.val := by
  rw [Occurrence.back, join_blocks]
  exact List.drop_left

theorem join_injective (k : ℕ) :
    Function.Injective (fun z : Σ a : Fin (k + 1), CutPair a => join z.1 z.2) := by
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  change join a p = join b q at h
  have hb : blocks p.2.val = blocks q.2.val :=
    (join_back a p).symm.trans ((congrArg (fun u => u.val.back) h).trans (join_back b q))
  have he := congrArg (List.count true) hb
  rw [count_blocks, count_blocks] at he
  obtain rfl := Fin.ext he
  have hf : blocks p.1.val = blocks q.1.val :=
    (join_front a p).symm.trans ((congrArg (fun u => u.val.front) h).trans (join_front a q))
  have : p = q := Prod.ext (Subtype.ext (blocks_injective _ hf))
    (Subtype.ext (blocks_injective _ hb))
  rw [this]

variable (u : Cut k)

/-- The common object on the two sides of the cut. -/
def index : Fin (k + 1) :=
  ⟨u.val.back.count true, by
    have h := u.val.count
    simp only [List.count_nil] at h
    omega⟩

theorem count_front : u.val.front.count true = k - u.index.val := by
  have h := u.val.count
  simp only [List.count_nil] at h
  change _ = k - u.val.back.count true
  omega

theorem count_back : u.val.back.count true = u.index.val := rfl

def pair : CutPair u.index :=
  (⟨(shapeEquiv _).symm ⟨u.val.front, u.count_front⟩, by
     rw [blocks_from_shape, u.val.length_front]
     exact u.property.1⟩,
   ⟨(shapeEquiv _).symm ⟨u.val.back, u.count_back⟩, by
     rw [blocks_from_shape, Occurrence.back, List.length_drop]
     exact Nat.sub_pos_of_lt u.property.2⟩)

theorem front_pair : blocks u.pair.1.val = u.val.front := blocks_from_shape _ _
theorem back_pair : blocks u.pair.2.val = u.val.back := blocks_from_shape _ _

theorem join_pair : join u.index u.pair = u := by
  apply Subtype.ext
  apply Occurrence.ext
  · apply blocks_injective
    rw [join_blocks, front_pair, back_pair]
    exact u.val.split
  · change (blocks u.pair.1.val).length = _
    rw [front_pair, u.val.length_front]

end Cut

/-- Each interior cut corresponds to exactly one pair of nonempty words. -/
def cutEquiv (k : ℕ) : Cut k ≃ Σ a : Fin (k + 1), CutPair a where
  toFun u := ⟨u.index,u.pair⟩
  invFun z := Cut.join z.1 z.2
  left_inv u := u.join_pair
  right_inv z := Cut.join_injective k (Cut.join_pair (Cut.join z.1 z.2))

end GlobalResolutions.Kernel.Bar
