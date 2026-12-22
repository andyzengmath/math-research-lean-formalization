module

public import GlobalResolutions.WordLetters
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.OfFn

@[expose] public section

/-!
# Marked positions in a homogeneous expansion

A slot consists of an input name and its form degree minus one. We keep the
full positions of the distinguished inputs and of the higher structure forms.
A degree-one structure form occupies an unmarked position. Its name will be
recovered from the surrounding inputs. The order of multiplication is always
the order of positions in the original word.
-/

open Finset

noncomputable section

namespace GlobalResolutions.Kernel.Twist

variable {I : Type*} {special : I → Bool} {d k : ℕ}

/-- A positive component in simplex dimension `d + 1`. -/
abbrev Component (I : Type*) (d : ℕ) := I × Fin (d + 1)

def degree (a : Component I d) : ℕ := a.2.val + 1

/-- Parameter derivatives are estimated on the whole product, so there
are no extra position assignments in the code. -/
abbrev Code (I : Type*) (d k n : ℕ) := NormalSeries.WordCount.Word (Component I d) degree (d + 1) k 0 n

/-- A list of homogeneous components satisfying the top-degree constraint.
Every occurrence of a distinguished input is counted, even in degree one. -/
structure MarkedWord (I : Type*) (special : I → Bool) (d k : ℕ) where
  length : ℕ
  slot : Fin length → Component I d
  distinguished : (univ.filter fun i => special (slot i).1 = true).card = k
  surplus : ∑ i, (slot i).2.val = d

namespace MarkedWord

variable (w : MarkedWord I special d k)

def higher : Finset (Fin w.length) :=
  univ.filter fun i => special (w.slot i).1 = false ∧ 0 < (w.slot i).2.val

def marks : Finset (Fin w.length) :=
  univ.filter fun i => special (w.slot i).1 = true

theorem marks_card : w.marks.card = k := w.distinguished

theorem disjoint : Disjoint w.higher w.marks := by
  refine disjoint_left.mpr ?_
  intro i hh hm
  have hs := (mem_filter.mp hh).2.1
  exact Bool.false_ne_true (hs.symm.trans (mem_filter.mp hm).2)

/-- Number of degree-one structure forms. -/
def connections : ℕ := w.length - (w.higher.card + k)

theorem length_eq : w.connections + w.higher.card + k = w.length := by
  have h := card_le_univ (w.higher.disjUnion w.marks w.disjoint)
  rw [card_disjUnion, marks_card, Fintype.card_fin] at h
  rw [add_assoc]
  exact Nat.sub_add_cancel h

/-- The first marks record higher structure forms, the remaining ones
the distinguished inputs. Both sublists are sorted by position. -/
def position (a : Fin (w.higher.card + k)) : Fin w.length :=
  Fin.addCases (w.higher.orderEmbOfFin rfl) (w.marks.orderEmbOfFin w.marks_card) a

theorem position_left (i : Fin w.higher.card) :
    w.position (Fin.castAdd k i) ∈ w.higher := by
  rw [position, Fin.addCases_left]
  exact orderEmbOfFin_mem _ _ _

theorem position_right (i : Fin k) :
    w.position (Fin.natAdd w.higher.card i) ∈ w.marks := by
  rw [position, Fin.addCases_right]
  exact orderEmbOfFin_mem _ _ _

theorem position_injective : Function.Injective w.position := by
  intro a b
  induction a using Fin.addCases <;> induction b using Fin.addCases
  · simp [position]
  · intro he
    exact (disjoint_left.mp w.disjoint (he ▸ w.position_left _) (w.position_right _)).elim
  · intro he
    exact (disjoint_left.mp w.disjoint (w.position_left _) (he ▸ w.position_right _)).elim
  · simp [position]

theorem mem_range_position (i : Fin w.length) :
    i ∈ Set.range w.position ↔ i ∈ w.higher ∨ i ∈ w.marks := by
  constructor
  · rintro ⟨a, rfl⟩
    induction a using Fin.addCases with
    | left j => exact Or.inl (w.position_left j)
    | right j => exact Or.inr (w.position_right j)
  · rintro (hi | hi)
    · have h : i ∈ Set.range (w.higher.orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]
        exact hi
      obtain ⟨j, hj⟩ := h
      exact ⟨Fin.castAdd k j, by rw [position, Fin.addCases_left, hj]⟩
    · have h : i ∈ Set.range (w.marks.orderEmbOfFin w.marks_card) := by
        rw [range_orderEmbOfFin]
        exact hi
      obtain ⟨j, hj⟩ := h
      exact ⟨Fin.natAdd w.higher.card j, by rw [position, Fin.addCases_right, hj]⟩

theorem unmarked {i : Fin w.length} (h : i ∉ Set.range w.position) :
    special (w.slot i).1 = false ∧ (w.slot i).2.val = 0 := by
  rw [mem_range_position] at h
  cases he : special (w.slot i).1 <;> simp [higher, marks, he] at h ⊢
  exact h

theorem position_surplus :
    ∑ a, (w.slot (w.position a)).2.val = d := by
  let e := Function.Embedding.mk w.position w.position_injective
  calc
    _ = ∑ i ∈ univ.map e, (w.slot i).2.val := by
      rw [sum_map]
      rfl
    _ = ∑ i, (w.slot i).2.val := by
      refine sum_subset (subset_univ _) ?_
      intro i _ hi
      exact (w.unmarked (fun ⟨a, ha⟩ => hi (mem_map.mpr ⟨a, mem_univ _, ha⟩))).2
    _ = d := w.surplus

/-- The positions are transported by equality of lengths, without a permutation. -/
def code : Code I d k w.connections where
  higher := w.higher.card
  mark a := (Fin.cast w.length_eq.symm (w.position a), w.slot (w.position a))
  derivative := Fin.elim0
  distinct := (finCongr w.length_eq.symm).injective.comp w.position_injective
  positive := fun _ => Nat.succ_pos _
  high := by
    intro i
    have h := (mem_filter.mp (w.position_left i)).2.2
    unfold degree
    dsimp
    omega
  surplus := by
    simp only [degree, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [← Nat.cast_sum, w.position_surplus, add_comm]

end MarkedWord

end GlobalResolutions.Kernel.Twist
