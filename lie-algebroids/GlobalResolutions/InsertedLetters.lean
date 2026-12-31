module

public import GlobalResolutions.BarFunctionFaces

@[expose] public section

/-!
# Indexed letters and their degree bounds

For a contributing word of positive form degrees, raising any one degree
or adding any two consecutive degrees stays within the simplex dimension.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Inserted

open FunctionWord

variable {k d n : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Each slot refers to its own occurrence, even for repeated inputs. -/
def table (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1)) (j : Counts k)
    (a : Fin (blocks j).length → Fin (d + 2)) (i : Fin (blocks j).length) : Letter E A d :=
  (slotDegree j m i, a i, f (input j i))

def raiseLetter (b : Letter E A d) (h : b.2.1.val + 1 ≤ d + 1) : Letter E A d :=
  (b.1 + 1, ⟨b.2.1.val + 1, Nat.lt_succ_of_le h⟩, differentialPiece b.2.2 b.2.1)

def joinLetter (b c : Letter E A d) (h : b.2.1.val + c.2.1.val ≤ d + 1) : Letter E A d :=
  (b.1 + c.1, ⟨b.2.1.val + c.2.1.val, Nat.lt_succ_of_le h⟩,
    productPiece b.1 b.2.2 c.2.2 (b.2.1, c.2.1))

def first (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩

def second (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩

section

variable {j : Counts k} {a : Fin (blocks j).length → Fin (d + 2)}
    (hc : Contributing (p := d + 1) ⟨j, a⟩) (ha : ∀ i, a i ≠ 0)

include hc ha

theorem raise_bound (i : Fin (blocks j).length) : (a i).val + 1 ≤ d + 1 := by
  have he : (∑ i, ((a i).val - 1)) + 2 = d + 1 := hc.excess ha
  have hi := Finset.single_le_sum (f := fun b => (a b).val - 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem join_bound (i : Fin ((blocks j).length - 1)) :
    (a (first i)).val + (a (second i)).val ≤ d + 1 := by
  have he : (∑ i, ((a i).val - 1)) + 2 = d + 1 := hc.excess ha
  have hne : first i ≠ second i := Fin.ne_of_lt (Nat.lt_succ_self i.val)
  have hi := Finset.add_le_sum (f := fun b => (a b).val - 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _) (Finset.mem_univ _) hne
  omega

end

end GlobalResolutions.Kernel.Bar.Inserted
