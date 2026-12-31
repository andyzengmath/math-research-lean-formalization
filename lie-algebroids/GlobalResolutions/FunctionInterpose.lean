module

public import GlobalResolutions.FunctionWall
public import GlobalResolutions.FunctionJoins

@[expose] public section

/-!
# Inserting a factor at one gap of a product

Updating one slot preserves every other evaluation and both sublists.
Multiplication on the left and on the right yield different positions
in the product.
-/

open MeasureTheory
open GlobalResolutions.Kernel.Twist GlobalResolutions.Kernel.TimeShuffle

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FunctionWord

variable {n d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem split_ofFn {B : Type*} (u v : Fin n → B) (i : Fin n)
    (h : ∀ j, j ≠ i → v j = u j) :
    List.ofFn v =
      (List.ofFn u).take i.val ++ v i :: (List.ofFn u).drop (i.val + 1) := by
  have hi : i.val < (List.ofFn u).length := by simp
  rw [← List.set_eq_take_cons_drop _ hi]
  apply List.ext_getElem (by simp)
  intro j hj _
  rw [List.getElem_set, List.getElem_ofFn, List.getElem_ofFn]
  split
  · rename_i he
    exact congrArg v (Fin.ext he.symm)
  · rename_i he
    exact h _ (fun h => he (congrArg Fin.val h).symm)

section Products

variable {u v : Fin n → A} (i : Fin n) (b : A)
    (h : ∀ j, j ≠ i → v j = u j)

omit [NormedAlgebra ℝ A] in
include h in
theorem insert_after (hi : v i = u i * b) :
    (List.ofFn v).prod = interpose u (i.val + 1) b := by
  have he : i.val < (List.ofFn u).length := by simp
  rw [split_ofFn u v i h, hi, List.prod_append, List.prod_cons,
    interpose, List.take_succ_eq_append_getElem he, List.getElem_ofFn, List.prod_append,
    List.prod_singleton]
  simp only [mul_assoc]

include h in
theorem insert_before (c : ℝ) (hi : v i = c • (b * u i)) :
    (List.ofFn v).prod = c • interpose u i.val b := by
  have he : i.val < (List.ofFn u).length := by simp
  rw [split_ofFn u v i h, hi, List.prod_append, List.prod_cons,
    interpose, List.drop_eq_getElem_cons he, List.getElem_ofFn, List.prod_cons]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]

end Products

theorem rawFin_at (u v : Fin n → Letter E A d) (i : Fin n)
    (h : ∀ j, j ≠ i → v j = u j) (he : (v i).2.1 = (u i).2.1) (x : E) :
    rawFin v x =
      ∫ w, Raw.topValue (q := fun j => (u j).2.1.val) (fun j => (v j).2.2 (u j).2.1)
        0 x w ∂measure n d := by
  have hd : (fun j => (v j).2.1) = (fun j => (u j).2.1) := by
    funext j
    by_cases hj : j = i
    · subst j
      exact he
    · rw [h j hj]
  let K (a : Fin n → Fin (d + 2)) :=
    ∫ w, Raw.topValue (q := fun j => (a j).val) (fun j => (v j).2.2 (a j))
      0 x w ∂measure n d
  exact congrArg K hd

end GlobalResolutions.Kernel.Bar.FunctionWord
