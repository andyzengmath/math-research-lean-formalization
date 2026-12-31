module

public import GlobalResolutions.InsertedPrefixes
public import GlobalResolutions.InsertedChanges
public import GlobalResolutions.InsertedOperationSigns
public import GlobalResolutions.InsertedChangedValues
public import GlobalResolutions.FunctionInterpose

@[expose] public section

/-!
# The two original input terms

The scalar word has the same common sign for each position. The prefix
ends before the differentiated slot and after the first merged letter.
-/

open GlobalResolutions.Kernel.Twist GlobalResolutions.Kernel.TimeShuffle

namespace GlobalResolutions.Kernel.Bar.Inserted

open FunctionWord
open Operation (unary binary)

variable {d k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem degree_list (l r : List (Letter E A d)) (a : Letter E A d) :
    degrees (l ++ a :: r) = degrees l ++ (a.1, a.2.1.val) :: degrees r := by
  simp [degrees]

variable (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1)) (j : Counts k)
    (a : Fin (blocks j).length → Fin (d + 2)) (x : E)

theorem unary_term (i : Fin (blocks j).length) (h : (a i).val + 1 ≤ d + 1) :
    let w := letters m f j a;
    -unary.original m f ⟨⟨j, i⟩, a⟩ x =
      (-1 : ℝ) ^ bare m • (-1 : ℝ) ^ crossing (degrees w) •
        (-1 : ℝ) ^ excess (degrees (w.take i.val)) • raisedValue (table m f j a) i h x := by
  let v := table m f j a
  let w := List.ofFn v
  have hw : degrees w = degrees (w.take i.val) ++
      ((v i).1, (v i).2.1.val) :: degrees (w.drop (i.val + 1)) :=
    (congrArg degrees (split_ofFn v v i (fun _ _ => rfl))).trans (degree_list _ _ _)
  dsimp only
  rw [unary_original m f j a i h, ← weight_take m f j a, suspended_scalar, degree_list]
  change _ = (-1 : ℝ) ^ bare m • (-1 : ℝ) ^ crossing (degrees w) • _
  rw [hw]
  exact raised_sign_apply (bare m) (degrees (w.take i.val)) (degrees (w.drop (i.val + 1)))
    ((v i).1, (v i).2.1.val) _

theorem binary_term (i : Fin ((blocks j).length - 1))
    (h : (a (first i)).val + (a (second i)).val ≤ d + 1) :
    let w := letters m f j a;
    -binary.original m f ⟨⟨j, i⟩, a⟩ x =
      (-1 : ℝ) ^ bare m • (-1 : ℝ) ^ crossing (degrees w) •
        (-1 : ℝ) ^ excess (degrees (w.take (i.val + 1))) •
        mergedValue (table m f j a) i h x := by
  let v := table m f j a
  let w := List.ofFn v
  let b := v (first i)
  let c := v (second i)
  let B := (b.1, b.2.1.val)
  let C := (c.1, c.2.1.val)
  have hp : degrees (w.take (i.val + 1)) = degrees (w.take i.val) ++ [B] := by
    have hh : i.val < w.length := by
      simp only [w, List.length_ofFn]
      omega
    rw [List.take_succ_eq_append_getElem hh]
    simp [degrees, w, b, first, B]
  have hw : degrees w = degrees (w.take i.val) ++ B :: C :: degrees (w.drop (i.val + 2)) := by
    have he : degrees w = degrees (w.take (i.val + 1)) ++ C :: degrees (w.drop (i.val + 2)) :=
      (congrArg degrees (split_ofFn v v (second i) (fun _ _ => rfl))).trans (degree_list _ _ _)
    rw [he, hp, List.append_assoc, List.singleton_append]
  dsimp only
  rw [binary_original m f j a i h, ← weight_take m f j a, suspended_scalar, degree_list]
  change _ = (-1 : ℝ) ^ bare m • (-1 : ℝ) ^ crossing (degrees w) •
    (-1 : ℝ) ^ excess (degrees (w.take (i.val + 1))) • _
  rw [hw, hp]
  exact joined_sign_apply (bare m) (degrees (w.take i.val)) (degrees (w.drop (i.val + 2))) B C _

end GlobalResolutions.Kernel.Bar.Inserted
