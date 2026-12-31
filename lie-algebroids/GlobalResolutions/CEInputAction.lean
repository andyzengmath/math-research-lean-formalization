module

public import GlobalResolutions.CEInputForms

@[expose] public section

/-!
# Representing words by endomorphisms of multilinear forms

A generator acts by appending its argument. The defining relations
on functions give linearity and the signed operator identity directly.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

variable (M : Type*) [AddCommGroup M] [Module A M]

/-- Evaluation at a word with one extra input on the right. -/
def appendInput (i : ℕ) : G i →ₗ[A] Module.End A (wordForms A G M) := by
  refine LinearMap.mk₂ A (fun x f => ⟨fun w => f.val (w ++ [⟨i, x⟩]), ?_⟩) ?_ ?_ ?_ ?_
  · have h := (mem_wordForms A G M).mp f.property
    constructor
    · intro v w j y z
      simpa only [List.append_assoc, List.cons_append] using h.add v (w ++ [⟨i, x⟩]) j y z
    · intro v w j a y
      simpa only [List.append_assoc, List.cons_append] using h.smul v (w ++ [⟨i, x⟩]) j a y
    · intro v w j k y z
      simpa only [List.append_assoc, List.cons_append] using h.swap v (w ++ [⟨i, x⟩]) j k y z
  · intro x y f
    apply Subtype.ext
    exact funext fun w => ((mem_wordForms A G M).mp f.property).add w [] i x y
  · intro a x f
    apply Subtype.ext
    exact funext fun w => ((mem_wordForms A G M).mp f.property).smul w [] i a x
  · intros
    rfl
  · intros
    rfl

theorem appendInput_signed :
    Signed A G (T := Module.End A (wordForms A G M)) (appendInput A G M) := by
  intro i j x y
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext w
  change f.val ((w ++ [⟨i, x⟩]) ++ [⟨j, y⟩]) =
    koszul (degree i * degree j) • f.val ((w ++ [⟨j, y⟩]) ++ [⟨i, x⟩])
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    ((mem_wordForms A G M).mp f.property).swap w [] i j x y

def wordAction : Split A G →ₐ[A] Module.End A (wordForms A G M) :=
  lift A G (T := Module.End A (wordForms A G M)) (appendInput A G M) (appendInput_signed A G M)

theorem wordAction_apply (w : List (Σ i, G i)) (f : wordForms A G M)
    (v : List (Σ i, G i)) :
    (wordAction A G M (wordValue A w) f).val v = f.val (v ++ w) := by
  induction w generalizing v with
  | nil => rw [wordValue_nil, map_one, one_apply_eq_self, List.append_nil]
  | cons x w ih =>
    obtain ⟨i, x⟩ := x
    have hs : wordAction A G M (symbol A G i x) = appendInput A G M i x := by
      rw [wordAction, lift_symbol]
    rw [wordValue_cons, map_mul, mul_apply_eq_comp, hs]
    change (wordAction A G M (wordValue A w) f).val (v ++ [⟨i, x⟩]) = _
    rw [ih, List.append_assoc]
    rfl

end GlobalResolutions.Kernel.CE
