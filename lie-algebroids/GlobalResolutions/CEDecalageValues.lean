module

public import GlobalResolutions.CEDecalageInputs

@[expose] public section

/-!
# Suspension and desuspension of a family of multilinear maps
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

/-- The same sign changes the grading in either direction. -/
def applyDecalage (l : List (⨁ i, G i) → ⨁ i, G i) (w : List (⨁ i, G i)) : ⨁ i, G i :=
  l (decalageInputs G 0 w)

theorem applyDecalage_involutive : Function.Involutive (applyDecalage G) := by
  intro l
  funext w
  rw [applyDecalage, applyDecalage, decalageInputs_involutive G _ w]

variable {G} {l : List (⨁ i, G i) → ⨁ i, G i}

theorem MultilinearLaw.applyDecalage (h : MultilinearLaw G l) :
    MultilinearLaw G (CE.applyDecalage G l) := by
  constructor
  · intro v w x y
    simp only [CE.applyDecalage, decalageInputs_append, List.length_cons, decalageInputs,
      map_add, h.add]
  · intro v w a x
    simp only [CE.applyDecalage, decalageInputs_append, List.length_cons, decalageInputs,
      map_smul, h.smul]

/-- Extract the sign on a homogeneous suffix after an arbitrary prefix. -/
theorem MultilinearLaw.decalage_suffix (h : MultilinearLaw G l)
    (v : List (⨁ i, G i)) (w : List (Σ i, G i)) :
    l (v ++ decalageInputs G 0 (slotInputs G w)) =
      koszul (decalage (slotDegrees w)) • l (v ++ slotInputs G w) := by
  induction w generalizing v with
  | nil => simp [slotInputs, slotDegrees, decalage, decalageInputs]
  | cons x w ih =>
    obtain ⟨i, x⟩ := x
    have hc := ih (v ++ [DirectSum.of G i x])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hc
    simp only [slotInputs, slotDegrees, List.map_cons, decalage, List.length_map,
      decalageInputs, Nat.add_zero, slotSign_of, h.zsmul, koszul_add, mul_smul]
    exact congrArg (fun z => koszul ((w.length : ℤ) * i) • z) hc

theorem MultilinearLaw.applyDecalage_slots (h : MultilinearLaw G l)
    (w : List (Σ i, G i)) :
    CE.applyDecalage G l (slotInputs G w) =
      koszul (decalage (slotDegrees w)) • l (slotInputs G w) :=
  h.decalage_suffix [] w

/-- The head can be the output of another bracket, with a prescribed
degree even if it vanishes. -/
theorem MultilinearLaw.applyDecalage_cons (h : MultilinearLaw G l)
    (d : ℤ) (x : ⨁ i, G i) (hx : ∀ i : ℕ, (i : ℤ) ≠ d → x i = 0)
    (w : List (Σ i, G i)) :
    CE.applyDecalage G l (x :: slotInputs G w) =
      koszul (decalage (d :: slotDegrees w)) • l (x :: slotInputs G w) := by
  rw [CE.applyDecalage, decalageInputs, slotSign_of_support G _ d x hx,
    decalage, koszul_add, mul_smul]
  have hs := h.decalage_suffix [x] w
  rw [List.cons_append, List.nil_append, List.cons_append, List.nil_append] at hs
  have hi := h.zsmul [] (decalageInputs G 0 (slotInputs G w))
    (koszul (((slotInputs G w).length : ℤ) * d)) x
  simp only [List.nil_append, hs] at hi
  rw [Nat.add_zero, hi]
  simp only [slotInputs, slotDegrees, List.length_map]

end GlobalResolutions.Kernel.CE
