module

public import GlobalResolutions.CEAnchorCochain
public import GlobalResolutions.CEBracketInputs
public import GlobalResolutions.CEWordBounds

@[expose] public section

/-!
# Anchor identities on the whole graded space
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {A : Type*} [CommRing A] [Algebra ℝ A]
    (ρ : G 0 →ₗ[ℝ] Derivation ℝ A A)

theorem anchorEnd_of_zero (x : G 0) :
    anchorEnd G ρ (DirectSum.of G 0 x) = (ρ x).toLinearMap := by
  rw [← anchorCochain_linearPart, linearPart_of, anchorCochain_symbol]

theorem anchorEnd_of_pos {i : ℕ} (hi : i ≠ 0) (x : G i) :
    anchorEnd G ρ (DirectSum.of G i x) = 0 := by
  change (ρ ((DirectSum.of G i x) 0)).toLinearMap = _
  rw [DirectSum.of_eq_of_ne _ _ _ hi.symm, map_zero]
  rfl

variable {G} {l : List (⨁ i, G i) → ⨁ i, G i}

/-- Only the bracket on slot zero contributes to the commutator. -/
theorem BracketLaw.anchor_bracket_iff (h : BracketLaw G l) :
    (∀ x y, anchorEnd G ρ (l [x, y]) =
        anchorEnd G ρ x * anchorEnd G ρ y - anchorEnd G ρ y * anchorEnd G ρ x) ↔
      ∀ x y : G 0, anchorEnd G ρ (l [DirectSum.of G 0 x, DirectSum.of G 0 y]) =
        (ρ x).toLinearMap * (ρ y).toLinearMap - (ρ y).toLinearMap * (ρ x).toLinearMap := by
  constructor
  · intro he x y
    rw [he, anchorEnd_of_zero, anchorEnd_of_zero]
  intro he x y
  have vanishes (i j : ℕ) (u : G i) (v : G j) (hn : i + j ≠ 0) :
      anchorEnd G ρ (l [DirectSum.of G i u, DirectSum.of G j v]) = 0 := by
    have ht := h.slot [⟨i, u⟩, ⟨j, v⟩] 0 (by
      simp only [slotDegrees, List.map_cons, List.map_nil, List.length_cons,
        List.length_nil, List.sum_cons, List.sum_nil]
      omega)
    change (ρ (l (slotInputs G [⟨i, u⟩, ⟨j, v⟩]) 0)).toLinearMap = 0
    rw [ht, map_zero]
    rfl
  induction x using DirectSum.induction_on with
  | zero =>
    rw [show l [0, y] = 0 from h.toMultilinearLaw.zero [] [y], map_zero, zero_mul,
      mul_zero, sub_zero]
  | add u v hu hv =>
    rw [show l [u + v, y] = l [u, y] + l [v, y] from h.add [] [y] u v,
      map_add, hu, hv, map_add, add_mul, mul_add, add_sub_add_comm]
  | of i u =>
    induction y using DirectSum.induction_on with
    | zero =>
      rw [show l [DirectSum.of G i u, 0] = 0 from h.toMultilinearLaw.zero [_] [],
        map_zero, mul_zero, zero_mul, sub_zero]
    | add v w hv hw =>
      rw [show l [DirectSum.of G i u, v + w] =
          l [DirectSum.of G i u, v] + l [DirectSum.of G i u, w] from h.add [_] [] v w,
        map_add, hv, hw, map_add, mul_add, add_mul, add_sub_add_comm]
    | of j v =>
      by_cases hi : i = 0
      · subst i
        by_cases hj : j = 0
        · subst j
          rw [he, anchorEnd_of_zero, anchorEnd_of_zero]
        rw [vanishes _ _ _ _ (by omega), anchorEnd_of_pos G ρ hj, mul_zero, zero_mul, sub_zero]
      rw [vanishes _ _ _ _ (by omega), anchorEnd_of_pos G ρ hi, mul_zero, zero_mul, sub_zero]

/-- All arities above two have positive output degree. -/
theorem BracketLaw.anchor_higher (h : BracketLaw G l) (w : List (⨁ i, G i))
    (hw : 3 ≤ w.length) : anchorEnd G ρ (l w) = 0 := by
  suffices aux : ∀ u : List (Σ i, G i), 3 ≤ u.length + w.length →
      l (slotInputs G u ++ w) 0 = 0 by
    change (ρ (l w 0)).toLinearMap = 0
    have he : l w 0 = 0 := aux [] (by simpa using hw)
    rw [he, map_zero]
    rfl
  clear hw
  induction w with
  | nil =>
    intro u hu
    rw [List.append_nil]
    apply h.slot
    have hlen := inputWeight_ge_length u
    rw [inputWeight_slots] at hlen
    simp only [List.length_nil] at hu
    omega
  | cons x w ih =>
    intro u hu
    induction x using DirectSum.induction_on with
    | zero =>
      rw [h.toMultilinearLaw.zero, DirectSum.zero_apply]
    | of i x =>
      have ht := ih (u ++ [⟨i, x⟩]) (by
        simp only [List.length_append, List.length_cons, List.length_nil] at *
        omega)
      simpa only [slotInputs, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append] using ht
    | add x y hx hy => rw [h.add, DirectSum.add_apply, hx hu, hy hu, add_zero]

end GlobalResolutions.Kernel.CE
