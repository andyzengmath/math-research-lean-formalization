module

public import GlobalResolutions.CEWordInduction
public import GlobalResolutions.CELowDegrees

@[expose] public section

/-!
# Positive suspended degrees bound arity in every weight
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {G : ℕ → Type*}

theorem inputWeight_ge_length (w : List (Σ i, G i)) : (w.length : ℤ) ≤ inputWeight w := by
  induction w with
  | nil => exact le_rfl
  | cons x w ih =>
    simp only [List.length_cons, Nat.cast_succ, inputWeight, List.map_cons, List.sum_cons,
      degree] at ih ⊢
    omega

variable (A : Type*) [CommRing A] (G)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

theorem piece_negative {d : ℤ} (h : d < 0) : piece A G d = ⊥ := by
  exact eq_bot_iff.mpr fun _ hx => ((mem_piece A G).mp hx).neg h

theorem piece_zero : Function.Bijective
    ((Algebra.linearMap A (Split A G)).codRestrict (piece A G 0)
      (fun a => Homogeneous.coeff a)) := by
  constructor
  · intro a b h
    exact coeff_injective A G (congrArg Subtype.val h)
  · intro x
    exact ⟨constantTerm A G x.val, Subtype.ext (((mem_piece A G).mp x.property).constant rfl)⟩

end GlobalResolutions.Kernel.CE
