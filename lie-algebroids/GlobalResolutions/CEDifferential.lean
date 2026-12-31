module

public import GlobalResolutions.CEDerivationLift

@[expose] public section

/-!
# The square-zero test on the generating family
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

namespace Rules

variable {A : Type*} [CommRing A] [Algebra ℝ A] {E : ℕ → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]
    (r : Rules A E)

theorem square_iff :
    (∀ z, r.derivation (r.derivation z) = 0) ↔
      (∀ a, r.derivation (r.base a) = 0) ∧
      ∀ i x, r.derivation (r.letterD i x) = 0 := by
  constructor
  · intro h
    constructor
    · intro a
      rw [← r.derivation_coeff, h]
    · intro i x
      rw [← r.derivation_symbol, h]
  rintro ⟨hb, hs⟩ z
  induction z using induction A E with
  | coeff a => rw [derivation_coeff, hb]
  | gen i x => rw [derivation_symbol, hs]
  | add x y hx hy => rw [map_add, map_add, hx, hy, zero_add]
  | mul x y hx hy =>
    rw [square_leibniz (grading A E) r.derivation r.derivation_degree r.derivation_leibniz,
      hx, hy, zero_mul, mul_zero, zero_add]

def differential (hb : ∀ a, r.derivation (r.base a) = 0)
    (hs : ∀ i x, r.derivation (r.letterD i x) = 0) : Differential (grading A E) where
  toLinearMap := r.derivation
  degree := r.derivation_degree
  square := r.square_iff.mpr ⟨hb, hs⟩
  leibniz := r.derivation_leibniz

end Rules

end GlobalResolutions.Kernel.CE
