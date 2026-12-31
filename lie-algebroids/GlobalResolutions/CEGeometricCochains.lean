module

public import GlobalResolutions.CEGradedDual
public import GlobalResolutions.CERealPairing

@[expose] public section

/-!
# Geometric cochains in a fixed weight

The support test can be made on the real input algebra. At weight
zero the empty word determines the entire coefficient response.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] [Algebra ℝ A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ i, Module ℝ (G i)] [∀ i, IsScalarTower ℝ A (G i)]
    [∀ i, Module.Finite A (G i)] [∀ i, Module.Projective A (G i)]

theorem realPairing_weight {d : ℤ} {f : Split A (duals A G)} :
    (∀ {e z}, Homogeneous ℝ G e z → d ≠ e → realPairing A G f z = 0) ↔
      Homogeneous A (duals A G) d f := by
  constructor
  · intro h
    apply (convolutionEquiv_weight A G).mp
    intro e c hc hne
    rw [convolutionEquiv_apply]
    rcases lt_trichotomy e 0 with hn | h0 | hp
    · rw [hc.neg hn, map_zero]
    · have hz := h homogeneous_one (hne.trans_eq h0)
      rw [realPairing_one] at hz
      rw [← hc.constant h0, pairing_coeff, hz, mul_zero]
    · obtain ⟨x, hx, rfl⟩ := inputMap_surjective_pos A G c hc hp
      exact h hx hne
  · intro hf e z hz hne
    exact pairing_orthogonal A G hf (inputMap_homogeneous A G hz) hne

/-- Exactly the slotwise A-linear real cochains in weight n are represented
by split polynomials of that weight. This includes the empty word. -/
theorem geometric_cochain_iff (n : ℕ) (L : Split ℝ G →ₗ[ℝ] A) :
    (∃! f : piece A (duals A G) n, realPairing A G f.val = L) ↔
      (∀ (v w : List (Σ i, G i)) i (a : A) (x : G i),
        L (wordValue ℝ (v ++ ⟨i, a • x⟩ :: w)) = a • L (wordValue ℝ (v ++ ⟨i, x⟩ :: w))) ∧
      (∀ {e z}, Homogeneous ℝ G e z → (n : ℤ) ≠ e → L z = 0) := by
  constructor
  · rintro ⟨f, rfl, _⟩
    have h : ∃! y, realPairing A G y = realPairing A G f.val :=
      ⟨f.val, rfl, fun _ he => realPairing_injective A G he⟩
    exact ⟨((realPairing_iff A G _).mp h).1, (realPairing_weight A G).mpr f.property⟩
  · rintro ⟨hs, hw⟩
    have h : ∃! y, realPairing A G y = L :=
      (realPairing_iff A G L).mpr ⟨hs, n, fun he hz => hw hz he.ne⟩
    obtain ⟨y, rfl, hy⟩ := h
    exact ⟨⟨y, (realPairing_weight A G).mp hw⟩, rfl, fun z hz => Subtype.ext (hy z.val hz)⟩

end GlobalResolutions.Kernel.CE
