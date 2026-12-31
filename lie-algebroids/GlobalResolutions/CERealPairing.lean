module

public import GlobalResolutions.CERealInput
public import GlobalResolutions.CEPerfectPairing

@[expose] public section

/-!
# Which real cochains come from the split algebra?

Slotwise A-linearity gives a unique lift to the input algebra over A.
A separate upper bound on each cochain's weight characterizes the
polynomial part of the dual.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] [Algebra ℝ A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ i, Module ℝ (G i)] [∀ i, IsScalarTower ℝ A (G i)]

def realPairing : Split A (duals A G) →ₗ[A] Split ℝ G →ₗ[ℝ] A where
  toFun f := ((pairing A G f).restrictScalars ℝ).comp (inputMap A G).toLinearMap
  map_add' f g := by
    apply LinearMap.ext
    exact fun z => LinearMap.map_add₂ (pairing A G) f g (inputMap A G z)
  map_smul' a f := by
    apply LinearMap.ext
    exact fun z => LinearMap.map_smul₂ (pairing A G) a f (inputMap A G z)

theorem realPairing_apply (f : Split A (duals A G)) (z : Split ℝ G) :
    realPairing A G f z = pairing A G f (inputMap A G z) := rfl

theorem realPairing_one (f : Split A (duals A G)) :
    realPairing A G f 1 = constantTerm A (duals A G) f := by
  rw [realPairing_apply, map_one, pairing_one]

theorem realPairing_symbol (i) (l : duals A G i) (x : G i) :
    realPairing A G (symbol A (duals A G) i l) (symbol ℝ G i x) = normSign i • l x := by
  rw [realPairing_apply, inputMap_symbol, pairing_symbol]

variable [∀ i, Module.Finite A (G i)] [∀ i, Module.Projective A (G i)]

theorem realPairing_injective : Function.Injective (realPairing A G) := by
  intro f g h
  apply (normalizedDual A G).injective
  apply Subtype.ext
  apply word_ext A G A
  intro w
  change pairing A G f (wordValue A w) = pairing A G g (wordValue A w)
  rw [← inputMap_wordValue, ← realPairing_apply, ← realPairing_apply, h]

theorem realPairing_iff (L : Split ℝ G →ₗ[ℝ] A) :
    (∃! f, realPairing A G f = L) ↔
      (∀ (v w : List (Σ i, G i)) i (a : A) (x : G i),
        L (wordValue ℝ (v ++ ⟨i, a • x⟩ :: w)) = a • L (wordValue ℝ (v ++ ⟨i, x⟩ :: w))) ∧
      ∃ n : ℕ, ∀ {d z}, (n : ℤ) < d → Homogeneous ℝ G d z → L z = 0 := by
  constructor
  · rintro ⟨f, rfl, _⟩
    obtain ⟨n, hn⟩ := (normalizedDual A G f).property
    refine ⟨?_, n, fun hd hz => hn hd (inputMap_homogeneous A G hz)⟩
    intro v w i a x
    rw [realPairing_apply, realPairing_apply, inputMap_wordValue, inputMap_wordValue]
    exact (wordLaw_of_linear A G A (pairing A G f)).smul v w i a x
  · rintro ⟨hL, n, hn⟩
    obtain ⟨F, hF, _⟩ := (geometric_lift_iff A G A L).mpr hL
    have hb : F ∈ finiteDual A G := by
      refine ⟨n, ?_⟩
      intro d z hd hz
      obtain ⟨y, hy, rfl⟩ := inputMap_surjective_pos A G z hz (by omega)
      rw [hF, hn hd hy]
    obtain ⟨f, hf⟩ := (normalizedDual A G).surjective ⟨F, hb⟩
    have h : realPairing A G f = L := by
      apply LinearMap.ext
      intro z
      rw [realPairing_apply, ← normalizedDual_apply, hf]
      exact hF z
    exact ⟨f, h, fun g hg => realPairing_injective A G (hg.trans h.symm)⟩

end GlobalResolutions.Kernel.CE
