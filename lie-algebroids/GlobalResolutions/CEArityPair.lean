module

public import GlobalResolutions.CESymmetricPowers
public import GlobalResolutions.CEPairingArity

@[expose] public section

/-!
# A perfect pairing on each symmetric-power component
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

private theorem pairing_projection_word (k : ℕ)
    (v : List (Σ i, duals A G i)) (w : List (Σ i, G i)) :
    pairing A G (arityProjection A (duals A G) k (wordValue A v)) (wordValue A w) =
      pairing A G (wordValue A v) (arityProjection A G k (wordValue A w)) := by
  rw [arityProjection_word, arityProjection_word]
  by_cases h : v.length = w.length
  · rw [h]
    split
    · rfl
    · rw [LinearMap.map_zero₂, map_zero]
  · split <;> split <;> simp only [pairing_arity_ne A G v w h, map_zero, LinearMap.zero_apply]

theorem pairing_arityProjection (k : ℕ) (f : Split A (duals A G)) (c : Split A G) :
    pairing A G (arityProjection A (duals A G) k f) c =
      pairing A G f (arityProjection A G k c) := by
  revert c
  refine word_induction A (duals A G) (fun g => ∀ c,
    pairing A G (arityProjection A (duals A G) k g) c =
      pairing A G g (arityProjection A G k c)) ?_ ?_ ?_ f
  · intro v
    exact fun c => LinearMap.congr_fun
      (word_ext A G A (L := pairing A G (arityProjection A (duals A G) k (wordValue A v)))
        (K := (pairing A G (wordValue A v)).comp (arityProjection A G k))
        (pairing_projection_word A G k v)) c
  · intro a x hx c
    rw [map_smul, LinearMap.map_smul₂, hx, LinearMap.map_smul₂]
  · intro x y hx hy c
    rw [map_add, LinearMap.map_add₂, hx, hy, LinearMap.map_add₂]

variable [Algebra ℝ A] [∀ i, Module.Finite A (G i)] [∀ i, Module.Projective A (G i)]

theorem gradedPair_arityPart (n k : ℕ) (f : piece A (duals A G) n) (c : piece A G n) :
    gradedPair A G n (arityPart A (duals A G) n k f) c =
      gradedPair A G n f (arityPart A G n k c) :=
  pairing_arityProjection A G k f.val c.val

/-- The restriction of the weightwise perfect pairing to the two symmetric
powers of one arity is itself perfect. -/
def arityPair (n k : ℕ) :
    aritySpace A (duals A G) n k ≃ₗ[A] (aritySpace A G n k →ₗ[A] A) :=
  LinearEquiv.ofBijective ((onPieces (pairing A G) n).domRestrict₁₂
    (aritySpace A (duals A G) n k) (aritySpace A G n k)) (by
      constructor
      · intro f g h
        apply Subtype.ext
        apply (gradedPair A G n).injective
        apply LinearMap.ext
        intro c
        rw [← (mem_aritySpace A _ n k).mp f.property,
          ← (mem_aritySpace A _ n k).mp g.property, gradedPair_arityPart, gradedPair_arityPart]
        exact LinearMap.congr_fun h (⟨arityPart A G n k c, ⟨c, rfl⟩⟩ : aritySpace A G n k)
      · intro L
        let p : piece A G n →ₗ[A] aritySpace A G n k := (arityPart A G n k).rangeRestrict
        obtain ⟨f, hf⟩ := (gradedPair A G n).surjective (L.comp p)
        refine ⟨⟨arityPart A (duals A G) n k f, ⟨f, rfl⟩⟩, ?_⟩
        apply LinearMap.ext
        intro c
        change gradedPair A G n (arityPart A (duals A G) n k f) c.val = L c
        rw [gradedPair_arityPart, (mem_aritySpace A G n k).mp c.property, hf, LinearMap.comp_apply]
        exact congrArg L (Subtype.ext ((mem_aritySpace A G n k).mp c.property)))

theorem arityPair_apply (n k : ℕ)
    (f : aritySpace A (duals A G) n k) (c : aritySpace A G n k) :
    arityPair A G n k f c = pairing A G f.val.val c.val.val := rfl

end GlobalResolutions.Kernel.CE
