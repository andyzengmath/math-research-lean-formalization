module

public import GlobalResolutions.CEConvolution

@[expose] public section

/-!
# The grading and the two signs in convolution
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

/-- Concentration in one weight is a condition on the functional itself. -/
def InWeight (d : ℤ) (L : finiteDual A G) : Prop :=
  ∀ {e c}, Homogeneous A G e c → d ≠ e → L.val c = 0

variable [Algebra ℝ A] [∀ i, Module.Finite A (G i)] [∀ i, Module.Projective A (G i)]

theorem convolutionEquiv_weight {d : ℤ} {f : Split A (duals A G)} :
    InWeight A G d (convolutionEquiv A G f) ↔ Homogeneous A (duals A G) d f := by
  constructor
  · intro h
    let u := projectPiece A (duals A G) d f
    have he : u.val = f := by
      apply (normalizedDual A G).injective
      apply Subtype.ext
      apply LinearMap.ext
      intro c
      change pairing A G u.val c = pairing A G f c
      induction c using (grading A G).grade.induction with
      | add x y hx hy => rw [map_add, hx, hy, map_add]
      | hom e c hc =>
        have hc' := (mem_grading A G).mp hc
        by_cases hd : d = e
        · subst e
          exact onPieces_projectPiece (pairing A G) (pairing_orthogonal A G)
            f (⟨c, hc'⟩ : piece A G d)
        · exact (pairing_orthogonal A G ((mem_piece A _).mp u.property) hc' hd).trans
            (h hc' hd).symm
    rw [← he]
    exact u.property
  · intro hf e c hc h
    exact pairing_orthogonal A G hf hc h

theorem convolution_weight {p q : ℤ} {L K : finiteDual A G}
    (hL : InWeight A G p L) (hK : InWeight A G q K) :
    letI := convolutionRing A G
    InWeight A G (p + q) (L * K) := by
  let _ := convolutionRing A G
  let _ := convolutionAlgebra A G
  obtain ⟨f, rfl⟩ := (convolutionEquiv A G).surjective L
  obtain ⟨g, rfl⟩ := (convolutionEquiv A G).surjective K
  rw [← map_mul, convolutionEquiv_weight]
  exact ((convolutionEquiv_weight A G).mp hL).mul ((convolutionEquiv_weight A G).mp hK)

theorem convolution_weight_formula {q : ℤ} (L K : finiteDual A G)
    (hK : InWeight A G q K) {n : ℕ} (w : Fin n → Σ i, G i) :
    letI := convolutionRing A G
    (L * K).val (word A w) = ∑ c : Fin n → Bool,
      (koszul (cross w c) * koszul (q * leftWt w c)) •
        (L.val (leftWord A w c) * K.val (rightWord A w c)) := by
  let _ := convolutionRing A G
  rw [convolution_mul_word, shuffleValue]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [koszul_add]
  by_cases he : q = rightWt w c
  · rw [he]
  · rw [hK (homogeneous_rightWord A w c) he, mul_zero, zsmul_zero, zsmul_zero]

end GlobalResolutions.Kernel.CE
