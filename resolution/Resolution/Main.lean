module

public import Resolution.Projective
public import Resolution.Realization

/-!
# Relative graded resolutions and normal-model realization

The two main theorems on homogeneous normal models. Under (H-real), a homogeneous matrix with smooth
coefficients has a relative graded resolution (Theorem 4.3 of the paper). In normal codimension at
most three this resolution stays exact over smooth functions, with unchanged matrices, and the
smooth image has projective dimension at most `c - 1` (Theorem 7.2 of the paper).
-/

@[expose] public section

noncomputable section

open Filter Topology MvPolynomial TopologicalSpace
open scoped ContDiff Matrix TensorProduct

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c m n q : ℕ} {V V' V'' : Opens E}
  {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ}

/-- Two successive differentials of a fibrewise exact complex have product zero. -/
theorem GradedComplex.d_mul_d (K : GradedComplex V c) (ex : ∀ s, K.FibreExact s) (i : ℕ) :
    K.d i * K.d (i + 1) = 0 :=
  mul_eq_zero_of_exact fun s ↦ ex s i

/-- If a complex that starts with `A` is exact over smooth germs, then the smooth image of `A` is
the base change of its polynomial image. -/
theorem GradedComplex.StartsWith.comparison_injective {K : GradedComplex V c}
    {A : Matrix (Fin m) (Fin n) (Poly V c)} (st : K.StartsWith w₀ w₁ A)
    (zero : K.d 0 * K.d 1 = 0) {s : V} {y : Coord c} (ex : K.SmoothExact s y) :
    Function.Injective (comparison A s y) := by
  obtain ⟨e₀, e₁, -, -, h⟩ := st
  obtain rfl : A = (K.d 0).submatrix e₀ e₁ := Matrix.ext fun a b ↦ (h a b).symm
  refine Resolution.comparison_injective (B := (K.d 1).submatrix e₁ id) ?_ fun z ↦ ?_
  · rw [Matrix.submatrix_mul_equiv, zero]
    rfl
  · have shift : ∀ x, ((K.d 1).submatrix e₁ id).map (toGerm s y) *ᵥ x =
        ((K.d 1).map (toGerm s y) *ᵥ x) ∘ e₁ := fun _ ↦ rfl
    rw [← Matrix.submatrix_map, Matrix.submatrix_mulVec_equiv]
    refine Iff.trans ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz]; rfl⟩ ((ex 0 (z ∘ e₁.symm)).trans ?_)
    · exact e₀.surjective.injective_comp_right hz
    · exact exists_congr fun x ↦ by
        rw [shift]
        exact (Equiv.eq_comp_symm e₁ _ _).trans Iff.rfl

/-- Matrices with the same fibre images have the same smooth image near every point. -/
theorem imageAt_le_of_range_le {A : Matrix (Fin m) (Fin n) (Poly V c)}
    {B : Matrix (Fin m) (Fin q) (Poly V c)} (hA : Homogeneous w₀ w₁ A) (h : HReal w₁ A)
    (le : ∀ s : V, LinearMap.range (B.map (fibre s)).mulVecLin ≤
      LinearMap.range (A.map (fibre s)).mulVecLin) (s : V) (y : Coord c) :
    imageAt B s y ≤ imageAt A s y := by
  have solve (j : Fin q) : ∃ u : Fin n → Poly V c, A *ᵥ u = B.col j := by
    refine exists_lift hA h _ fun s ↦ ?_
    obtain ⟨u, hu⟩ := le s ⟨Pi.single j 1, rfl⟩
    refine ⟨u, hu.trans ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    rfl
  choose u hu using solve
  have eq : B = A * (Matrix.of u)ᵀ := by
    ext1 a j
    exact (congrFun (hu j) a).symm
  rintro _ ⟨x, rfl⟩
  refine ⟨((Matrix.of u)ᵀ.map (toGerm s y)) *ᵥ x, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← eq]
  rfl

/-- **Relative graded resolution** (Theorem 4.3). Under (H-real), a homogeneous matrix with smooth
coefficients is, near each parameter, the first differential of a complex of graded free modules
with at most `c + 1` terms after its target. The complex is exact over polynomials with smooth
coefficients and in every real fibre. -/
theorem relative_graded_resolution (hc : 1 ≤ c) (A : Matrix (Fin m) (Fin n) (Poly V c))
    (hA : Homogeneous w₀ w₁ A) (h : HReal w₁ A) (s₀ : V) :
    ∃ (V' : Opens E) (le : V' ≤ V), (s₀ : E) ∈ V' ∧ ∃ K : GradedComplex V' c,
      K.StartsWith w₀ w₁ (A.map (shrink le)) ∧ K.length ≤ c + 1 ∧ K.PolynomialExact ∧
        ∀ s, K.FibreExact s := by
  obtain ⟨V', le, hs, K, st, len, ex⟩ := exists_relative_resolution hc hA h s₀
  exact ⟨V', le, hs, K, st, by lia, K.polynomialExact ex, ex⟩

/-- Restriction to smaller parameter sets is transitive. -/
theorem map_shrink_shrink (le : V' ≤ V) (le' : V'' ≤ V') (A : Matrix (Fin m) (Fin n) (Poly V c)) :
    (A.map (shrink le)).map (shrink le') = A.map (shrink (le'.trans le)) := by
  ext1 a b
  refine MvPolynomial.ext _ _ fun k ↦ ?_
  simp only [Matrix.map_apply, coeff_shrink]
  rfl

/-- The restriction of a homogeneous matrix to a smaller parameter set is homogeneous. -/
theorem Homogeneous.shrink {A : Matrix (Fin m) (Fin n) (Poly V c)} (hA : Homogeneous w₀ w₁ A)
    (le : V' ≤ V) : Homogeneous w₀ w₁ (A.map (shrink le)) :=
  hA.map _

/-- **Normal-model realization** (Theorem 7.2). Let `A` be a homogeneous matrix of polynomials in
`1 ≤ c ≤ 3` normal variables with smooth coefficients on `V`, and assume (H-real). Near each
`s₀ ∈ V`:

* `A` is the first differential of a finite graded complex with at most `c + 1` terms after its
  target, which is exact over polynomials with smooth coefficients, in every real fibre, and,
  with unchanged matrices, over smooth germs at every point of the tube;
* the smooth image of `A` has a resolution with at most `c` terms;
* at every point of the tube, the stalk of the smooth image has projective dimension at most
  `c - 1`;
* over every smaller open set, the smooth image is the base change of the polynomial image. -/
theorem normal_model_realization [FiniteDimensional ℝ E] (hc : 1 ≤ c) (hc' : c ≤ 3)
    (A : Matrix (Fin m) (Fin n) (Poly V c)) (hA : Homogeneous w₀ w₁ A) (h : HReal w₁ A) (s₀ : V) :
    ∃ (V' : Opens E) (le : V' ≤ V), (s₀ : E) ∈ V' ∧
      (∃ K : GradedComplex V' c, K.StartsWith w₀ w₁ (A.map (shrink le)) ∧ K.length ≤ c + 1 ∧
        K.PolynomialExact ∧ (∀ s, K.FibreExact s) ∧ ∀ s y, K.SmoothExact s y) ∧
      (∃ (q : ℕ) (w : Fin q → ℤ) (B : Matrix (Fin m) (Fin q) (Poly V' c)) (K : GradedComplex V' c),
        K.StartsWith w₀ w B ∧ K.length ≤ c ∧ (∀ s y, K.SmoothExact s y) ∧
          ∀ s y, imageAt B s y = imageAt (A.map (shrink le)) s y) ∧
      (∀ (s : V') (y : Coord c), ProjectiveDimensionLE (A.map (shrink le)) s y (c - 1)) ∧
      ∀ (U : Opens E) (le' : U ≤ V') (s : U) (y : Coord c),
        Function.Injective (comparison (A.map (shrink (le'.trans le))) s y) ∧
          LinearMap.range (comparison (A.map (shrink (le'.trans le))) s y) =
            imageAt (A.map (shrink (le'.trans le))) s y := by
  obtain ⟨V₁, le₁, h₁, K, st, len, ex⟩ := exists_relative_resolution hc hA h s₀
  obtain ⟨V₂, le₂, h₂, q, w, B, hB, hB', range, min⟩ : ∃ (V₂ : Opens E) (le₂ : V₂ ≤ V)
      (h₂ : (s₀ : E) ∈ V₂) (q : ℕ) (w : Fin q → ℤ) (B : Matrix (Fin m) (Fin q) (Poly V₂ c)),
      Homogeneous w₀ w B ∧ HReal w B ∧ (∀ s : V₂, LinearMap.range (B.map (fibre s)).mulVecLin =
        LinearMap.range ((A.map (shrink le₂)).map (fibre s)).mulVecLin) ∧
          Minimal (B.map (fibre (⟨s₀, h₂⟩ : V₂))) := by
    obtain ⟨V₂, le₂, h₂, q, w, g, hg, hB, range, min⟩ := exists_minimal_family hA h s₀
    exact ⟨V₂, le₂, h₂, q, w, _, (hA.shrink le₂).mul (hg.map _), hB, range, min⟩
  obtain ⟨V₃, le₃, h₃, L, stL, lenL, exL⟩ :=
    exists_minimal_resolution hc hB hB' ⟨s₀, h₂⟩ min (j := 0) (k := c - 1) trivial (by lia)
  have le : V₁ ⊓ V₃ ≤ V := inf_le_left.trans le₁
  have stK := st.shrink (inf_le_left : V₁ ⊓ V₃ ≤ V₁)
  have stL' := stL.shrink (inf_le_right : V₁ ⊓ V₃ ≤ V₃)
  rw [map_shrink_shrink] at stK stL'
  have exK : ∀ s, (K.shrink (inf_le_left : V₁ ⊓ V₃ ≤ V₁)).FibreExact s := fun s ↦ (ex _).shrink _
  have exL' : ∀ s, (L.shrink (inf_le_right : V₁ ⊓ V₃ ≤ V₃)).FibreExact s :=
    fun s ↦ (exL _).shrink _
  have same (s : (V₁ ⊓ V₃ : Opens E)) :
      LinearMap.range ((B.map (shrink (inf_le_right.trans le₃))).map (fibre s)).mulVecLin =
        LinearMap.range ((A.map (shrink le)).map (fibre s)).mulVecLin := by
    have := range ⟨s.1, le₃ s.2.2⟩
    rw [map_fibre_shrink] at this ⊢
    rw [map_fibre_shrink]
    exact this
  have image (s : (V₁ ⊓ V₃ : Opens E)) (y : Coord c) :
      imageAt (B.map (shrink (inf_le_right.trans le₃))) s y = imageAt (A.map (shrink le)) s y :=
    le_antisymm (imageAt_le_of_range_le (hA.shrink le) (h.shrink le) (fun s ↦ (same s).le) s y)
      (imageAt_le_of_range_le (hB.shrink _) (hB'.shrink _) (fun s ↦ (same s).ge) s y)
  refine ⟨V₁ ⊓ V₃, le, ⟨h₁, h₃⟩, ⟨_, stK, ?_, GradedComplex.polynomialExact _ exK, exK,
    GradedComplex.smoothExact hc hc' _ exK⟩, ⟨q, w, _, _, stL', ?_,
    GradedComplex.smoothExact hc hc' _ exL', image⟩, fun s y ↦ ?_,
    fun U le' s y ↦ ⟨?_, range_comparison _ s y⟩⟩
  · exact len.trans (by lia)
  · exact lenL.trans (by lia)
  · exact ((GradedComplex.projectiveDimensionLE _ (GradedComplex.smoothExact hc hc' _ exL' s y)
      (lenL.trans (by lia))).of_startsWith stL').of_imageAt_eq (image s y)
  · have stU := stK.shrink le'
    rw [map_shrink_shrink] at stU
    have exU : ∀ s, ((K.shrink (inf_le_left : V₁ ⊓ V₃ ≤ V₁)).shrink le').FibreExact s :=
      fun s ↦ (exK _).shrink _
    exact stU.comparison_injective (GradedComplex.d_mul_d _ exU 0)
      (GradedComplex.smoothExact hc hc' _ exU s y)

end Resolution
