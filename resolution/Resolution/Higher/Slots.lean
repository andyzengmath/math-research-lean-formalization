module

public import Resolution.Higher.Grading
public import Resolution.Higher.Lifting

/-!
# The weights of operations with polynomial coefficients

Let `F` and `F'` be finite complexes of free modules over a polynomial ring, and let the elements of
their frames have integer weights. An operation is a multilinear map with inputs in the terms
`Fᵢ₊₁` and values in the terms `F'ᵢ₊₁`. Its coefficients, the coefficients of the frame elements in
its values on frame elements, are polynomials. The operation has the weight `v` if and only if the
coefficient of a frame element of weight `w'` in the value on frame elements of the weights
`w₁, …, wₙ` is homogeneous of degree `v + w₁ + ⋯ + wₙ - w'`
(`FreeComplex.hasWeight_iff_degree_eq`).

The projection `π_v` of Section 8 of the paper replaces every coefficient by its component of this
degree (`FreeComplex.coeff_weightProj_nary`). It is the map `weightProj` for the weights of the
complexes; it is linear, idempotent (`weightProj_weightProj_self`), and the projections to different
weights are orthogonal (`weightProj_weightProj_of_ne`).

* `FreeComplex.finsum_weightProj`: only finitely many components of an operation are nonzero, and
  the operation is their sum.
* `FreeComplex.weightProj_differential`, `FreeComplex.commutator_coder_weightProj`: the projections
  commute with the differential `W ↦ [Q⁽⁰⁾, W]` if the matrices of the complexes are homogeneous.
* `FreeComplex.weightProj_root`, `FreeComplex.anchor_weightProj_apply`: they commute with the root
  map, which is the composition with the anchor.
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym
open scoped Matrix

namespace Resolution

/-! ### The components of polynomials and of vectors -/

section Components

variable {k S : Type} [CommRing k] [CommRing S] [Algebra k S] {c n : ℕ}

/-- The component of degree `d` of a polynomial consists of its terms of degree `d`. -/
theorem coeff_decompose_polyPiece (P : MvPolynomial (Fin c) S) (d : ℤ) (l : Fin c →₀ ℕ) :
    (decompose (polyPiece k S c) P d : MvPolynomial (Fin c) S).coeff l =
      if (l.degree : ℤ) = d then P.coeff l else 0 := by
  induction P using Decomposition.inductionOn (polyPiece k S c) with
  | zero => simp
  | add P Q hP hQ =>
    rw [decompose_add, DirectSum.add_apply, Submodule.coe_add, AddMonoidAlgebra.coeff_add,
      _root_.add_apply, hP, hQ, AddMonoidAlgebra.coeff_add, _root_.add_apply]
    split_ifs
    exacts [rfl, add_zero 0]
  | @homogeneous e P =>
    have zero (h : (l.degree : ℤ) ≠ e) : (P : MvPolynomial (Fin c) S).coeff l = 0 := by
      by_contra h'
      exact h (P.2 l h')
    obtain rfl | h := eq_or_ne e d
    · rw [decompose_of_mem_same _ P.2]
      split_ifs with hl
      exacts [rfl, zero hl]
    · rw [decompose_of_mem_ne _ P.2 h, AddMonoidAlgebra.coeff_zero, _root_.zero_apply]
      split_ifs with hl
      exacts [(zero (by omega)).symm, rfl]

/-- The component of weight `d` of a vector consists of the components of degree `d - w b` of its
entries. -/
theorem decompose_vecPiece_apply (w : Fin n → ℤ) (x : Fin n → MvPolynomial (Fin c) S) (d : ℤ)
    (b : Fin n) : (decompose (vecPiece k w) x d : Fin n → MvPolynomial (Fin c) S) b =
      decompose (polyPiece k S c) (x b) (d - w b) := by
  have h := map_degCut_eq (𝒳 := vecPiece k w) (𝒴 := polyPiece k S c) (m := -w b)
    (f := LinearMap.proj (R := k) b) (fun _ _ hx ↦ mem_vecPiece.1 hx b) d x
  rwa [degCut_eq, degCut_eq, ← sub_eq_add_neg] at h

end Components

namespace FreeComplex

variable {k S : Type} [CommRing k] [CommRing S] [Algebra k S] {c : ℕ}
  {F F' : FreeComplex (MvPolynomial (Fin c) S)} {w : ∀ i, Fin (F.rank i) → ℤ}
  {w' : ∀ i, Fin (F'.rank i) → ℤ}

/-- The component of weight `d` of an element consists of the components of degree `d - w` of the
coefficients of the frame elements of weight `w`. -/
theorem coeff_decompose_weightPart (x : F.Total) (d : ℤ) (i : ℕ) (b : Fin (F.rank (i + 1)))
    (l : Fin c →₀ ℕ) : ((decompose (F.weightPart w k) x d : F.Total) i b).coeff l =
      if (l.degree : ℤ) = d - w (i + 1) b then (x i b).coeff l else 0 := by
  have h := map_decompose_of_homog (𝒳 := F.weightPart w k) (𝒴 := vecPiece k (w (i + 1)))
    (f := LinearMap.proj (R := k) i) (fun _ _ hx ↦ hx i trivial) x d
  rw [LinearMap.proj_apply, LinearMap.proj_apply] at h
  rw [h, decompose_vecPiece_apply, coeff_decompose_polyPiece]

/-! ### Operations on frame elements -/

section Frame

variable {R : Type} [CommRing R] [Algebra k R] {F : FreeComplex R}
  {N : Type*} [AddCommGroup N] [Module k N] [Module R N]

/-- The elements of the frame of `Fᵢ₊₁` have the degree `-(i + 1)`. -/
theorem frameElement_mem_gr (x : Σ i, Fin (F.rank (i + 1))) :
    F.frameElement x ∈ (F.gradedModule k).gr (-(x.1 + 1)) :=
  fun i hi ↦ Pi.single_eq_of_ne (by omega) _

/-- A multilinear map that vanishes on the words with `n` letters from the frame vanishes on all
words with `n` letters. -/
theorem eq_zero_of_frame {n : ℕ} {m : ℤ} {f : GSym (F.gradedModule k).gr →ₗ[k] N}
    (hf : IsLin (F.gradedModule k) m f)
    (zero : ∀ x : Fin n → Σ i, Fin (F.rank (i + 1)),
      nary (F.gradedModule k).gr f (fun j ↦ F.frameElement (x j)) = 0)
    {c : GSym (F.gradedModule k).gr} (hc : c ∈ ar (F.gradedModule k).gr n) : f c = 0 := by
  refine eq_zero_of_nary (fun x h ↦ ?_) hc
  clear h hc c
  induction n generalizing m f with
  | zero => exact (congrArg _ (Subsingleton.elim _ _)).trans (zero Fin.elim0)
  | succ n ih =>
    rw [nary, List.ofFn_succ, List.prod_cons]
    generalize x 0 = y
    have hy : y ∈ Submodule.span R (Set.range F.frameElement) :=
      F.sum_smul_frameElement y ▸ sum_mem fun _ _ ↦ sum_mem fun _ _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y, rfl⟩ := hy
      exact ih (hf.curry (frameElement_mem_gr y)) (fun z ↦ by
        simpa [nary, List.ofFn_succ] using zero (Fin.cons y z)) fun j ↦ x j.succ
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, add_mul, map_add, hy, hz, add_zero]
    | smul a y _ hy => rw [hf (Cdga.mem_ofComm_gr.2 (.inl rfl)), hy, smul_zero, smul_zero]

/-- Two multilinear maps are equal if they agree on the words in the elements of the frame. -/
theorem hom_ext_frame {m : ℤ} {f g : GSym (F.gradedModule k).gr →ₗ[k] N}
    (hf : IsLin (F.gradedModule k) m f) (hg : IsLin (F.gradedModule k) m g)
    (eq : ∀ (n : ℕ) (x : Fin n → Σ i, Fin (F.rank (i + 1))),
      nary (F.gradedModule k).gr f (fun j ↦ F.frameElement (x j)) =
        nary (F.gradedModule k).gr g (fun j ↦ F.frameElement (x j))) : f = g := by
  have h : IsLin (F.gradedModule k) m (f - g) := fun _ _ ha x c ↦ by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, hf ha, hg ha, smul_sub, smul_sub]
  refine hom_ext_ar fun n c hc ↦ sub_eq_zero.1 ?_
  exact eq_zero_of_frame h (fun x ↦ sub_eq_zero.2 (eq n x)) hc

end Frame

/-- The weight of a frame element of `Fᵢ₊₁` is given by `w (i + 1)`. -/
theorem frameElement_mem_weightPart (x : Σ i, Fin (F.rank (i + 1))) :
    F.frameElement x ∈ F.weightPart w k (w (x.1 + 1) x.2) := by
  refine mem_weightPart.2 fun i b l hl ↦ ?_
  obtain rfl | hi := eq_or_ne i x.1
  · obtain rfl | hb := eq_or_ne b x.2
    · by_contra h
      refine hl ?_
      rw [frameElement, Pi.single_eq_same, Pi.single_eq_same, MvPolynomial.coeff_one, ite_eq_right]
      rintro rfl
      simp at h
    · simp [frameElement, hb] at hl
  · simp [frameElement, hi] at hl

theorem prod_frameElement_mem_wordWeight {n : ℕ} (x : Fin n → Σ i, Fin (F.rank (i + 1))) :
    (List.ofFn fun j ↦ ι (F.gradedModule k).gr (F.frameElement (x j))).prod ∈
      wordWeight (F.gradedModule k).gr (F.weightPart w k) (∑ j, w ((x j).1 + 1) (x j).2) := by
  induction n with
  | zero => simpa using one_mem_wordWeight
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact ι_mul_mem_wordWeight (F.compatible_weightPart w) (frameElement_mem_weightPart (x 0))
      (ih fun j ↦ x j.succ)

/-- The coefficients of an operation of weight `v` on frame elements are homogeneous polynomials.
The coefficient of a frame element has the degree `v + ∑ w - w'`, where the sum is over the weights
of the inputs and `w'` is the weight of the frame element. It vanishes if this number is
negative. -/
theorem degree_eq_of_hasWeight {v : ℤ} {f : GSym (F.gradedModule k).gr →ₗ[k] F'.Total}
    (hf : HasWeight (F.gradedModule k).gr (F.weightPart w k) (F'.weightPart w' k) v f) {n : ℕ}
    (x : Fin n → Σ i, Fin (F.rank (i + 1))) (i : ℕ) (b : Fin (F'.rank (i + 1))) {l : Fin c →₀ ℕ}
    (hl : (nary (F.gradedModule k).gr f (fun j ↦ F.frameElement (x j)) i b).coeff l ≠ 0) :
    (l.degree : ℤ) = v + ∑ j, w ((x j).1 + 1) (x j).2 - w' (i + 1) b := by
  rw [add_comm v]
  exact mem_weightPart.1 (hf _ _ (prod_frameElement_mem_wordWeight x)) i b l hl

/-- **The projection to the weight `v`.** The coefficient of a frame element of weight `w'` in the
value of `π_v f` on frame elements is the component of degree `v + ∑ w - w'` of the coefficient of
`f`, where the sum is over the weights of the inputs. -/
theorem coeff_weightProj_nary (v : ℤ) (f : GSym (F.gradedModule k).gr →ₗ[k] F'.Total) {n : ℕ}
    (x : Fin n → Σ i, Fin (F.rank (i + 1))) (i : ℕ) (b : Fin (F'.rank (i + 1)))
    (l : Fin c →₀ ℕ) :
    (nary (F.gradedModule k).gr (weightProj (F.compatible_weightPart w) (F'.weightPart w' k) v f)
      (fun j ↦ F.frameElement (x j)) i b).coeff l =
      if (l.degree : ℤ) = v + ∑ j, w ((x j).1 + 1) (x j).2 - w' (i + 1) b then
        (nary (F.gradedModule k).gr f (fun j ↦ F.frameElement (x j)) i b).coeff l else 0 := by
  rw [nary, weightProj_apply _ (prod_frameElement_mem_wordWeight x), coeff_decompose_weightPart,
    add_comm v]
  rfl

/-! ### The sum of the components -/

/-- The weights of the total module are compatible with the degrees of the terms and with the
degrees of the polynomials. -/
theorem isWeightedModule_weightPart (F : FreeComplex (MvPolynomial (Fin c) S))
    (w : ∀ i, Fin (F.rank i) → ℤ) :
    IsWeightedModule (polyPiece k S c) (F.gradedModule k) (F.weightPart w k) where
  compatible := F.compatible_weightPart w
  smul_mem {d e P x} hP hx := by
    simp only [weightPart, Submodule.mem_pi, Set.mem_univ, true_imp_iff, mem_vecPiece] at hx ⊢
    intro i b
    have := mul_mem_polyPiece hP (hx i b)
    rwa [show d + (e - w (i + 1) b) = d + e - w (i + 1) b by ring] at this

/-- Every polynomial is a sum of homogeneous polynomials. -/
theorem ofComm_gr_le_iSup_polyPiece (i : ℤ) : (Cdga.ofComm k (MvPolynomial (Fin c) S)).gr i ≤
    ⨆ d, (Cdga.ofComm k (MvPolynomial (Fin c) S)).gr i ⊓ polyPiece k S c d := fun P hP ↦ by
  classical
  rcases Cdga.mem_ofComm_gr.1 hP with rfl | rfl
  · rw [← DirectSum.sum_support_decompose (polyPiece k S c) P]
    exact sum_mem fun d _ ↦ Submodule.mem_iSup_of_mem d
      ⟨Cdga.mem_ofComm_gr.2 (.inl rfl), SetLike.coe_mem _⟩
  · exact zero_mem _

/-- The components of a multilinear operation are multilinear. -/
theorem isLin_weightProj {m : ℤ} {f : GSym (F.gradedModule k).gr →ₗ[k] F'.Total}
    (hf : IsLin (F.gradedModule k) m f) (v : ℤ) : IsLin (F.gradedModule k) m
      (weightProj (F.compatible_weightPart w) (F'.weightPart w' k) v f) :=
  Resolution.isLin_weightProj (𝓦 := F.gradedModule k) (𝒰 := F.weightPart w k)
    (𝒩 := F'.weightPart w' k) (𝒜 := polyPiece k S c) (F.compatible_weightPart w)
    ofComm_gr_le_iSup_polyPiece (fun hP hx ↦ (F.isWeightedModule_weightPart w).smul_mem hP hx)
    (fun hP hx ↦ (F'.isWeightedModule_weightPart w').smul_mem hP hx) hf v

/-- **The weight of an operation.** A multilinear operation has the weight `v` if and only if its
coefficients on frame elements are homogeneous polynomials of the degrees `v + ∑ w - w'`, where the
sum is over the weights of the inputs and `w'` is the weight of the frame element in the value. -/
theorem hasWeight_iff_degree_eq {m v : ℤ} {f : GSym (F.gradedModule k).gr →ₗ[k] F'.Total}
    (hf : IsLin (F.gradedModule k) m f) :
    HasWeight (F.gradedModule k).gr (F.weightPart w k) (F'.weightPart w' k) v f ↔
      ∀ (n : ℕ) (x : Fin n → Σ i, Fin (F.rank (i + 1))) (i : ℕ) (b : Fin (F'.rank (i + 1)))
        (l : Fin c →₀ ℕ),
        (nary (F.gradedModule k).gr f (fun j ↦ F.frameElement (x j)) i b).coeff l ≠ 0 →
          (l.degree : ℤ) = v + ∑ j, w ((x j).1 + 1) (x j).2 - w' (i + 1) b := by
  refine ⟨fun h n x i b l hl ↦ degree_eq_of_hasWeight h x i b hl, fun h ↦ ?_⟩
  refine (hasWeight_iff_weightProj_eq (F.compatible_weightPart w)).2 ?_
  refine hom_ext_frame (isLin_weightProj hf v) hf fun n x ↦ funext fun i ↦ funext fun b ↦
    MvPolynomial.ext _ _ fun l ↦ ?_
  rw [coeff_weightProj_nary]
  split_ifs with hl
  · rfl
  · by_contra h'
    exact hl (h n x i b l (Ne.symm h'))

omit [Algebra k S] [CommRing k] in
/-- A complex of finite length has a finite frame. -/
private theorem finite_frame (F : FreeComplex (MvPolynomial (Fin c) S)) :
    Finite (Σ i, Fin (F.rank (i + 1))) := by
  have lt (x : Σ i, Fin (F.rank (i + 1))) : x.1 < F.length := by
    by_contra h
    exact (Fin.cast (F.rank_eq_zero (x.1 + 1) (by omega)) x.2).elim0
  exact .of_surjective (fun x : Σ i : Fin F.length, Fin (F.rank (i + 1)) ↦
    (⟨x.1, x.2⟩ : Σ i, Fin (F.rank (i + 1)))) fun x ↦ ⟨⟨⟨x.1, lt x⟩, x.2⟩, rfl⟩

/-- Let `f` be a multilinear operation that vanishes on the words with more than `N` letters. Then
only finitely many of its components `π_v f` are nonzero, and `f` is their sum. -/
theorem finsum_weightProj_of_ar {m : ℤ} {f : GSym (F.gradedModule k).gr →ₗ[k] F'.Total}
    (hf : IsLin (F.gradedModule k) m f) {N : ℕ}
    (hN : ∀ n, N < n → ∀ c ∈ ar (F.gradedModule k).gr n, f c = 0) :
    (Function.support fun v ↦
      weightProj (F.compatible_weightPart w) (F'.weightPart w' k) v f).Finite ∧
      ∑ᶠ v, weightProj (F.compatible_weightPart w) (F'.weightPart w' k) v f = f := by
  have := finite_frame F
  let h := F.compatible_weightPart w (k := k)
  have fin : (Function.support fun v ↦ weightProj h (F'.weightPart w' k) v f).Finite := by
    refine Set.Finite.subset (s := ⋃ n : Fin (N + 1), ⋃ x : Fin n → Σ i, Fin (F.rank (i + 1)),
      Function.support fun v ↦ weightProj h (F'.weightPart w' k) v f
        (List.ofFn fun j ↦ ι (F.gradedModule k).gr (F.frameElement (x j))).prod)
      (Set.finite_iUnion fun n ↦ Set.finite_iUnion fun x ↦ finite_support_weightProj_apply h f _)
      fun v hv ↦ ?_
    by_contra hv'
    simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at hv'
    refine hv (hom_ext_ar fun n c hc ↦ ?_)
    rcases lt_or_ge N n with hn | hn
    · exact weightProj_eq_zero_of_mem_ar h (hN n hn) hc
    · exact eq_zero_of_frame (isLin_weightProj hf v) (hv' ⟨n, by omega⟩) hc
  refine ⟨fin, LinearMap.ext fun c ↦ ?_⟩
  have e := (LinearMap.applyₗ (R := k) c : (_ →ₗ[k] F'.Total) →ₗ[k] _).toAddMonoidHom.map_finsum fin
  exact e.trans (finsum_weightProj_apply h f c)

/-- **Every operation is a finite sum of its components.** Let `f` be a multilinear operation of
any cohomological degree. Then only finitely many of its components `π_v f` are nonzero, and `f` is
their sum. -/
theorem finsum_weightProj {m n : ℤ} {f : GSym (F.gradedModule k).gr →ₗ[k] F'.Total}
    (hf : IsLin (F.gradedModule k) m f)
    (hf' : IsHomog (gr (F.gradedModule k).gr) (F'.gradedModule k).gr n f) :
    (Function.support fun v ↦
      weightProj (F.compatible_weightPart w) (F'.weightPart w' k) v f).Finite ∧
      ∑ᶠ v, weightProj (F.compatible_weightPart w) (F'.weightPart w' k) v f = f := by
  refine finsum_weightProj_of_ar hf (N := (n + F'.length).toNat) fun r hr ↦ ?_
  have h : ar (F.gradedModule k).gr r ≤ LinearMap.ker f :=
    Submodule.span_le.2 fun c ⟨l, hl, hlr⟩ ↦ by
      have hlr : l.length = r := by simpa using hlr
      rcases eq_zero_or_sum_le_of_word (fun _ ↦ F.degreePart_eq_bot_of_nonneg k) hl with rfl | h
      · exact zero_mem _
      · have := hf' _ c (hl.mem_wt fun i ↦ i)
        rw [List.map_id'] at this
        exact (Submodule.eq_bot_iff _).1 (F'.degreePart_eq_bot_of_lt k (by omega)) _ this
  exact fun c hc ↦ h hc

/-! ### The differential -/

section Differential

omit [Algebra k S] [CommRing S] in
/-- The differential has the degree one. -/
theorem isHomog_differential {R : Type} [CommRing R] [Algebra k R] (F : FreeComplex R) :
    IsHomog (F.gradedModule k).gr (F.gradedModule k).gr 1 (F.differential.restrictScalars k) :=
  fun n x hx i hi ↦ by
    change F.d (i + 1) *ᵥ x (i + 1) = 0
    rw [hx (i + 1) (by push_cast; omega), Matrix.mulVec_zero]

/-- **The projections commute with the differential.** The differential of an operation `f` of
degree `m` is `d' ∘ f - (-1) ^ m f ∘ d`, where `d` acts on the words as a derivation. For `F' = F`
this is the operation whose coderivation is the commutator of the differential with the coderivation
of `f` (`commutator_coder_weightProj`). -/
theorem weightProj_differential (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i))
    (hF' : ∀ i, Homogeneous (w' i) (w' (i + 1)) (F'.d i)) (m v : ℤ)
    (f : GSym (F.gradedModule k).gr →ₗ[k] F'.Total) :
    weightProj (F.compatible_weightPart w) (F'.weightPart w' k) v
        (F'.differential.restrictScalars k ∘ₗ f -
          m.negOnePow • (f ∘ₗ der (F.differential.restrictScalars k))) =
      F'.differential.restrictScalars k ∘ₗ
          weightProj (F.compatible_weightPart w) (F'.weightPart w' k) v f -
        m.negOnePow • (weightProj (F.compatible_weightPart w) (F'.weightPart w' k) v f ∘ₗ
          der (F.differential.restrictScalars k)) := by
  have h := F.compatible_weightPart w (k := k)
  have left := weightProj_comp_left h (𝒩 := F'.weightPart w' k) (𝒩' := F'.weightPart w' k) (e := 0)
    (g := F'.differential.restrictScalars k)
    (fun d x hx ↦ by rw [add_zero]; exact differential_mem_weightPart hF' hx) v f
  have right := weightProj_comp_right h (𝒩 := F'.weightPart w' k) (e := 0)
    (T := der (F.differential.restrictScalars k)) (fun D c hc ↦ by
      rw [add_zero]
      exact der_mem_wordWeight h F.isHomog_differential
        (fun _ _ hx ↦ differential_mem_weightPart hF hx) hc) v f
  rw [add_zero] at left right
  rw [map_sub, map_units_smul, left, right]

/-- **The projections commute with `W ↦ [Q⁽⁰⁾, W]`.** Let `d` be the differential and let `f` be an
operation of degree `m` on `F`. The commutator of the coderivation of `d` with the coderivation of
`f` is the coderivation of the differential of `f`, and the commutator with the coderivation of the
component `π_v f` is the coderivation of the component `π_v` of the differential of `f`. -/
theorem commutator_coder_weightProj (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i)) {m : ℤ}
    {f : GSym (F.gradedModule k).gr →ₗ[k] F.Total}
    (hf : IsHomog (gr (F.gradedModule k).gr) (F.gradedModule k).gr m f) (v : ℤ) :
    (der (F.differential.restrictScalars k) ∘ₗ GSym.coder f -
        m.negOnePow • (GSym.coder f ∘ₗ der (F.differential.restrictScalars k)) =
      GSym.coder (F.differential.restrictScalars k ∘ₗ f -
        m.negOnePow • (f ∘ₗ der (F.differential.restrictScalars k)))) ∧
    der (F.differential.restrictScalars k) ∘ₗ
          GSym.coder (weightProj (F.compatible_weightPart w) (F.weightPart w k) v f) -
        m.negOnePow • (GSym.coder (weightProj (F.compatible_weightPart w) (F.weightPart w k) v f) ∘ₗ
          der (F.differential.restrictScalars k)) =
      GSym.coder (weightProj (F.compatible_weightPart w) (F.weightPart w k) v
        (F.differential.restrictScalars k ∘ₗ f -
          m.negOnePow • (f ∘ₗ der (F.differential.restrictScalars k)))) := by
  refine ⟨der_comp_coder_sub F.isHomog_differential hf, ?_⟩
  rw [weightProj_differential hF hF]
  exact der_comp_coder_sub F.isHomog_differential
    (isHomog_weightProj _ (F.compatible_weightPart w) hf)

end Differential

/-! ### The root map -/

section Root

variable {D : Fin (F.rank 0) → Derivation k (MvPolynomial (Fin c) S) (MvPolynomial (Fin c) S)}

omit [Algebra k S] [CommRing S] [CommRing k] in
/-- The root map: the projection to `F₁` and the first matrix. For a frame `D` of derivations these
are the coefficients of the anchor (`anchor_eq_sum_root`). -/
def root {R : Type} [CommRing R] (F : FreeComplex R) : F.Total →ₗ[R] Fin (F.rank 0) → R :=
  (F.d 0).mulVecLin ∘ₗ LinearMap.proj (φ := fun i ↦ Fin (F.rank (i + 1)) → R) 0

theorem anchor_eq_sum_root (D : Fin (F.rank 0) → Derivation k (MvPolynomial (Fin c) S) _)
    (x : F.Total) : F.anchor D x = ∑ a, F.root x a • D a := rfl

/-- **The projections commute with the root map.** The operations with values in the vector fields
have the coefficients of the fields as their values, and the weights of the frame of `F₀`. -/
theorem weightProj_root (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i)) (v : ℤ)
    (f : GSym (F.gradedModule k).gr →ₗ[k] F.Total) :
    weightProj (F.compatible_weightPart w) (vecPiece k (w 0)) v (F.root.restrictScalars k ∘ₗ f) =
      F.root.restrictScalars k ∘ₗ
        weightProj (F.compatible_weightPart w) (F.weightPart w k) v f := by
  have h := weightProj_comp_left (F.compatible_weightPart w) (𝒩 := F.weightPart w k)
    (𝒩' := vecPiece k (w 0)) (e := 0) (g := F.root.restrictScalars k)
    (fun d x hx ↦ by rw [add_zero]; exact matrix_mulVec_mem hF hx) v f
  rwa [add_zero] at h

/-- If all anchors of the values of an operation vanish, then the same holds for its
components. -/
theorem root_weightProj_eq_zero (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i)) (v : ℤ)
    {f : GSym (F.gradedModule k).gr →ₗ[k] F.Total} (hf : ∀ c, F.root (f c) = 0)
    (c : GSym (F.gradedModule k).gr) :
    F.root (weightProj (F.compatible_weightPart w) (F.weightPart w k) v f c) = 0 := by
  have h := weightProj_root hF v f
  rw [show F.root.restrictScalars k ∘ₗ f = 0 from LinearMap.ext hf, map_zero] at h
  exact (LinearMap.congr_fun h c).symm

/-- If an operation has no values in one term of the complex, for example in `F₁`, then the same
holds for its components. -/
theorem weightProj_apply_eq_zero (v : ℤ) {f : GSym (F.gradedModule k).gr →ₗ[k] F'.Total} {i : ℕ}
    (hf : ∀ c, f c i = 0) (c : GSym (F.gradedModule k).gr) :
    weightProj (F.compatible_weightPart w) (F'.weightPart w' k) v f c i = 0 := by
  have h := weightProj_comp_left (F.compatible_weightPart w) (𝒩 := F'.weightPart w' k)
    (𝒩' := vecPiece k (w' (i + 1))) (e := 0) (g := LinearMap.proj (R := k) i)
    (fun d x hx ↦ by rw [add_zero]; exact hx i trivial) v f
  rw [show LinearMap.proj (R := k) i ∘ₗ f = 0 from LinearMap.ext hf, map_zero] at h
  exact (LinearMap.congr_fun h c).symm

/-- On a homogeneous polynomial of degree `d` the anchor of the component of weight `e` of an
element is the component of degree `d + e` of the anchor of the element. -/
theorem anchor_decompose_apply (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i))
    (hD : IsWeightedFrame (w 0) D) (x : F.Total) (e : ℤ) {d : ℤ} {P : MvPolynomial (Fin c) S}
    (hP : P ∈ polyPiece k S c d) :
    F.anchor D (decompose (F.weightPart w k) x e : F.Total) P =
      decompose (polyPiece k S c) (F.anchor D x P) (d + e) := by
  let f : F.Total →ₗ[k] MvPolynomial (Fin c) S :=
    { toFun := fun x ↦ F.anchor D x P
      map_add' := fun x y ↦ by rw [map_add]; rfl
      map_smul' := fun r x ↦ by rw [LinearMap.map_smul_of_tower]; rfl }
  rw [← degCut_eq, ← degCut_eq, add_comm]
  refine map_degCut_eq (f := f) (𝒴 := polyPiece k S c) (m := d) (fun i x hx ↦ ?_) e x
  rw [add_comm]
  exact anchor_apply_mem hF hD hx hP

/-- The anchor of the component `π_v f` of an operation: on a word of weight `e` and a homogeneous
polynomial of degree `d` it is the component of degree `d + e + v` of the anchor of `f`. -/
theorem anchor_weightProj_apply (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i))
    (hD : IsWeightedFrame (w 0) D) (v : ℤ) (f : GSym (F.gradedModule k).gr →ₗ[k] F.Total) {d e : ℤ}
    {b : GSym (F.gradedModule k).gr}
    (hb : b ∈ wordWeight (F.gradedModule k).gr (F.weightPart w k) e) {P : MvPolynomial (Fin c) S}
    (hP : P ∈ polyPiece k S c d) :
    F.anchor D (weightProj (F.compatible_weightPart w) (F.weightPart w k) v f b) P =
      decompose (polyPiece k S c) (F.anchor D (f b) P) (d + e + v) := by
  rw [weightProj_apply _ hb, anchor_decompose_apply hF hD _ _ hP, add_assoc]

end Root

end FreeComplex

end Resolution
