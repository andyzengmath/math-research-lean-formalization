module

public import Resolution.Algebra.Families
public import Resolution.Algebra.Specialization
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Uniform degree bounds and a finite test for (H-real)

Fix the number of variables, the size of a homogeneous matrix and the weights of its frames. The
matrices of this format over all fields are the specializations of one matrix, whose coefficients
are indeterminates. By induction on closed subsets of the space of coefficients, they have only
finitely many Hilbert functions, and their kernels have generators of bounded degree
(Proposition 4.2 of the paper). So finitely many weights, which depend only on the format, decide
whether a homogeneous matrix with smooth coefficients satisfies (H-real) (Corollary 4.4).
-/

@[expose] public section

noncomputable section

open MvPolynomial TopologicalSpace
open scoped Matrix

namespace Resolution

/-- The homogeneous matrices of a given format over all fields are the specializations of one
homogeneous matrix over a Noetherian ring. -/
private theorem exists_universal_matrix (c : ℕ) {m n : ℕ} (w₀ : Fin m → ℤ) (w₁ : Fin n → ℤ) :
    ∃ (U : Type) (_ : CommRing U) (_ : IsNoetherianRing U)
      (𝔸 : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) U)), Homogeneous w₀ w₁ 𝔸 ∧
        ∀ (k : Type) [Field k] (A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) k)),
          Homogeneous w₀ w₁ A → ∃ φ : U →+* k, 𝔸.map (MvPolynomial.map φ) = A := by
  -- The indeterminates are the coefficients that a homogeneous matrix may have.
  let σ := Σ b : Fin n, Slot c w₀ (w₁ b)
  refine ⟨MvPolynomial σ ℤ, inferInstance, inferInstance,
    fun a b ↦ assemble w₀ (w₁ b) (fun x ↦ X ⟨b, x⟩) a, homogeneous_of_columns fun b ↦ ⟨_, rfl⟩,
    fun k _ A hA ↦ ⟨eval₂Hom (Int.castRingHom k)
      fun x : σ ↦ extract w₀ (w₁ x.1) (fun a ↦ A a x.1) x.2, ?_⟩⟩
  ext1 a b
  refine (congrFun (assemble_map _ w₀ (w₁ b) _) a).trans ?_
  simp only [coe_eval₂Hom, eval₂_X]
  exact (congrFun (column_eq_assemble hA b) a).symm

/-- **Noetherian induction on the space of coefficients.** Suppose that for every homomorphism
`π` from `U` to a Noetherian domain `R` one value `i` serves for all homomorphisms from `R` to
fields that do not kill a certain nonzero element. Then finitely many values serve for all
homomorphisms from `U` to fields. -/
private theorem exists_finset_forall_ringHom {U ι : Type} [CommRing U] [IsNoetherianRing U]
    (Q : ∀ (k : Type) [Field k], (U →+* k) → ι → Prop)
    (step : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (π : U →+* R),
      ∃ f : R, f ≠ 0 ∧ ∃ i, ∀ (k : Type) [Field k] (φ : R →+* k), φ f ≠ 0 → Q k (φ.comp π) i) :
    ∃ s : Finset ι, ∀ (k : Type) [Field k] (φ : U →+* k), ∃ i ∈ s, Q k φ i := by
  classical
  suffices all : ∀ I : Ideal U, ∃ s : Finset ι, ∀ (k : Type) [Field k] (φ : U →+* k),
      I ≤ RingHom.ker φ → ∃ i ∈ s, Q k φ i by
    obtain ⟨s, hs⟩ := all ⊥
    exact ⟨s, fun k _ φ ↦ hs k φ bot_le⟩
  have join {I : Ideal U} {k : Type} [Field k] {φ : U →+* k} (le : I ≤ RingHom.ker φ) {a : U}
      (ha : φ a = 0) : I ⊔ Ideal.span {a} ≤ RingHom.ker φ :=
    sup_le le ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  have lt {I : Ideal U} {a : U} (ha : a ∉ I) : I < I ⊔ Ideal.span {a} :=
    left_lt_sup.mpr fun le ↦ ha (le (Ideal.mem_span_singleton_self a))
  intro I
  induction I using WellFoundedGT.induction with
  | ind I ih =>
  by_cases prime : I.IsPrime
  · obtain ⟨f, hf, i, hi⟩ := step (U ⧸ I) (Ideal.Quotient.mk I)
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective f
    obtain ⟨s, hs⟩ := ih _ (lt fun mem ↦ hf (Ideal.Quotient.eq_zero_iff_mem.mpr mem))
    refine ⟨insert i s, fun k _ φ le ↦ ?_⟩
    by_cases zero : φ g = 0
    · obtain ⟨j, hj, h⟩ := hs k φ (join le zero)
      exact ⟨j, Finset.mem_insert_of_mem hj, h⟩
    · refine ⟨i, Finset.mem_insert_self i s, ?_⟩
      let ψ : U ⧸ I →+* k := Ideal.Quotient.lift I φ fun a ha ↦ le ha
      have factor : ψ.comp (Ideal.Quotient.mk I) = φ := RingHom.ext fun _ ↦ rfl
      exact factor ▸ hi k ψ zero
  · by_cases top : I = ⊤
    · refine ⟨∅, fun k _ φ le ↦ absurd (le (top ▸ Submodule.mem_top : (1 : U) ∈ I)) ?_⟩
      rw [RingHom.mem_ker, map_one]
      exact one_ne_zero
    · obtain ⟨a, ha, b, hb, mul⟩ := (Ideal.not_isPrime_iff.mp prime).resolve_left top
      obtain ⟨s, hs⟩ := ih _ (lt ha)
      obtain ⟨t, ht⟩ := ih _ (lt hb)
      refine ⟨s ∪ t, fun k _ φ le ↦ ?_⟩
      have zero : φ a * φ b = 0 := (map_mul φ a b).symm.trans (le mul)
      rcases mul_eq_zero.mp zero with zero | zero
      · obtain ⟨i, hi, h⟩ := hs k φ (join le zero)
        exact ⟨i, Finset.mem_union_left t hi, h⟩
      · obtain ⟨i, hi, h⟩ := ht k φ (join le zero)
        exact ⟨i, Finset.mem_union_right s hi, h⟩

/-- Over all fields the homogeneous matrices of a given format have only finitely many Hilbert
functions. -/
theorem finite_setOf_rank_slotMatrix (c : ℕ) {m n : ℕ} (w₀ : Fin m → ℤ) (w₁ : Fin n → ℤ) :
    {h : ℤ → ℕ | ∃ (k : Type) (_ : Field k) (A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) k)),
      Homogeneous w₀ w₁ A ∧ h = fun D ↦ (slotMatrix w₀ w₁ A D).rank}.Finite := by
  obtain ⟨U, _, _, 𝔸, h𝔸, univ⟩ := exists_universal_matrix c w₀ w₁
  obtain ⟨s, hs⟩ := exists_finset_forall_ringHom (U := U) (ι := ℤ → ℕ)
    (fun k _ φ h ↦ (fun D ↦ (slotMatrix w₀ w₁ (𝔸.map (MvPolynomial.map φ)) D).rank) = h)
    fun R _ _ _ π ↦ by
      obtain ⟨f, hf, h⟩ := exists_forall_rank_slotMatrix_eq (h𝔸.map π)
      refine ⟨f, hf, fun D ↦ ((slotMatrix w₀ w₁ (𝔸.map (MvPolynomial.map π)) D).map
        (algebraMap R (FractionRing R))).rank, fun k _ φ ne ↦ funext fun D ↦ ?_⟩
      rw [← h k φ ne D, slotMatrix_map, slotMatrix_map, Matrix.map_map]
      rfl
  refine s.finite_toSet.subset ?_
  rintro _ ⟨k, _, A, hA, rfl⟩
  obtain ⟨φ, rfl⟩ := univ k A hA
  obtain ⟨h, mem, rfl⟩ := hs k φ
  exact mem

/-- Exact matrices over a domain stay exact over its field of fractions. -/
private theorem exact_map_fractionRing {R l m n : Type} [CommRing R] [IsDomain R] [Fintype l]
    [Fintype m] [Fintype n] {M : Matrix l m R} {N : Matrix m n R}
    (ex : Function.Exact N.mulVec M.mulVec) :
    Function.Exact (N.map (algebraMap R (FractionRing R))).mulVec
      (M.map (algebraMap R (FractionRing R))).mulVec := by
  classical
  let ι := algebraMap R (FractionRing R)
  have map {a b : Type} [Fintype b] (K : Matrix a b R) (v : b → R) :
      K.map ι *ᵥ (ι ∘ v) = ι ∘ (K *ᵥ v) :=
    (funext (RingHom.map_mulVec ι K v)).symm
  intro x
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) x
    choose y hy using hr
    have hy : ι ∘ y = ι r • x := funext fun i ↦ (hy i).trans (Algebra.smul_def _ _)
    obtain ⟨t, rfl⟩ := (ex y).mp <| by
      refine (IsFractionRing.injective R (FractionRing R)).comp_left ?_
      change ι ∘ (M *ᵥ y) = ι ∘ (0 : l → R)
      rw [← map, hy, Matrix.mulVec_smul, hx]
      ext
      simp
    have ne : ι r ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors r.2
    exact ⟨(ι r)⁻¹ • (ι ∘ t), by rw [Matrix.mulVec_smul, map, hy, inv_smul_smul₀ ne]⟩
  · rintro ⟨y, rfl⟩
    have zero : M * N = 0 := Matrix.ext_of_mulVec_single fun j ↦ by
      rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
      exact (ex _).mpr ⟨_, rfl⟩
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, zero]
    simp

/-- A composition of matrices over a field that vanishes is exact if the ranks add up to the
dimension of the space in the middle. -/
private theorem exact_of_rank_add_rank {k l m n : Type} [Field k] [Fintype l] [Fintype m]
    [Fintype n] {M : Matrix l m k} {N : Matrix m n k} (zero : M * N = 0)
    (h : M.rank + N.rank = Fintype.card m) : Function.Exact N.mulVec M.mulVec := by
  classical
  have le : LinearMap.range N.mulVecLin ≤ LinearMap.ker M.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      zero, Matrix.zero_mulVec]
  have sum := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at sum
  refine LinearMap.exact_iff (f := N.mulVecLin) (g := M.mulVecLin) |>.mpr
    (Submodule.eq_of_le_of_finrank_eq le ?_).symm
  rw [Matrix.finrank_range_mulVecLin]
  omega

/-- Generators of the kernel of a homogeneous matrix over a domain specialize to generators of the
kernel as long as one nonzero element of the domain does not vanish. -/
private theorem exists_forall_exact_map {R : Type} [CommRing R] [IsDomain R] {c l m n : ℕ}
    {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ} {w₂ : Fin l → ℤ}
    {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)}
    {N : Matrix (Fin n) (Fin l) (MvPolynomial (Fin c) R)} (hA : Homogeneous w₀ w₁ A)
    (hN : Homogeneous w₁ w₂ N) (ex : Function.Exact N.mulVec A.mulVec) :
    ∃ f : R, f ≠ 0 ∧ ∀ (k : Type) [Field k] (φ : R →+* k), φ f ≠ 0 →
      Function.Exact (N.map (MvPolynomial.map φ)).mulVec (A.map (MvPolynomial.map φ)).mulVec := by
  obtain ⟨f, hf, rankA⟩ := exists_forall_rank_slotMatrix_eq hA
  obtain ⟨g, hg, rankN⟩ := exists_forall_rank_slotMatrix_eq hN
  refine ⟨f * g, mul_ne_zero hf hg, fun k _ φ ne ↦ ?_⟩
  rw [map_mul] at ne
  have zero : A * N = 0 := Matrix.ext_of_mulVec_single fun j ↦ by
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact (ex _).mpr ⟨_, rfl⟩
  refine (exact_iff_slotMatrix (hA.map φ) (hN.map φ)).mpr fun D ↦ exact_of_rank_add_rank ?_ ?_
  · rw [← slotMatrix_mul (hA.map φ) (hN.map φ), ← Matrix.map_mul, zero]
    ext
    simp [slotMatrix]
  · rw [slotMatrix_map, slotMatrix_map, rankA k φ (left_ne_zero_of_mul ne),
      rankN k φ (right_ne_zero_of_mul ne)]
    exact rank_add_rank_of_exact
      (exact_map_fractionRing ((exact_iff_slotMatrix hA hN).mp ex D))

/-- **A uniform bound for the kernel** (Proposition 4.2). For given numbers of variables, rows and
columns and given weights there is an integer `D` such that, over every field, the kernel of every
homogeneous matrix of this format has finitely many homogeneous generators of weight at most
`D`. -/
theorem exists_kernel_weight_le (c : ℕ) {m n : ℕ} (w₀ : Fin m → ℤ) (w₁ : Fin n → ℤ) :
    ∃ D : ℤ, ∀ (k : Type) [Field k] (A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) k)),
      Homogeneous w₀ w₁ A →
        ∃ (l : ℕ) (w₂ : Fin l → ℤ) (N : Matrix (Fin n) (Fin l) (MvPolynomial (Fin c) k)),
          Homogeneous w₁ w₂ N ∧ (∀ j, w₂ j ≤ D) ∧ Function.Exact N.mulVec A.mulVec := by
  obtain ⟨U, _, _, 𝔸, h𝔸, univ⟩ := exists_universal_matrix c w₀ w₁
  obtain ⟨s, hs⟩ := exists_finset_forall_ringHom (U := U) (ι := ℤ)
    (fun k _ φ D ↦ ∃ (l : ℕ) (w₂ : Fin l → ℤ)
      (N : Matrix (Fin n) (Fin l) (MvPolynomial (Fin c) k)), Homogeneous w₁ w₂ N ∧
        (∀ j, w₂ j ≤ D) ∧ Function.Exact N.mulVec (𝔸.map (MvPolynomial.map φ)).mulVec)
    fun R _ _ _ π ↦ by
      obtain ⟨l, w₂, N, hN, ex⟩ := exists_kernel_generators_of_isNoetherianRing (h𝔸.map π)
      obtain ⟨f, hf, h⟩ := exists_forall_exact_map (h𝔸.map π) hN ex
      obtain ⟨D, hD⟩ := (Set.finite_range w₂).bddAbove
      refine ⟨f, hf, D, fun k _ φ ne ↦ ⟨l, w₂, N.map (MvPolynomial.map φ), hN.map φ,
        fun j ↦ hD ⟨j, rfl⟩, ?_⟩⟩
      have comp : 𝔸.map (MvPolynomial.map (φ.comp π)) =
          (𝔸.map (MvPolynomial.map π)).map (MvPolynomial.map φ) :=
        Matrix.ext fun a b ↦ (MvPolynomial.map_map π φ (𝔸 a b)).symm
      rw [comp]
      exact h k φ ne
  obtain ⟨D, hD⟩ := s.bddAbove
  refine ⟨D, fun k _ A hA ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := univ k A hA
  obtain ⟨D', mem, l, w₂, N, hN, le, ex⟩ := hs k φ
  exact ⟨l, w₂, N, hN, fun j ↦ (le j).trans (hD mem), ex⟩

/-- Finitely many functions on the integers are separated by their values up to some integer. -/
private theorem exists_forall_eq_of_forall_le {H : Set (ℤ → ℕ)} (fin : H.Finite) :
    ∃ N : ℤ, ∀ h ∈ H, ∀ h' ∈ H, (∀ D ≤ N, h D = h' D) → h = h' := by
  have separate (p : (ℤ → ℕ) × (ℤ → ℕ)) : ∃ D, p.1 D = p.2 D → p.1 = p.2 := by
    by_cases e : p.1 = p.2
    · exact ⟨0, fun _ ↦ e⟩
    · obtain ⟨D, hD⟩ := Function.ne_iff.mp e
      exact ⟨D, fun h ↦ absurd h hD⟩
  choose F hF using separate
  obtain ⟨N, hN⟩ := ((fin.prod fin).image F).bddAbove
  exact ⟨N, fun h mem h' mem' e ↦ hF (h, h') (e _ (hN ⟨(h, h'), ⟨mem, mem'⟩, rfl⟩))⟩

/-- **A finite test for (H-real)** (Corollary 4.4). For given numbers of variables, rows and columns
and given weights there is an integer `N` such that every homogeneous matrix of this format with
smooth coefficients satisfies (H-real) as soon as, in each weight `D ≤ N`, the images of its fibres
have the same dimension. In the weights below all `w₁ b` these dimensions are zero, so finitely many
weights suffice. -/
theorem exists_hreal_of_forall_le (c : ℕ) {m n : ℕ} (w₀ : Fin m → ℤ) (w₁ : Fin n → ℤ) :
    ∃ N : ℤ, ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E}
      (A : Matrix (Fin m) (Fin n) (Poly V c)), Homogeneous w₀ w₁ A →
        (∀ D ≤ N, ∀ s s' : V,
          hilbert w₁ (A.map (fibre s)) D = hilbert w₁ (A.map (fibre s')) D) → HReal w₁ A := by
  obtain ⟨N, hN⟩ := exists_forall_eq_of_forall_le (finite_setOf_rank_slotMatrix c w₀ w₁)
  refine ⟨N, fun {E} _ _ {V} A hA h D s s' ↦ ?_⟩
  have mem (s : V) : hilbert w₁ (A.map (fibre s)) ∈ {h : ℤ → ℕ | ∃ (k : Type) (_ : Field k)
      (A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) k)),
        Homogeneous w₀ w₁ A ∧ h = fun D ↦ (slotMatrix w₀ w₁ A D).rank} :=
    ⟨ℝ, inferInstance, A.map (fibre s), hA.map _, funext fun D ↦ hilbert_eq_rank (hA.map _) D⟩
  exact congrFun (hN _ (mem s) _ (mem s') fun D le ↦ h D le s s') D

end Resolution
