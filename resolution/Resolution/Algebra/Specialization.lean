module

public import Resolution.Algebra.Graded
public import Resolution.Algebra.Minors
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.Data.Finsupp.PWO
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Specializations of a homogeneous matrix

Let `A` be a homogeneous polynomial matrix with coefficients in a domain `R`. The ranks of its
specializations to fields are constant, in all weights at once, on the locus where one nonzero
element of `R` does not vanish. The proof compares leading terms: finitely many vectors in the
image of `A` have leading terms that generate all of them, and the element of `R` is the product of
the leading coefficients.
-/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped Matrix

namespace Resolution

variable {R : Type} [CommRing R] {c m n : ℕ} {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ}

/-- A homomorphism between domains does not increase the rank of a matrix. -/
private theorem rank_map_le_of_isDomain {S : Type} [CommRing S] [IsDomain R] [IsDomain S]
    {p q : Type} [Fintype p] [Fintype q] (φ : R →+* S) (M : Matrix p q R) :
    (M.map φ).rank ≤ M.rank := by
  classical
  obtain ⟨I, J, ne⟩ := exists_minor_ne_zero (le_refl (M.map φ).rank)
  by_contra! lt
  exact ne (by rw [minor_map, minor_eq_zero_of_rank_lt lt, map_zero])

/-- The rank of a matrix is at most the size of a set of rows on which no nonzero vector of the
range vanishes. -/
private theorem rank_le_card_of_forall_exists_ne_zero [IsDomain R] {p q : Type} [Fintype q]
    (M : Matrix p q R) (s : Finset p) (h : ∀ u, M *ᵥ u ≠ 0 → ∃ t ∈ s, (M *ᵥ u) t ≠ 0) :
    M.rank ≤ s.card := by
  let r : LinearMap.range M.mulVecLin →ₗ[R] (s → R) :=
    LinearMap.funLeft R R (Subtype.val : s → p) ∘ₗ (LinearMap.range M.mulVecLin).subtype
  have inj : Function.Injective r := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨_, u, rfl⟩ zero
    by_contra ne
    obtain ⟨t, ht, ne'⟩ := h u fun e ↦ ne (Subtype.ext e)
    exact ne' (congrFun zero ⟨t, ht⟩)
  rw [← M.finrank_range_mulVecLin]
  simpa using LinearMap.finrank_le_finrank_of_injective inj

/-- Vectors in the range of a matrix with distinct leading positions bound its rank from below. -/
private theorem card_le_rank_of_leading {k p q α : Type} [Field k] [Fintype p] [Fintype q]
    [LinearOrder α] (key : p → α) (inj : Function.Injective key) (M : Matrix p q k)
    (s : Finset p) (u : p → q → k) (ne : ∀ t ∈ s, (M *ᵥ u t) t ≠ 0)
    (zero : ∀ t ∈ s, ∀ t', key t < key t' → (M *ᵥ u t) t' = 0) : s.card ≤ M.rank := by
  classical
  have ind : LinearIndependent k fun t : s ↦ M *ᵥ u t := by
    rw [linearIndependent_iff']
    intro t g sum
    by_contra! nonzero
    obtain ⟨i₀, hi₀, hg₀⟩ := nonzero
    -- the largest leading position among the vectors that occur
    obtain ⟨i, hi, max⟩ := (t.filter fun i ↦ g i ≠ 0).exists_max_image (fun i ↦ key i)
      ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hg₀⟩⟩
    rw [Finset.mem_filter] at hi
    have eval := congrFun sum i
    rw [Finset.sum_apply, Finset.sum_eq_single i, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      mul_eq_zero] at eval
    · exact eval.elim hi.2 (ne i i.2)
    · intro j hj ji
      by_cases gj : g j = 0
      · simp [gj]
      · have le := max j (Finset.mem_filter.mpr ⟨hj, gj⟩)
        have lt := le.lt_of_ne fun e ↦ ji (Subtype.ext (inj e))
        rw [Pi.smul_apply, zero j j.2 i lt, smul_zero]
    · exact fun h ↦ absurd hi.1 h
  let v (t : s) : LinearMap.range M.mulVecLin := ⟨M *ᵥ u t, u t, rfl⟩
  have ind' : LinearIndependent k v :=
    .of_comp (LinearMap.range M.mulVecLin).subtype ind
  rw [← M.finrank_range_mulVecLin]
  simpa using ind'.fintype_card_le_finrank

/-- The position of a term `y ^ k` in the `a`-th coordinate in the order of terms: first by the
monomial, then by the coordinate. -/
private def termKey (a : Fin m) (k : Fin c →₀ ℕ) :
    Lex ((MonomialOrder.degLex (σ := Fin c)).syn × Fin m) :=
  toLex (MonomialOrder.degLex.toSyn k, a)

/-- The order of terms is preserved by multiplication by a monomial. -/
private theorem termKey_add_lt (a a' : Fin m) (k k' e : Fin c →₀ ℕ) :
    termKey a (k + e) < termKey a' (k' + e) ↔ termKey a k < termKey a' k' := by
  simp only [termKey, Prod.Lex.toLex_lt_toLex, map_add, add_lt_add_iff_right, add_left_inj]

/-- Different terms have different positions. -/
private theorem termKey_injective :
    Function.Injective fun x : Fin m × (Fin c →₀ ℕ) ↦ termKey x.1 x.2 := by
  rintro ⟨a, k⟩ ⟨a', k'⟩ e
  have e' := toLex.injective e
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e'
  exact Prod.ext e'.2 e'.1

/-- The vector `v` has no terms of the weight of `y ^ k` in the `a`-th coordinate that are larger
than this term. -/
private def NoLargerTerm (w₀ : Fin m → ℤ) (v : Fin m → MvPolynomial (Fin c) R) (a : Fin m)
    (k : Fin c →₀ ℕ) : Prop :=
  ∀ a' k', (k'.degree : ℤ) + w₀ a' = k.degree + w₀ a → termKey a k < termKey a' k' →
    (v a').coeff k' = 0

/-- Multiplication by a monomial moves the leading term. -/
private theorem NoLargerTerm.monomial_smul {v : Fin m → MvPolynomial (Fin c) R} {a : Fin m}
    {k : Fin c →₀ ℕ} (h : NoLargerTerm w₀ v a k) (e : Fin c →₀ ℕ) :
    NoLargerTerm w₀ ((monomial e (1 : R)) • v) a (k + e) := by
  intro a' k' deg lt
  rw [Pi.smul_apply, smul_eq_mul, coeff_monomial_mul']
  split_ifs with le
  · obtain ⟨d, rfl⟩ := exists_add_of_le le
    rw [add_comm e d] at lt deg ⊢
    rw [add_tsub_cancel_right, one_mul]
    refine h a' d ?_ ((termKey_add_lt a a' k d e).mp lt)
    simp only [map_add] at deg
    push_cast at deg
    omega
  · rfl

/-- **Finitely many leading coefficients.** One nonzero element of the domain `R` is divisible by
a leading coefficient for every leading term of a vector in the range of `A`. -/
private theorem exists_forall_leadingCoeff_dvd [IsDomain R] (w₀ : Fin m → ℤ)
    (A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)) :
    ∃ f : R, f ≠ 0 ∧ ∀ a k, (∃ p, ((A *ᵥ p) a).coeff k ≠ 0 ∧ NoLargerTerm w₀ (A *ᵥ p) a k) →
      ∃ p, ((A *ᵥ p) a).coeff k ∣ f ∧ NoLargerTerm w₀ (A *ᵥ p) a k := by
  classical
  let P (a : Fin m) (k : Fin c →₀ ℕ) : Prop :=
    ∃ p, ((A *ᵥ p) a).coeff k ≠ 0 ∧ NoLargerTerm w₀ (A *ᵥ p) a k
  have fin (a : Fin m) : {k | Minimal (P a) k}.Finite :=
    (setOfPred_minimal_antichain (P a)).finite_of_partiallyWellOrderedOn
      (Set.isPWO_of_wellQuasiOrderedLE _)
  have ex (a : Fin m) (k : (fin a).toFinset) : P a k := ((fin a).mem_toFinset.mp k.2).prop
  choose p hp using ex
  refine ⟨∏ a, ∏ k : (fin a).toFinset, ((A *ᵥ p a k) a).coeff k,
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hp a k).1, ?_⟩
  intro a k hk
  obtain ⟨k₀, le, min⟩ := exists_minimal_le_of_wellFoundedLT (P a) k hk
  obtain ⟨e, rfl⟩ := exists_add_of_le le
  let x : (fin a).toFinset := ⟨k₀, (fin a).mem_toFinset.mpr min⟩
  refine ⟨(monomial e (1 : R)) • p a x, ?_, ?_⟩
  · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, add_comm k₀ e, coeff_monomial_mul, one_mul]
    exact (Finset.dvd_prod_of_mem (fun k : (fin a).toFinset ↦ ((A *ᵥ p a k) a).coeff k)
      (Finset.mem_univ x)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ a))
  · rw [Matrix.mulVec_smul]
    exact (hp a x).2.monomial_smul e

/-- Outside the zero set of one nonzero element, a homomorphism to a field preserves the ranks of
all slot matrices. -/
private theorem exists_forall_rank_slotMatrix_map_eq [IsDomain R]
    {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)} (hA : Homogeneous w₀ w₁ A) :
    ∃ f : R, f ≠ 0 ∧ ∀ (k : Type) [Field k] (φ : R →+* k), φ f ≠ 0 → ∀ D : ℤ,
      ((slotMatrix w₀ w₁ A D).map φ).rank = (slotMatrix w₀ w₁ A D).rank := by
  classical
  obtain ⟨f, hf, lead⟩ := exists_forall_leadingCoeff_dvd w₀ A
  refine ⟨f, hf, fun k _ φ hφ D ↦ (rank_map_le_of_isDomain φ _).antisymm ?_⟩
  let key (t : Slot c w₀ D) := termKey t.1.1 t.1.2
  have inj : Function.Injective key := termKey_injective.comp Subtype.val_injective
  -- the slots of weight `D` that carry a leading term
  let s : Finset (Slot c w₀ D) := Finset.univ.filter fun t ↦
    ∃ p, ((A *ᵥ p) t.1.1).coeff t.1.2 ≠ 0 ∧ NoLargerTerm w₀ (A *ᵥ p) t.1.1 t.1.2
  have upper : (slotMatrix w₀ w₁ A D).rank ≤ s.card := by
    refine rank_le_card_of_forall_exists_ne_zero _ s fun u hu ↦ ?_
    have slot (t : Slot c w₀ D) : ((A *ᵥ assemble w₁ D u) t.1.1).coeff t.1.2 =
        (slotMatrix w₀ w₁ A D *ᵥ u) t := by
      rw [mulVec_assemble hA]
      exact congrFun (extract_assemble w₀ D _) t
    obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp hu
    obtain ⟨t, ht, max⟩ := (Finset.univ.filter fun t ↦
      (slotMatrix w₀ w₁ A D *ᵥ u) t ≠ 0).exists_max_image key
        ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
    have ht' := (Finset.mem_filter.mp ht).2
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, assemble w₁ D u, ?_, ?_⟩, ht'⟩
    · rwa [slot]
    · intro a' k' deg lt
      have mem : (k'.degree : ℤ) = D - w₀ a' := by
        have := t.2
        omega
      refine (slot ⟨(a', k'), mem⟩).trans ?_
      by_contra ne
      exact (max _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩)).not_gt lt
  refine upper.trans ?_
  have ex (t : Slot c w₀ D) : ∃ p : Fin n → MvPolynomial (Fin c) R, t ∈ s →
      ((A *ᵥ p) t.1.1).coeff t.1.2 ∣ f ∧ NoLargerTerm w₀ (A *ᵥ p) t.1.1 t.1.2 := by
    by_cases ht : t ∈ s
    · obtain ⟨p, hp⟩ := lead _ _ (Finset.mem_filter.mp ht).2
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose p hp using ex
  have slot (t t' : Slot c w₀ D) : ((slotMatrix w₀ w₁ A D).map φ *ᵥ
      fun x ↦ φ (extract w₁ D (p t) x)) t' = φ (((A *ᵥ p t) t'.1.1).coeff t'.1.2) := by
    have e := congrFun (extract_mulVec hA D (p t)) t'
    exact (φ.map_mulVec _ _ t').symm.trans (congrArg φ e.symm)
  refine card_le_rank_of_leading key inj _ s (fun t x ↦ φ (extract w₁ D (p t) x)) ?_ ?_
  · intro t ht
    rw [slot]
    exact ne_zero_of_dvd_ne_zero hφ (map_dvd φ (hp t ht).1)
  · intro t ht t' lt
    rw [slot, (hp t ht).2 _ _ _ lt, map_zero]
    have := t.2
    have := t'.2
    omega

/-- **Generic constancy of the Hilbert function.** Let `A` be a homogeneous matrix over the
polynomials with coefficients in a domain `R`. For some nonzero `f` in `R`, every homomorphism `φ`
from `R` to a field with `φ f ≠ 0` takes `A` to a matrix that has, in every weight, the same rank
as `A` over the field of fractions of `R`. -/
theorem exists_forall_rank_slotMatrix_eq [IsDomain R]
    {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)} (hA : Homogeneous w₀ w₁ A) :
    ∃ f : R, f ≠ 0 ∧ ∀ (k : Type) [Field k] (φ : R →+* k), φ f ≠ 0 → ∀ D : ℤ,
      ((slotMatrix w₀ w₁ A D).map φ).rank =
        ((slotMatrix w₀ w₁ A D).map (algebraMap R (FractionRing R))).rank := by
  obtain ⟨f, hf, h⟩ := exists_forall_rank_slotMatrix_map_eq hA
  have hf' : algebraMap R (FractionRing R) f ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hf
  exact ⟨f, hf, fun k _ φ hφ D ↦ (h k φ hφ D).trans (h _ _ hf' D).symm⟩

end Resolution
