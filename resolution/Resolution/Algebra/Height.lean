module

public import Resolution.Algebra.Minors
public import Resolution.Algebra.Syzygy
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal

/-!
# The minors of the second differential

The maximal minors of a differential beyond the first one have no common prime factor. In three
variables a homogeneous ideal without common prime factor contains, modulo a suitable linear form,
all monomials of some degree.
-/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped Matrix

namespace Resolution

/-- The maximal nonzero minors of a differential that is preceded by at least one exact step have
no common prime factor. -/
theorem exists_minor_not_dvd {R : Type} [CommRing R] [IsDomain R] {rank : ℕ → ℕ}
    (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R) {N : ℕ}
    (hN : ∀ i, N < i → rank i = 0)
    (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) {p : R} (hp : Prime p) {i : ℕ}
    (hi : 1 ≤ i) :
    ∃ (I : Fin (D i).rank → Fin (rank i)) (J : Fin (D i).rank → Fin (rank (i + 1))),
      ¬ p ∣ minor (D i) I J := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have prime : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let π := Ideal.Quotient.mk (Ideal.span {p})
  have ker (r : R) : π r = 0 ↔ p ∣ r := Ideal.Quotient.eq_zero_iff_dvd p r
  -- beyond the first differential the complex stays exact modulo `p`
  have exact (j : ℕ) :
      Function.Exact ((D (j + 1 + 1)).map π).mulVec ((D (j + 1)).map π).mulVec :=
    exact_map_of_regular π Ideal.Quotient.mk_surjective
      (fun r hr ↦ (mul_eq_zero.mp hr).resolve_left hp.ne_zero) ker (ex (j + 1)) (ex j)
  -- hence the ranks modulo `p` are the ranks over `R`, by descending induction from the end
  have eq (k : ℕ) : ∀ j, N ≤ j + k → ((D (j + 1)).map π).rank = (D (j + 1)).rank := by
    induction k with
    | zero =>
      intro j le
      have h := hN (j + 1 + 1) (by lia)
      have h₁ := (D (j + 1)).rank_le_card_width
      have h₂ := ((D (j + 1)).map π).rank_le_card_width
      rw [Fintype.card_fin] at h₁ h₂
      lia
    | succ k ih =>
      intro j le
      have h := ih (j + 1) (by lia)
      have h₁ := rank_add_rank_of_exact (ex (j + 1))
      have h₂ := rank_add_rank_of_exact (exact j)
      lia
  obtain ⟨I, J, h⟩ := exists_minor_ne_zero (D := (D (i + 1)).map π) (eq N i (by lia)).ge
  exact ⟨I, J, fun dvd ↦ h ((minor_map π _ I J).trans ((ker _).mpr dvd))⟩

/-- The linear form with coefficients `a`. -/
def linearForm {c : ℕ} (a : Fin c → ℝ) : MvPolynomial (Fin c) ℝ :=
  ∑ i, C (a i) * X i

section LinearForm

variable {c : ℕ}

/-- The elements of a proper homogeneous ideal have no constant term. -/
private theorem le_idealOfVars {I : Ideal (MvPolynomial (Fin c) ℝ)} (ne : I ≠ ⊤)
    (hom : ∀ f ∈ I, ∀ n, homogeneousComponent n f ∈ I) : I ≤ idealOfVars (Fin c) ℝ := by
  intro f hf
  have mem := hom f hf 0
  rw [homogeneousComponent_zero] at mem
  have zero : f.coeff 0 = 0 := by
    by_contra h
    exact ne (I.eq_top_of_isUnit_mem mem ((isUnit_iff_ne_zero.mpr h).map C))
  rw [← pow_one (idealOfVars (Fin c) ℝ), mem_pow_idealOfVars_iff']
  intro x hx
  rwa [(Finsupp.degree_eq_zero_iff x).mp (by lia)]

/-- If none of finitely many ideals contains all variables, then some nonzero linear form lies in
none of them. -/
private theorem exists_linearForm_notMem [NeZero c] {s : Set (Ideal (MvPolynomial (Fin c) ℝ))}
    (fin : s.Finite) (h : ∀ I ∈ s, ¬ idealOfVars (Fin c) ℝ ≤ I) :
    ∃ a : Fin c → ℝ, a ≠ 0 ∧ ∀ I ∈ s, linearForm a ∉ I := by
  classical
  let L := Fintype.linearCombination ℝ (X : Fin c → MvPolynomial (Fin c) ℝ)
  have form (a : Fin c → ℝ) : linearForm a = L a := by
    simp only [L, linearForm, Fintype.linearCombination_apply, smul_eq_C_mul]
  let T : Finset (Subspace ℝ (Fin c → ℝ)) :=
    insert ⊥ (fin.toFinset.image fun I ↦ (I.restrictScalars ℝ).comap L)
  have top : ⊤ ∉ T := by
    intro mem
    rcases Finset.mem_insert.mp mem with eq | mem
    · exact bot_ne_top eq.symm
    · obtain ⟨I, hI, eq⟩ := Finset.mem_image.mp mem
      refine h I (fin.mem_toFinset.mp hI) (Ideal.span_le.mpr ?_)
      rintro _ ⟨i, rfl⟩
      have mem : Pi.single i 1 ∈ (I.restrictScalars ℝ).comap L := eq ▸ Submodule.mem_top
      rwa [Submodule.mem_comap, Fintype.linearCombination_apply_single, one_smul] at mem
  obtain ⟨a, ha⟩ :=
    (Set.ne_univ_iff_exists_notMem _).mp (Subspace.biUnion_ne_univ_of_top_notMem top)
  simp only [Set.mem_iUnion, not_exists] at ha
  refine ⟨a, fun zero ↦ ha ⊥ (Finset.mem_insert_self _ _) zero, fun I hI mem ↦ ?_⟩
  rw [form] at mem
  exact ha _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (fin.mem_toFinset.mpr hI))) mem

/-- The radical of the ideal generated by a homogeneous ideal and a linear form contains all
variables if every homogeneous prime ideal containing both does. -/
private theorem idealOfVars_le_radical {J : Ideal (MvPolynomial (Fin c) ℝ)}
    (hom : ∀ f ∈ J, ∀ n, homogeneousComponent n f ∈ J) (a : Fin c → ℝ)
    (h : ∀ Q : Ideal (MvPolynomial (Fin c) ℝ), Q.IsPrime → J ≤ Q → linearForm a ∈ Q →
      (∀ f ∈ Q, ∀ n, homogeneousComponent n f ∈ Q) → idealOfVars (Fin c) ℝ ≤ Q) :
    idealOfVars (Fin c) ℝ ≤ (J ⊔ Ideal.span {linearForm a}).radical := by
  let _ := gradedAlgebra (σ := Fin c) (R := ℝ)
  have homJ : J.IsHomogeneous (homogeneousSubmodule (Fin c) ℝ) := fun n f hf ↦
    (decomposition.decompose'_apply f n).symm ▸ hom f hf n
  have homL : (Ideal.span {linearForm a}).IsHomogeneous (homogeneousSubmodule (Fin c) ℝ) :=
    Ideal.homogeneous_span _ _ fun _ hx ↦
      ⟨1, hx ▸ .sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X (a i) i⟩
  rw [(homJ.sup homL).radical_eq]
  refine le_sInf fun Q ⟨homQ, le, prime⟩ ↦ ?_
  obtain ⟨leJ, leL⟩ := sup_le_iff.mp le
  exact h Q prime leJ ((Ideal.span_singleton_le_iff_mem _).mp leL) fun f hf n ↦
    homogeneousComponent_mem_of_mem homQ hf n

/-- If `(p) < P < Q` are prime ideals in three variables and `Q` is contained in the ideal of all
variables, then `Q` is that ideal, since the dimension of the polynomial ring is three. -/
private theorem eq_idealOfVars {p : MvPolynomial (Fin 3) ℝ} (hp : Prime p)
    {P Q : Ideal (MvPolynomial (Fin 3) ℝ)} [P.IsPrime] [Q.IsPrime] (h₁ : Ideal.span {p} < P)
    (h₂ : P < Q) (le : Q ≤ idealOfVars (Fin 3) ℝ) : Q = idealOfVars (Fin 3) ℝ := by
  by_contra ne
  have maximal := isPrime_idealOfVars (Fin 3) ℝ
  have principal : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have h₀ : ⊥ < Ideal.span {p} :=
    bot_lt_iff_ne_bot.mpr (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero)
  have dim : (idealOfVars (Fin 3) ℝ).height ≤ ringKrullDim (MvPolynomial (Fin 3) ℝ) :=
    Ideal.height_le_ringKrullDim_of_isPrime
  rw [ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_fin] at dim
  have bound : (idealOfVars (Fin 3) ℝ).height ≤ 3 := WithBot.coe_le_coe.mp dim
  grw [← Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne le ne),
    ← Ideal.height_add_one_le_of_lt_of_isPrime h₂, ← Ideal.height_add_one_le_of_lt_of_isPrime h₁,
    ← Ideal.height_add_one_le_of_lt_of_isPrime h₀, Ideal.height_bot] at bound
  norm_num at bound

end LinearForm

/-- A homogeneous ideal in three variables whose elements have no common prime factor contains all
polynomials of high degree modulo one linear form. -/
theorem exists_linearForm (J : Ideal (MvPolynomial (Fin 3) ℝ))
    (hom : ∀ f ∈ J, ∀ n, homogeneousComponent n f ∈ J)
    (h : ∀ p : MvPolynomial (Fin 3) ℝ, Prime p → ∃ f ∈ J, ¬ p ∣ f) :
    ∃ a : Fin 3 → ℝ, a ≠ 0 ∧ ∃ N : ℕ, ∀ f : MvPolynomial (Fin 3) ℝ, f.IsHomogeneous N →
      f ∈ J ⊔ Ideal.span {linearForm a} := by
  -- choose a linear form outside the minimal primes of `J` other than the ideal of all variables
  obtain ⟨a, ne, ha⟩ := exists_linearForm_notMem
    (J.finite_minimalPrimes_of_isNoetherianRing.subset
      (Set.sep_subset _ fun P ↦ ¬ idealOfVars (Fin 3) ℝ ≤ P)) fun P hP ↦ hP.2
  have rad : idealOfVars (Fin 3) ℝ ≤ (J ⊔ Ideal.span {linearForm a}).radical := by
    refine idealOfVars_le_radical hom a fun Q primeQ le mem homQ ↦ ?_
    obtain ⟨P, minimal, sub⟩ := Ideal.exists_minimalPrimes_le le
    have primeP := minimal.1.1
    by_contra hQ
    have lt : P < Q := lt_of_le_of_ne sub fun eq ↦
      ha P ⟨minimal, fun hP ↦ hQ (hP.trans sub)⟩ (eq ▸ mem)
    -- `P` contains a prime element and is not generated by it, since `J` has no common factor
    obtain ⟨f, hf, hX⟩ := h (X 0) prime_X
    have neP : P ≠ ⊥ := fun eq ↦ by
      have zero : f ∈ P := minimal.1.2 hf
      rw [eq, Ideal.mem_bot] at zero
      exact hX (zero ▸ dvd_zero _)
    obtain ⟨p, hp, prime⟩ := primeP.exists_mem_prime_of_ne_bot neP
    obtain ⟨g, hg, ndvd⟩ := h p prime
    have principal : Ideal.span {p} < P :=
      lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr hp) fun eq ↦
        ndvd (Ideal.mem_span_singleton.mp (eq ▸ minimal.1.2 hg))
    exact hQ (eq_idealOfVars prime principal lt (le_idealOfVars primeQ.ne_top homQ)).ge
  -- some power of the ideal of all variables lies in the sum, and it contains high degrees
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg rad (fg_idealOfVars _ _)
  refine ⟨a, ne, N, fun f hf ↦ hN ((mem_pow_idealOfVars_iff N f).mpr fun x hx ↦ ?_)⟩
  rw [Finsupp.degree_eq_weight_one]
  exact (hf (mem_support_iff.mp hx)).ge

end Resolution
