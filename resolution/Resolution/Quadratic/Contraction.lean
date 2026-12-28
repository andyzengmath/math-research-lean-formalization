module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Contraction of exterior powers with a covector

A covector `f` on a module `M` contracts the exterior powers of `M`:
`f ⌟ (m₀ ∧ ⋯ ∧ mₖ) = ∑ᵢ (-1)ⁱ f(mᵢ) m₀ ∧ ⋯ m̂ᵢ ⋯ ∧ mₖ`. On `Rⁿ` the matrices of these maps in the
standard bases of the exterior powers are explicit and compatible with ring homomorphisms.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Resolution

variable {R S M : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M] {n : ℕ}

/-- Contraction lowers the exterior degree by one. -/
theorem contractLeft_mem (f : Module.Dual R M) {k : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^(k + 1) M) : CliffordAlgebra.contractLeft f x ∈ ⋀[R]^k M := by
  induction k generalizing x with
  | zero =>
    rw [ExteriorAlgebra.exteriorPower, zero_add, pow_one] at hx
    obtain ⟨m, rfl⟩ := hx
    rw [CliffordAlgebra.contractLeft_ι, ExteriorAlgebra.exteriorPower, pow_zero]
    exact Submodule.algebraMap_mem _
  | succ k ih =>
    rw [ExteriorAlgebra.exteriorPower, pow_succ'] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem m hm b hb =>
      obtain ⟨m, rfl⟩ := hm
      rw [CliffordAlgebra.contractLeft_ι_mul]
      refine sub_mem (Submodule.smul_mem _ _ hb) ?_
      rw [ExteriorAlgebra.exteriorPower, pow_succ']
      exact Submodule.mul_mem_mul ⟨m, rfl⟩ (ih hb)
    | add x _ y _ hx hy =>
      rw [map_add]
      exact add_mem hx hy

/-- The contraction `⋀ᵏ⁺¹ M → ⋀ᵏ M` with a covector. -/
def contract (f : Module.Dual R M) (k : ℕ) : ⋀[R]^(k + 1) M →ₗ[R] ⋀[R]^k M :=
  (CliffordAlgebra.contractLeft f).restrict fun _ hx ↦ contractLeft_mem f hx

/-- The contraction of a product of vectors, computed in the exterior algebra. -/
theorem contractLeft_ιMulti (f : Module.Dual R M) (k : ℕ) (m : Fin (k + 1) → M) :
    CliffordAlgebra.contractLeft f (ExteriorAlgebra.ιMulti R (k + 1) m) =
      ∑ i : Fin (k + 1), ((-1) ^ (i : ℕ) * f (m i)) •
        ExteriorAlgebra.ιMulti R k (i.removeNth m) := by
  induction k with
  | zero => simp [Algebra.algebraMap_eq_smul_one]
  | succ k ih =>
    rw [Fin.sum_univ_succ, ExteriorAlgebra.ιMulti_succ_apply, CliffordAlgebra.contractLeft_ι_mul,
      ih, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · rw [Fin.val_zero, pow_zero, one_mul, Fin.removeNth_zero]
      rfl
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h : Matrix.vecTail (i.succ.removeNth m) = i.removeNth (Matrix.vecTail m) := by
        ext1 j
        simp [Matrix.vecTail, Fin.removeNth_apply]
      rw [ExteriorAlgebra.ιMulti_succ_apply, h]
      simp [Fin.removeNth_apply, Matrix.vecTail, pow_succ]

theorem contract_ιMulti (f : Module.Dual R M) (k : ℕ) (m : Fin (k + 1) → M) :
    contract f k (exteriorPower.ιMulti R (k + 1) m) =
      ∑ i : Fin (k + 1), ((-1) ^ (i : ℕ) * f (m i)) •
        exteriorPower.ιMulti R k (i.removeNth m) := by
  apply Subtype.ext
  simpa [contract] using contractLeft_ιMulti f k m

theorem contract_contract (f : Module.Dual R M) (k : ℕ) (x : ⋀[R]^(k + 1 + 1) M) :
    contract f k (contract f (k + 1) x) = 0 :=
  Subtype.ext (CliffordAlgebra.contractLeft_contractLeft f x.1)

/-- The covector on `Rⁿ` with the given components. -/
def covector (g : Fin n → R) : Module.Dual R (Fin n → R) := Fintype.linearCombination R g

@[simp] theorem covector_apply (g v : Fin n → R) : covector g v = ∑ i, v i * g i := rfl

/-- The matrix of the contraction with the covector `g` in the standard bases of the exterior
powers: the entry at `J`, `I` is `± gₐ` if `I = J ∪ {a}` with `a ∉ J`, and zero if `I` is not of
this form. The sign is `-1` to the number of the elements of `J` that are smaller than `a`. -/
def koszulMatrix (g : Fin n → R) (k : ℕ) :
    Matrix (Set.powersetCard (Fin n) k) (Set.powersetCard (Fin n) (k + 1)) R :=
  fun J I ↦ ∑ a, if a ∉ J.1 ∧ insert a J.1 = I.1 then (-1) ^ (J.1.filter (· < a)).card * g a else 0

theorem koszulMatrix_map (φ : R →+* S) (g : Fin n → R) (k : ℕ) :
    (koszulMatrix g k).map φ = koszulMatrix (fun i ↦ φ (g i)) k := by
  ext J I
  simp [koszulMatrix, map_sum, apply_ite φ]

/-- The increasing enumeration of a finite set without its member at position `r` is the increasing
enumeration of the remaining set. -/
private theorem orderEmbOfFin_comp_succAbove {I : Finset (Fin n)} {k : ℕ} (hI : I.card = k + 1)
    (r : Fin (k + 1)) (h : (I.erase (I.orderEmbOfFin hI r)).card = k) :
    I.orderEmbOfFin hI ∘ r.succAbove = (I.erase (I.orderEmbOfFin hI r)).orderEmbOfFin h := by
  refine Finset.orderEmbOfFin_unique h (fun j ↦ Finset.mem_erase.2 ⟨?_, ?_⟩)
    ((I.orderEmbOfFin hI).strictMono.comp r.strictMono_succAbove)
  · exact (I.orderEmbOfFin hI).injective.ne (r.succAbove_ne j)
  · exact I.orderEmbOfFin_mem hI _

/-- The member at position `r` of a finite set has exactly `r` smaller members. -/
private theorem card_filter_lt_orderEmbOfFin {I : Finset (Fin n)} {k : ℕ} (hI : I.card = k)
    (r : Fin k) : (I.filter (· < I.orderEmbOfFin hI r)).card = r := by
  have h : I.filter (· < I.orderEmbOfFin hI r) =
      (Finset.Iio r).map (I.orderEmbOfFin hI).toEmbedding := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro ⟨ha, hlt⟩
      obtain ⟨j, rfl⟩ : a ∈ Set.range (I.orderEmbOfFin hI) := by
        rwa [Finset.range_orderEmbOfFin]
      exact ⟨j, (I.orderEmbOfFin hI).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨I.orderEmbOfFin_mem hI j, (I.orderEmbOfFin hI).lt_iff_lt.2 hj⟩
  rw [h, Finset.card_map, Fin.card_Iio]

/-- `koszulMatrix g k` is the matrix of the contraction with the covector `g`. -/
theorem toMatrix_contract (g : Fin n → R) (k : ℕ) :
    LinearMap.toMatrix ((Pi.basisFun R (Fin n)).exteriorPower (k + 1))
      ((Pi.basisFun R (Fin n)).exteriorPower k) (contract (covector g) k) = koszulMatrix g k := by
  ext J ⟨I, hI : I.card = k + 1⟩
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    contract_ιMulti, map_sum, sum_apply, koszulMatrix]
  -- both sides are sums over the members of `I`, listed by their positions `r`
  refine Fintype.sum_of_injective (I.orderEmbOfFin hI) (I.orderEmbOfFin hI).injective _ _
    (fun a ha ↦ ?_) fun r ↦ ?_
  · rw [Finset.range_orderEmbOfFin] at ha
    refine ite_eq_right ?_
    rintro ⟨-, rfl⟩
    exact ha (Finset.mem_insert_self a J.1)
  · have haI : I.orderEmbOfFin hI r ∈ I := I.orderEmbOfFin_mem hI r
    have hcard : (I.erase (I.orderEmbOfFin hI r)).card = k := by
      rw [Finset.card_erase_of_mem haI, hI, Nat.add_sub_cancel]
    have hfam : r.removeNth (⇑(Pi.basisFun R (Fin n)) ∘
        ⇑(Set.powersetCard.ofFinEmbEquiv.symm (⟨I, hI⟩ : Set.powersetCard (Fin n) (k + 1)))) =
        Pi.basisFun R (Fin n) ∘ Set.powersetCard.ofFinEmbEquiv.symm
          (⟨I.erase (I.orderEmbOfFin hI r), hcard⟩ : Set.powersetCard (Fin n) k) :=
      congrArg (⇑(Pi.basisFun R (Fin n)) ∘ ·) (orderEmbOfFin_comp_succAbove hI r hcard)
    have hg : covector g ((⇑(Pi.basisFun R (Fin n)) ∘
        ⇑(Set.powersetCard.ofFinEmbEquiv.symm (⟨I, hI⟩ : Set.powersetCard (Fin n) (k + 1)))) r) =
        g (I.orderEmbOfFin hI r) := by
      simp [Set.powersetCard.ofFinEmbEquiv_symm_apply, Pi.single_apply]
    rw [hfam, ← exteriorPower.ιMulti_family, map_smul, exteriorPower.basis_repr, hg,
      smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hJ : I.erase (I.orderEmbOfFin hI r) = J.1
    · obtain rfl : (⟨I.erase (I.orderEmbOfFin hI r), hcard⟩ : Set.powersetCard (Fin n) k) = J :=
        Subtype.ext hJ
      rw [ite_eq_left rfl, ite_eq_left ⟨Finset.notMem_erase _ _, Finset.insert_erase haI⟩,
        Finset.filter_erase, Finset.erase_eq_of_notMem (by simp), card_filter_lt_orderEmbOfFin]
    · rw [ite_eq_right fun h ↦ hJ (congrArg Subtype.val h).symm, ite_eq_right]
      rintro ⟨hn, h⟩
      exact hJ ((Finset.erase_eq_iff_eq_insert haI hn).2 h.symm)

/-- Exactness can be checked for the maps or for their matrices. -/
theorem koszulMatrix_exact_iff (g : Fin n → R) (k : ℕ) :
    Function.Exact (koszulMatrix g (k + 1)).mulVec (koszulMatrix g k).mulVec ↔
      Function.Exact (contract (covector g) (k + 1)) (contract (covector g) k) := by
  have key (j : ℕ) : (koszulMatrix g j).mulVecLin ∘ₗ
      ((Pi.basisFun R (Fin n)).exteriorPower (j + 1)).equivFun =
        ((Pi.basisFun R (Fin n)).exteriorPower j).equivFun ∘ₗ contract (covector g) j := by
    refine LinearMap.ext fun x ↦ ?_
    rw [← toMatrix_contract]
    exact LinearMap.toMatrix_mulVec_repr _ _ _ x
  exact Function.Exact.iff_of_ladder_linearEquiv (key (k + 1)) (key k)

end Resolution
