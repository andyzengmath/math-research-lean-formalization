module

public import Resolution.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Homogeneous matrices one weight at a time

In each total weight a homogeneous polynomial matrix acts as an ordinary finite matrix on the
coefficients. Exactness, injectivity and the realized Hilbert function are read off from these
matrices.
-/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped Matrix

namespace Resolution

variable {R S : Type} [CommRing R] [CommRing S] {c l m n : ℕ}

/-- The monomials times frame vectors that have total weight `D`. -/
def Slot (c : ℕ) (w : Fin n → ℤ) (D : ℤ) : Type :=
  {x : Fin n × (Fin c →₀ ℕ) // (x.2.degree : ℤ) = D - w x.1}

instance (w : Fin n → ℤ) (D : ℤ) : Finite (Slot c w D) := by
  have fin (b : Fin n) : {k : Fin c →₀ ℕ | (k.degree : ℤ) = D - w b}.Finite :=
    (Finsupp.finite_of_degree_eq (D - w b).toNat).subset fun k (hk : (k.degree : ℤ) = D - w b) ↦
      show k.degree = (D - w b).toNat by omega
  have (b : Fin n) : Finite {k : Fin c →₀ ℕ // (k.degree : ℤ) = D - w b} := (fin b).to_subtype
  exact .of_equiv _ (Equiv.subtypeProdEquivSigmaSubtype
    fun b (k : Fin c →₀ ℕ) ↦ (k.degree : ℤ) = D - w b).symm

instance (w : Fin n → ℤ) (D : ℤ) : Fintype (Slot c w D) := Fintype.ofFinite _

instance (w : Fin n → ℤ) (D : ℤ) : DecidableEq (Slot c w D) := Classical.decEq _

/-- The coefficients of a vector of polynomials in weight `D`. -/
def extract (w : Fin n → ℤ) (D : ℤ) (v : Fin n → MvPolynomial (Fin c) R) : Slot c w D → R :=
  fun x ↦ (v x.1.1).coeff x.1.2

/-- The vector of polynomials of weight `D` with given coefficients. -/
def assemble (w : Fin n → ℤ) (D : ℤ) (u : Slot c w D → R) :
    Fin n → MvPolynomial (Fin c) R :=
  fun b ↦ ∑ x : Slot c w D, if x.1.1 = b then monomial x.1.2 (u x) else 0

/-- The matrix by which a homogeneous matrix acts on coefficients in weight `D`. -/
def slotMatrix (w₀ : Fin m → ℤ) (w₁ : Fin n → ℤ)
    (A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)) (D : ℤ) :
    Matrix (Slot c w₀ D) (Slot c w₁ D) R :=
  fun x y ↦ (A x.1.1 y.1.1 * monomial y.1.2 1).coeff x.1.2

variable {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ} {w₂ : Fin l → ℤ} {D : ℤ}

/-- The coefficients of an assembled vector are the given ones in weight `D` and zero elsewhere. -/
private theorem coeff_assemble (w : Fin n → ℤ) (D : ℤ) (u : Slot c w D → R) (b : Fin n)
    (k : Fin c →₀ ℕ) : (assemble w D u b).coeff k =
      if h : (k.degree : ℤ) = D - w b then u ⟨(b, k), h⟩ else 0 := by
  have other (x : Slot c w D) (ne : x.1 ≠ (b, k)) :
      (if x.1.1 = b then monomial x.1.2 (u x) else 0).coeff k = 0 := by
    split_ifs with e
    · rw [coeff_monomial, ite_eq_right fun e' ↦ ne (Prod.ext e e'.symm)]
    · rfl
  rw [assemble, coeff_sum]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨(b, k), h⟩ fun x ne ↦ other x fun e ↦ ne (Subtype.ext e)]
    simp
  · exact Fintype.sum_eq_zero _ fun x ↦ other x fun e ↦ h (e ▸ x.2 :)

@[simp] theorem extract_assemble (w : Fin n → ℤ) (D : ℤ) (u : Slot c w D → R) :
    extract w D (assemble w D u) = u := by
  funext x
  exact (coeff_assemble w D u x.1.1 x.1.2).trans (dite_eq_left x.2)

theorem ext_of_extract (w : Fin n → ℤ) {u v : Fin n → MvPolynomial (Fin c) R}
    (h : ∀ D, extract w D u = extract w D v) : u = v := by
  funext b
  ext k
  exact congrFun (h (k.degree + w b)) ⟨(b, k), by simp⟩

theorem extract_add (w : Fin n → ℤ) (D : ℤ) (u v : Fin n → MvPolynomial (Fin c) R) :
    extract w D (u + v) = extract w D u + extract w D v := by
  funext x
  simp [extract]

/-- The weight-`D` component of a vector keeps the coefficients in weight `D` and drops the rest. -/
private theorem coeff_assemble_extract (w : Fin n → ℤ) (D : ℤ)
    (v : Fin n → MvPolynomial (Fin c) R) (b : Fin n) (k : Fin c →₀ ℕ) :
    (assemble w D (extract w D v) b).coeff k =
      if (k.degree : ℤ) = D - w b then (v b).coeff k else 0 := by
  rw [coeff_assemble]
  rfl

/-- A vector of polynomials is the sum of its finitely many weight components. -/
theorem exists_sum_assemble (w : Fin n → ℤ) (v : Fin n → MvPolynomial (Fin c) R) :
    ∃ s : Finset ℤ, ∀ t, s ⊆ t → v = ∑ D ∈ t, assemble w D (extract w D v) := by
  refine ⟨Finset.univ.biUnion fun b ↦ (v b).support.image fun k ↦ (k.degree : ℤ) + w b,
    fun t ht ↦ ?_⟩
  funext b
  ext k
  simp only [Finset.sum_apply, coeff_sum, coeff_assemble_extract]
  rw [Finset.sum_eq_single ((k.degree : ℤ) + w b)]
  · simp
  · intro D _ ne
    exact ite_eq_right (by omega)
  · intro h
    have zero : (v b).coeff k = 0 := by
      by_contra ne
      refine h (ht ?_)
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨b, k, mem_support_iff.mpr ne, rfl⟩
    simp [zero]

/-- In weight `D` a matrix acts on assembled vectors through its slot matrix. -/
private theorem extract_mulVec_assemble (A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R))
    (D : ℤ) (u : Slot c w₁ D → R) :
    extract w₀ D (A *ᵥ assemble w₁ D u) = slotMatrix w₀ w₁ A D *ᵥ u := by
  funext x
  have swap : (A *ᵥ assemble w₁ D u) x.1.1 =
      ∑ y : Slot c w₁ D, A x.1.1 y.1.1 * monomial y.1.2 (u y) := by
    simp only [Matrix.mulVec, dotProduct, assemble, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp
  rw [extract, swap, coeff_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [slotMatrix, coeff_mul_monomial']

theorem extract_mulVec {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)}
    (hA : Homogeneous w₀ w₁ A) (D : ℤ) (v : Fin n → MvPolynomial (Fin c) R) :
    extract w₀ D (A *ᵥ v) = slotMatrix w₀ w₁ A D *ᵥ extract w₁ D v := by
  rw [← extract_mulVec_assemble]
  funext ⟨⟨a, k⟩, hk⟩
  simp only [extract, Matrix.mulVec, dotProduct, coeff_sum, coeff_mul]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
  by_cases h : (A a b).coeff p.1 = 0
  · simp [h]
  · have deg := hA a b p.1 h
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, map_add] at hk
    push_cast at hk
    rw [coeff_assemble_extract, ite_eq_left (by omega)]

/-- An assembled vector has no coefficients in the other weights. -/
private theorem extract_assemble_of_ne (w : Fin n → ℤ) {D D' : ℤ} (ne : D' ≠ D)
    (u : Slot c w D → R) : extract w D' (assemble w D u) = 0 := by
  funext x
  refine (coeff_assemble w D u x.1.1 x.1.2).trans (dite_eq_right ?_)
  have := x.2
  omega

theorem mulVec_assemble {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)}
    (hA : Homogeneous w₀ w₁ A) (D : ℤ) (u : Slot c w₁ D → R) :
    A *ᵥ assemble w₁ D u = assemble w₀ D (slotMatrix w₀ w₁ A D *ᵥ u) := by
  refine ext_of_extract w₀ fun D' ↦ ?_
  rcases eq_or_ne D' D with rfl | ne
  · rw [extract_mulVec_assemble, extract_assemble]
  · rw [extract_mulVec hA, extract_assemble_of_ne w₁ ne, extract_assemble_of_ne w₀ ne,
      Matrix.mulVec_zero]

theorem slotMatrix_map (f : R →+* S) (A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R))
    (D : ℤ) : slotMatrix w₀ w₁ (A.map (MvPolynomial.map f)) D = (slotMatrix w₀ w₁ A D).map f := by
  ext x y
  rw [Matrix.map_apply, slotMatrix, slotMatrix, ← coeff_map, map_mul, map_monomial, map_one f,
    Matrix.map_apply]

theorem extract_map (f : R →+* S) (w : Fin n → ℤ) (D : ℤ) (v : Fin n → MvPolynomial (Fin c) R) :
    extract w D (fun b ↦ MvPolynomial.map f (v b)) = fun x ↦ f (extract w D v x) :=
  funext fun x ↦ coeff_map f (v x.1.1) x.1.2

theorem assemble_map (f : R →+* S) (w : Fin n → ℤ) (D : ℤ) (u : Slot c w D → R) :
    (fun b ↦ MvPolynomial.map f (assemble w D u b)) = assemble w D fun x ↦ f (u x) := by
  funext b
  ext k
  rw [coeff_map, coeff_assemble, coeff_assemble]
  split_ifs
  · rfl
  · exact map_zero f

theorem Homogeneous.map {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)}
    (hA : Homogeneous w₀ w₁ A) (f : R →+* S) :
    Homogeneous w₀ w₁ (A.map (MvPolynomial.map f)) := by
  refine fun a b k h ↦ hA a b k fun zero ↦ h ?_
  rw [Matrix.map_apply, coeff_map, zero, map_zero]

theorem Homogeneous.mul {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)}
    {B : Matrix (Fin n) (Fin l) (MvPolynomial (Fin c) R)} (hA : Homogeneous w₀ w₁ A)
    (hB : Homogeneous w₁ w₂ B) : Homogeneous w₀ w₂ (A * B) := by
  intro a b k h
  rw [Matrix.mul_apply, coeff_sum] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [coeff_mul] at hj
  obtain ⟨p, hp, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  have degA := hA a j p.1 (left_ne_zero_of_mul ne)
  have degB := hB j b p.2 (right_ne_zero_of_mul ne)
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, map_add]
  push_cast
  omega

theorem slotMatrix_mul {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)}
    {B : Matrix (Fin n) (Fin l) (MvPolynomial (Fin c) R)} (hA : Homogeneous w₀ w₁ A)
    (hB : Homogeneous w₁ w₂ B) (D : ℤ) :
    slotMatrix w₀ w₂ (A * B) D = slotMatrix w₀ w₁ A D * slotMatrix w₁ w₂ B D := by
  refine Matrix.ext_iff_mulVec.mpr fun u ↦ ?_
  rw [← extract_assemble w₂ D u, ← extract_mulVec (hA.mul hB), ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, extract_mulVec hA, extract_mulVec hB]

/-- A matrix whose `b`-th column has weight `w₁ b` is homogeneous. -/
theorem homogeneous_of_columns {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)}
    (h : ∀ b, ∃ u, (fun a ↦ A a b) = assemble w₀ (w₁ b) u) : Homogeneous w₀ w₁ A := by
  intro a b k ne
  obtain ⟨u, hu⟩ := h b
  by_contra deg
  refine ne ?_
  rw [congrFun hu a, coeff_assemble, dite_eq_right deg]

theorem column_eq_assemble {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)}
    (hA : Homogeneous w₀ w₁ A) (b : Fin n) :
    (fun a ↦ A a b) = assemble w₀ (w₁ b) (extract w₀ (w₁ b) fun a ↦ A a b) := by
  funext a
  ext k
  rw [coeff_assemble_extract]
  split_ifs with h
  · rfl
  · exact of_not_not fun ne ↦ h (hA a b k ne)

/-- The vector assembled from zero coefficients is zero. -/
private theorem assemble_zero (w : Fin n → ℤ) (D : ℤ) :
    assemble w D (0 : Slot c w D → R) = 0 := by
  funext b
  simp [assemble]

/-- The coefficients of the zero vector are zero. -/
private theorem extract_zero (w : Fin n → ℤ) (D : ℤ) :
    extract w D (0 : Fin n → MvPolynomial (Fin c) R) = 0 := by
  funext x
  simp [extract]

/-- Exactness of homogeneous matrices can be tested in each weight. -/
theorem exact_iff_slotMatrix {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)}
    {B : Matrix (Fin n) (Fin l) (MvPolynomial (Fin c) R)} (hA : Homogeneous w₀ w₁ A)
    (hB : Homogeneous w₁ w₂ B) :
    Function.Exact B.mulVec A.mulVec ↔
      ∀ D, Function.Exact (slotMatrix w₁ w₂ B D).mulVec (slotMatrix w₀ w₁ A D).mulVec := by
  constructor
  · intro h D u
    constructor
    · intro hu
      obtain ⟨t, ht⟩ := (h (assemble w₁ D u)).mp (by rw [mulVec_assemble hA, hu, assemble_zero])
      exact ⟨extract w₂ D t, by rw [← extract_mulVec hB, ht, extract_assemble]⟩
    · rintro ⟨t, rfl⟩
      rw [← extract_mulVec_assemble, ← mulVec_assemble hB, (h _).mpr ⟨_, rfl⟩, extract_zero]
  · intro h v
    constructor
    · intro hv
      -- Lift each of the finitely many weight components of `v` and add the lifts.
      have ex (D : ℤ) := (h D (extract w₁ D v)).mp (by rw [← extract_mulVec hA, hv, extract_zero])
      choose t ht using ex
      obtain ⟨s, hs⟩ := exists_sum_assemble w₁ v
      refine ⟨∑ D ∈ s, assemble w₂ D (t D), ?_⟩
      rw [Matrix.mulVec_sum, hs s subset_rfl]
      exact Finset.sum_congr rfl fun D _ ↦ by rw [mulVec_assemble hB, ht]
    · rintro ⟨t, rfl⟩
      refine ext_of_extract w₀ fun D ↦ ?_
      rw [extract_mulVec hA, extract_mulVec hB, (h D _).mpr ⟨_, rfl⟩, extract_zero]

theorem injective_iff_slotMatrix {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)}
    (hA : Homogeneous w₀ w₁ A) :
    Function.Injective A.mulVec ↔ ∀ D, Function.Injective (slotMatrix w₀ w₁ A D).mulVec := by
  constructor
  · intro h D u u' e
    have e' : A *ᵥ assemble w₁ D u = A *ᵥ assemble w₁ D u' := by
      rw [mulVec_assemble hA, mulVec_assemble hA, e]
    rw [← extract_assemble w₁ D u, h e', extract_assemble]
  · intro h v v' e
    refine ext_of_extract w₁ fun D ↦ h D ?_
    rw [← extract_mulVec hA, ← extract_mulVec hA, e]

/-- The linear map that assembles a real vector from its coefficients in weight `D`. -/
private def assembleLin (c : ℕ) (w : Fin n → ℤ) (D : ℤ) :
    (Slot c w D → ℝ) →ₗ[ℝ] Fin n → MvPolynomial (Fin c) ℝ where
  toFun := assemble w D
  map_add' u v := by
    funext b
    simp only [assemble, Pi.add_apply, map_add, ← Finset.sum_add_distrib, ite_add_ite, add_zero]
  map_smul' r u := by
    funext b
    simp only [assemble, Pi.smul_apply, map_smul, Finset.smul_sum, smul_ite, smul_zero,
      RingHom.id_apply]

/-- The vectors of total weight `D` are the assembled ones. -/
private theorem range_assembleLin (w : Fin n → ℤ) (D : ℤ) :
    LinearMap.range (assembleLin c w D) = piece c w D := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩ b k h
    by_contra deg
    exact h ((coeff_assemble w D u b k).trans (dite_eq_right deg))
  · intro hv
    refine ⟨extract w D v, ?_⟩
    funext b
    ext k
    refine (coeff_assemble_extract w D v b k).trans ?_
    split_ifs with h
    · rfl
    · exact of_not_not fun ne ↦ h (hv b k (Ne.symm ne))

/-- The realized Hilbert function is the rank in each weight. -/
theorem hilbert_eq_rank {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) ℝ)}
    (hA : Homogeneous w₀ w₁ A) (D : ℤ) : hilbert w₁ A D = (slotMatrix w₀ w₁ A D).rank := by
  have inj : Function.Injective (assembleLin c w₀ D) :=
    Function.LeftInverse.injective (g := extract w₀ D) (extract_assemble w₀ D)
  have comm : A.mulVecLin.restrictScalars ℝ ∘ₗ assembleLin c w₁ D =
      assembleLin c w₀ D ∘ₗ (slotMatrix w₀ w₁ A D).mulVecLin :=
    LinearMap.ext fun u ↦ mulVec_assemble hA D u
  rw [hilbert, ← range_assembleLin, ← LinearMap.range_comp, comm, LinearMap.range_comp,
    ← Matrix.finrank_range_mulVecLin]
  exact (Submodule.equivMapOfInjective (assembleLin c w₀ D) inj
    (LinearMap.range (slotMatrix w₀ w₁ A D).mulVecLin)).finrank_eq.symm

end Resolution
