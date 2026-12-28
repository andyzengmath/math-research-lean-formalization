module

public import Resolution.Algebra.Graded
public import Resolution.Algebra.Syzygy

/-!
# Minimal homogeneous generators

A graded submodule of a free module over `ℝ[y₁, …, y_c]` has finitely many homogeneous generators
without redundancy, and a minimal matrix that ends `c - 1` exact steps is injective.
-/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped Matrix

namespace Resolution

variable {c m n : ℕ} {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ}

/-- Every relation between the columns of `D` has zero constant terms. -/
def Minimal (D : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) ℝ)) : Prop :=
  ∀ v, D *ᵥ v = 0 → ∀ b, (v b).coeff 0 = 0

/-! ### Generators over other rings of coefficients

Kernels have finitely many homogeneous generators over every Noetherian ring of coefficients, and
redundant generators can be deleted over every commutative ring of coefficients. -/

section Coefficients

variable {R : Type} [CommRing R]

/-- The weight components of a relation between the columns of a homogeneous matrix are again
relations. -/
theorem mulVec_assemble_extract_eq_zero {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)}
    (hA : Homogeneous w₀ w₁ A) {v : Fin n → MvPolynomial (Fin c) R} (hv : A *ᵥ v = 0) (D : ℤ) :
    A *ᵥ assemble w₁ D (extract w₁ D v) = 0 := by
  rw [mulVec_assemble hA, ← extract_mulVec hA, hv]
  ext a k
  simp [assemble, extract]

/-- Over a Noetherian ring of coefficients, the kernel of a homogeneous matrix has finitely many
homogeneous generators. -/
theorem exists_kernel_generators_of_isNoetherianRing [IsNoetherianRing R]
    {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)} (hA : Homogeneous w₀ w₁ A) :
    ∃ (q : ℕ) (w : Fin q → ℤ) (B : Matrix (Fin n) (Fin q) (MvPolynomial (Fin c) R)),
      Homogeneous w₁ w B ∧ Function.Exact B.mulVec A.mulVec := by
  classical
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (LinearMap.ker A.mulVecLin)
  choose F hF using exists_sum_assemble (c := c) (R := R) w₁
  -- The columns of `B` are the components of the generators `u ∈ S` in the finitely many weights
  -- `D ∈ S.biUnion F`.
  let e := Fintype.equivFin (S × S.biUnion F)
  let B : Matrix (Fin n) (Fin (Fintype.card (S × S.biUnion F))) (MvPolynomial (Fin c) R) :=
    fun a j ↦ assemble w₁ (e.symm j).2 (extract w₁ (e.symm j).2 (e.symm j).1) a
  have col (j) : B.col j = assemble w₁ (e.symm j).2 (extract w₁ (e.symm j).2 (e.symm j).1) := rfl
  have relation (u) (hu : u ∈ S) : A *ᵥ u = 0 :=
    LinearMap.mem_ker.mp (hS ▸ Submodule.subset_span hu)
  have zero : A * B = 0 := Matrix.ext fun a j ↦
    congrFun (mulVec_assemble_extract_eq_zero hA (relation _ (e.symm j).1.2) _) a
  have le : LinearMap.ker A.mulVecLin ≤ LinearMap.range B.mulVecLin := by
    rw [← hS, Submodule.span_le]
    intro u hu
    rw [hF u _ (Finset.subset_biUnion_of_mem F hu)]
    refine Submodule.sum_mem _ fun D hD ↦ ⟨Pi.single (e (⟨u, hu⟩, ⟨D, hD⟩)) 1, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, col, Equiv.symm_apply_apply]
  refine ⟨_, fun j ↦ (e.symm j).2, B, homogeneous_of_columns fun j ↦ ⟨_, col j⟩, fun v ↦
    ⟨fun hv ↦ le hv, ?_⟩⟩
  rintro ⟨x, rfl⟩
  rw [Matrix.mulVec_mulVec, zero, Matrix.zero_mulVec]

/-- The component of a vector in the weight of its entry `b` has a constant as entry `b`. -/
private theorem assemble_extract_self (w : Fin n → ℤ) (v : Fin n → MvPolynomial (Fin c) R)
    (b : Fin n) : assemble w (w b) (extract w (w b) v) b = C ((v b).coeff 0) := by
  classical
  ext k
  rw [coeff_C]
  split_ifs with hk
  · subst hk
    exact congrFun (extract_assemble w (w b) (extract w (w b) v)) ⟨(b, 0), by simp⟩
  · rw [assemble, coeff_sum]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with hx
    · rw [coeff_monomial, ite_eq_right]
      rintro rfl
      have := x.2
      rw [hx, sub_self] at this
      exact hk ((Finsupp.degree_eq_zero_iff _).mp (by exact_mod_cast this))
    · simp

/-- A column that has a unit as coefficient in some relation between the columns can be deleted
without changing the image. -/
theorem range_mulVecLin_submatrix_succAbove {q : ℕ} (M : Matrix (Fin m) (Fin (q + 1)) R)
    {v : Fin (q + 1) → R} (hv : M *ᵥ v = 0) {b : Fin (q + 1)} (unit : IsUnit (v b)) :
    LinearMap.range (M.submatrix id b.succAbove).mulVecLin = LinearMap.range M.mulVecLin := by
  have split (x) : M *ᵥ x = x b • M.col b + M.submatrix id b.succAbove *ᵥ (x ∘ b.succAbove) := by
    ext a
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ b, mul_comm]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨b.insertNth 0 x, by simp [split]⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨r, hr⟩ := unit
    have := split (x - (x b * ↑r⁻¹) • v)
    exact ⟨(x - (x b * ↑r⁻¹) • v) ∘ b.succAbove, by
      simpa [Matrix.mulVec_sub, Matrix.mulVec_smul, hv, ← hr] using this.symm⟩

/-- The identity matrix is homogeneous. -/
private theorem homogeneous_one (w : Fin n → ℤ) :
    Homogeneous w w (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin c) R)) := by
  classical
  intro a b k h
  rw [Matrix.one_apply] at h
  split_ifs at h <;> simp_all [coeff_one]

/-- The image of a homogeneous matrix has homogeneous generators without redundancy: no relation
between them has a unit as a constant term. -/
theorem exists_irredundant_generators {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) R)}
    (hA : Homogeneous w₀ w₁ A) :
    ∃ (q : ℕ) (w : Fin q → ℤ) (g : Matrix (Fin n) (Fin q) (MvPolynomial (Fin c) R)),
      Homogeneous w₁ w g ∧ LinearMap.range (A * g).mulVecLin = LinearMap.range A.mulVecLin ∧
        ∀ v, (A * g) *ᵥ v = 0 → ∀ b, ¬ IsUnit ((v b).coeff 0) := by
  classical
  let Generated (q : ℕ) : Prop :=
    ∃ (w : Fin q → ℤ) (g : Matrix (Fin n) (Fin q) (MvPolynomial (Fin c) R)),
      Homogeneous w₁ w g ∧ LinearMap.range (A * g).mulVecLin = LinearMap.range A.mulVecLin
  have ex : ∃ q, Generated q := ⟨n, w₁, 1, homogeneous_one w₁, by rw [Matrix.mul_one]⟩
  obtain ⟨q, ⟨w, g, hg, hr⟩, least⟩ : ∃ q, Generated q ∧ ∀ q' < q, ¬ Generated q' :=
    ⟨Nat.find ex, Nat.find_spec ex, fun _ ↦ Nat.find_min ex⟩
  refine ⟨q, w, g, hg, hr, fun v hv b hb ↦ ?_⟩
  obtain _ | q := q
  · exact b.elim0
  have relation := mulVec_assemble_extract_eq_zero (hA.mul hg) hv (w b)
  have unit : IsUnit (assemble w (w b) (extract w (w b) v) b) :=
    assemble_extract_self w v b ▸ hb.map C
  exact least q q.lt_succ_self ⟨w ∘ b.succAbove, g.submatrix id b.succAbove,
    fun a j ↦ hg a (b.succAbove j),
    (range_mulVecLin_submatrix_succAbove (A * g) relation unit).trans hr⟩

end Coefficients

/-! ### Minimal generators over the real numbers -/

/-- The image of a homogeneous matrix has minimal homogeneous generators. -/
theorem exists_minimal_generators {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) ℝ)}
    (hA : Homogeneous w₀ w₁ A) :
    ∃ (q : ℕ) (w : Fin q → ℤ) (g : Matrix (Fin n) (Fin q) (MvPolynomial (Fin c) ℝ)),
      Homogeneous w₁ w g ∧
        LinearMap.range (A * g).mulVecLin = LinearMap.range A.mulVecLin ∧ Minimal (A * g) := by
  obtain ⟨q, w, g, hg, hr, irredundant⟩ := exists_irredundant_generators hA
  exact ⟨q, w, g, hg, hr, fun v hv b ↦
    by_contra fun hb ↦ irredundant v hv b (isUnit_iff_ne_zero.mpr hb)⟩

/-- The kernel of a homogeneous matrix has finitely many homogeneous generators. -/
theorem exists_kernel_generators {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) ℝ)}
    (hA : Homogeneous w₀ w₁ A) :
    ∃ (q : ℕ) (w : Fin q → ℤ) (B : Matrix (Fin n) (Fin q) (MvPolynomial (Fin c) ℝ)),
      Homogeneous w₁ w B ∧ Function.Exact B.mulVec A.mulVec :=
  exists_kernel_generators_of_isNoetherianRing hA

/-- A matrix whose image is the kernel of a minimal matrix has no constant terms. -/
theorem Minimal.map_constantCoeff_eq_zero {l : ℕ}
    {D : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) ℝ)} (min : Minimal D)
    {N : Matrix (Fin n) (Fin l) (MvPolynomial (Fin c) ℝ)}
    (ex : Function.Exact N.mulVec D.mulVec) : N.map constantCoeff = 0 := by
  ext b j
  have := min (N *ᵥ Pi.single j 1) ((ex _).mpr ⟨_, rfl⟩) b
  rwa [Matrix.mulVec_single_one] at this

/-- A minimal homogeneous matrix in `c` variables followed by `c - 1` exact steps is injective. -/
theorem injective_of_minimal (hc : 1 ≤ c) {D : Matrix (Fin m) (Fin n) (MvPolynomial (Fin c) ℝ)}
    (hD : Homogeneous w₀ w₁ D) (min : Minimal D) (syz : Syz (c - 1) D) :
    Function.Injective D.mulVec := by
  -- `N = B * g` is a minimal matrix whose image is the kernel of `D`, and the image of `M` is the
  -- kernel of `N`.
  obtain ⟨_, _, B, hB, exB⟩ := exists_kernel_generators hD
  obtain ⟨q, _, g, hg, hr, minN⟩ := exists_minimal_generators hB
  have exN : Function.Exact (B * g).mulVec D.mulVec := fun v ↦
    (exB v).trans (SetLike.ext_iff.mp hr v).symm
  obtain ⟨_, _, M, _, exM⟩ := exists_kernel_generators (hB.mul hg)
  -- Both matrices vanish at the origin, but they stay exact there, so `N` has no columns.
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hc
  have ex := exact_constantCoeff exM ⟨m, D, exN, syz⟩
  rw [min.map_constantCoeff_eq_zero exN, minN.map_constantCoeff_eq_zero exM] at ex
  have empty : IsEmpty (Fin q) := by
    obtain ⟨t, ht⟩ := (ex fun _ ↦ 1).mp (Matrix.zero_mulVec _)
    rw [Matrix.zero_mulVec] at ht
    exact ⟨fun j ↦ zero_ne_one (congrFun ht j)⟩
  refine (injective_iff_map_eq_zero D.mulVecLin).mpr fun v hv ↦ ?_
  obtain ⟨t, rfl⟩ := (exN v).mp hv
  rw [Subsingleton.elim t 0, Matrix.mulVec_zero]

end Resolution
