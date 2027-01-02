module

public import Resolution.Perfection.Basic
public import Resolution.Quadratic.Kernel
public import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Regular.IsSMulRegular
import all Resolution.Quadratic.Complex
import all Resolution.Quadratic.Kernel

/-!
# The quotient by the foliation in terms of the Schur complement

Let `B` be a smooth family of quadratic forms on `ℝⁿ⁺¹`. In a given frame let `C` be the block of
the matrix of `B` that is obtained by removal of the row and the column with the index `k`, let `c`
be the diagonal entry with this index, and let `b` be the remaining part of this column. If `C` is
invertible at the parameter `s`, the Schur complement `λ = c - bᵗ C⁻¹ b` is a smooth function near
`s`, and `det C · λ` is the determinant of the matrix.

Let `R` be the ring of smooth germs at a point `(s, y)` of the tube, and let `D` be the quotient of
`R` by the components of the covector `B(ξ, ·)` that belong to the block. Modulo these components
the remaining component of the covector is the product `λ t`, where `t` is the fibre coordinate with
the index `k`. At the common zeros of the components of the block these components form a regular
family in `R`; at all other points one of them is a unit. In both cases the exterior complex of
these components resolves `D`. The complex of the whole covector is the mapping cone of the
multiplication by the remaining component on this complex. This component acts on `D` as `λ t`, so
the first homology of the complex of the whole covector is the annihilator of `λ t` in `D`. Since
`t` is a non-zero-divisor on `D` (`isSMulRegular_coordinate`), this is the annihilator of `λ`
(`torsionBy_component_eq`).

By `quadraticHomologyEquiv` the first homology is isomorphic to the quotient of the module of all
fields that are tangent to the fibres of the map `(s, ξ) ↦ (s, B(s)(ξ, ξ))`
(`quadraticTangentModule`) by the quadratic-orbit foliation (`quadraticModule`). This gives the
formula of Remark 9.2 of the paper.

* `schurHomologyEquiv`, `schurHomologyFrameEquiv`: the first homology of the exterior complex is
  isomorphic to the annihilator of `λ` in `D`, for the standard frame and for an arbitrary smooth
  frame, with an arbitrary index `k`. Here `B` need not be symmetric.
* `quadraticSchurEquiv`: the quotient is isomorphic to the annihilator of `λ` in `D`, for the
  standard frame and an arbitrary index `k`. The class of a field is represented by its component
  with this index (`quadraticSchurEquiv_mk`).
* `quadraticSchurFrameEquiv`: the same statement for an arbitrary smooth frame.
* `exists_frame_det_ne_zero`: if the corank of `B(s)` is at most one, there is a frame with an
  invertible block at all parameters near `s`.
* `quadraticModule_eq_and_subsingleton`: the quotient and the ring `D` are zero at the points at
  which one of the components of the block does not vanish.
* `schurComplement_map_germOn_eq_iff`: the values of the function `λ`.
* `isSMulRegular_schurComplement_iff`: the quotient is zero if and only if `λ` is a non-zero-divisor
  on `D`. This holds if the parameters at which `B` is nondegenerate are dense
  (`isSMulRegular_schurComplement`).
* `quadraticDegenerateFrameEquiv`: if `B` is degenerate at all parameters near `s`, then `λ = 0`,
  and the quotient is isomorphic to `D`.
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

/-! ### The Schur complement of a matrix -/

section SchurComplement

variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

/-- The Schur complement `c - bᵗ C⁻¹ b'` of the block `C` in a square matrix, where `C` is obtained
by removal of the row and the column with the index `k`, the number `c` is the diagonal entry with
this index, and `bᵗ` and `b'` are the remaining parts of this row and this column. It is of interest
only if `C` is invertible. -/
def schurComplement (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : Fin (n + 1)) : R :=
  A k k - (fun j ↦ A k (k.succAbove j)) ⬝ᵥ
    (A.submatrix k.succAbove k.succAbove)⁻¹ *ᵥ fun i ↦ A (k.succAbove i) k

/-- The determinant of a matrix is the product of the determinant of an invertible block and the
Schur complement of this block. -/
theorem det_eq_det_mul_schurComplement {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    {k : Fin (n + 1)} (unit : IsUnit (A.submatrix k.succAbove k.succAbove).det) :
    A.det = (A.submatrix k.succAbove k.succAbove).det * schurComplement A k := by
  let e : Fin n ⊕ PUnit.{1} ≃ Fin (n + 1) :=
    ((finSuccEquiv' k).trans (Equiv.optionEquivSumPUnit (Fin n))).symm
  have blocks : A.submatrix e e = Matrix.fromBlocks (A.submatrix k.succAbove k.succAbove)
      (Matrix.of fun i _ ↦ A (k.succAbove i) k) (Matrix.of fun _ j ↦ A k (k.succAbove j))
      (Matrix.of fun _ _ ↦ A k k) := by
    ext (i | i) (j | j) <;> simp [e]
  let : Invertible (A.submatrix k.succAbove k.succAbove) :=
    Matrix.invertibleOfIsUnitDet _ unit
  rw [← Matrix.det_submatrix_equiv_self e A, blocks, Matrix.det_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv]
  refine congrArg _ ((Matrix.det_unique _).trans ?_)
  rw [schurComplement, Matrix.dotProduct_mulVec]
  rfl

/-- The Schur complement of an invertible block is compatible with ring homomorphisms. -/
theorem schurComplement_map (φ : R →+* S) {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    {k : Fin (n + 1)} (unit : IsUnit (A.submatrix k.succAbove k.succAbove).det) :
    schurComplement (A.map φ) k = φ (schurComplement A k) := by
  have inverse : ((A.map φ).submatrix k.succAbove k.succAbove)⁻¹ =
      (A.submatrix k.succAbove k.succAbove)⁻¹.map φ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.submatrix_map, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ unit]
    simp
  have column : φ ∘ ((A.submatrix k.succAbove k.succAbove)⁻¹ *ᵥ fun i ↦ A (k.succAbove i) k) =
      (A.submatrix k.succAbove k.succAbove)⁻¹.map φ *ᵥ fun i ↦ φ (A (k.succAbove i) k) :=
    _root_.funext fun i ↦ RingHom.map_mulVec φ _ _ i
  rw [schurComplement, schurComplement, inverse, map_sub, RingHom.map_dotProduct, column]
  rfl

/-- Elimination with an invertible block. The component with the index `k` of `A w`, minus the
combination `∑ᵢ (bᵗ C⁻¹)ᵢ (A w)ᵢ` of the other components, is the product of the Schur complement
and the component `wₖ`. -/
theorem mulVec_sub_sum_eq_schurComplement_mul {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    {k : Fin (n + 1)} (unit : IsUnit (A.submatrix k.succAbove k.succAbove).det)
    (w : Fin (n + 1) → R) :
    (A *ᵥ w) k - ∑ i, ((fun j ↦ A k (k.succAbove j)) ᵥ*
      (A.submatrix k.succAbove k.succAbove)⁻¹) i * (A *ᵥ w) (k.succAbove i) =
        schurComplement A k * w k := by
  have split (i : Fin (n + 1)) :
      (A *ᵥ w) i = A i k * w k + ∑ j, A i (k.succAbove j) * w (k.succAbove j) :=
    Fin.sum_univ_succAbove _ k
  set r := (fun j ↦ A k (k.succAbove j)) ᵥ* (A.submatrix k.succAbove k.succAbove)⁻¹ with hr
  have row (j : Fin n) : ∑ i, r i * A (k.succAbove i) (k.succAbove j) = A k (k.succAbove j) := by
    have : r ᵥ* A.submatrix k.succAbove k.succAbove = fun j ↦ A k (k.succAbove j) := by
      rw [hr, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ unit, Matrix.vecMul_one]
    exact congrFun this j
  have swap : ∑ i, r i * ∑ j, A (k.succAbove i) (k.succAbove j) * w (k.succAbove j) =
      ∑ j, A k (k.succAbove j) * w (k.succAbove j) := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, row]
  have last : ∑ i, r i * (A (k.succAbove i) k * w k) =
      (r ⬝ᵥ fun i ↦ A (k.succAbove i) k) * w k := by
    simp only [dotProduct, Finset.sum_mul, mul_assoc]
  simp only [split, mul_add, Finset.sum_add_distrib]
  rw [swap, last, schurComplement, Matrix.dotProduct_mulVec, ← hr]
  ring

end SchurComplement

/-! ### The first homology of a covector -/

section Homology

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {n : ℕ}

/-- The contractions of exterior powers are compatible with linear maps. -/
theorem contract_map (f : Module.Dual R N) (φ : M →ₗ[R] N) (k : ℕ) (x : ⋀[R]^(k + 1) M) :
    contract f k (exteriorPower.map (k + 1) φ x) =
      exteriorPower.map k φ (contract (f ∘ₗ φ) k x) := by
  have same : contract f k ∘ₗ exteriorPower.map (k + 1) φ =
      exteriorPower.map k φ ∘ₗ contract (f ∘ₗ φ) k := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      exteriorPower.map_apply_ιMulti, contract_ιMulti, map_sum, map_smul]
    rfl
  exact DFunLike.congr_fun same x

/-- An element of the first exterior power is a cycle if and only if the covector annihilates the
corresponding vector. -/
theorem mem_ker_contract_zero_iff (f : Module.Dual R M) (x : ⋀[R]^1 M) :
    x ∈ LinearMap.ker (contract f 0) ↔ f (exteriorPower.oneEquiv R M x) = 0 := by
  rw [← LinearMap.mem_ker, ← map_ker_contract_zero, Submodule.mem_map_equiv,
    LinearEquiv.symm_apply_apply]

/-- The class of the coordinate with the index `k` of a cycle of exterior degree one, modulo the
ideal generated by the members of the family `g`. -/
def cycleCoordinate (b : Module.Basis (Fin (n + 1)) R M) (f : Module.Dual R M) (k : Fin (n + 1))
    (g : Fin n → R) : LinearMap.ker (contract f 0) →ₗ[R] R ⧸ Ideal.span (Set.range g) :=
  (Ideal.span (Set.range g)).mkQ ∘ₗ b.coord k ∘ₗ (exteriorPower.oneEquiv R M).toLinearMap ∘ₗ
    (LinearMap.ker (contract f 0)).subtype

variable {b : Module.Basis (Fin (n + 1)) R M} {f : Module.Dual R M} {k : Fin (n + 1)}
  {g : Fin n → R}

/-- If `g` consists of the values of a covector on all basis vectors except `b k`, then modulo the
ideal generated by `g` the value of the covector on a vector is the product of the coordinate with
the index `k` and the value on `b k`. -/
private theorem sub_mul_mem_span (hg : ∀ i, f (b (k.succAbove i)) = g i) (m : M) :
    f m - b.coord k m * f (b k) ∈ Ideal.span (Set.range g) := by
  have expand : f m = b.coord k m * f (b k) + ∑ i, b.coord (k.succAbove i) m * g i := by
    conv_lhs => rw [← b.sum_repr m, map_sum, Fin.sum_univ_succAbove _ k]
    simp [hg]
  rw [expand, add_sub_cancel_left]
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- The coordinate with the index `k` of a boundary belongs to the ideal generated by the values on
the other basis vectors. -/
private theorem coord_boundary_mem_span (hg : ∀ i, f (b (k.succAbove i)) = g i)
    (x : ⋀[R]^2 M) : b.coord k (exteriorPower.oneEquiv R M (contract f 1 x)) ∈
      Ideal.span (Set.range g) := by
  have zero : (Ideal.span (Set.range g)).mkQ ∘ₗ b.coord k ∘ₗ
      (exteriorPower.oneEquiv R M).toLinearMap ∘ₗ contract f 1 = 0 := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    change b.coord k (exteriorPower.oneEquiv R M (contract f 1 (exteriorPower.ιMulti R 2 v))) ∈ _
    rw [oneEquiv_contract_ιMulti, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have split : f (v 0) * b.coord k (v 1) - f (v 1) * b.coord k (v 0) =
        b.coord k (v 1) * (f (v 0) - b.coord k (v 0) * f (b k)) -
          b.coord k (v 0) * (f (v 1) - b.coord k (v 1) * f (b k)) := by ring
    rw [split]
    exact sub_mem (Ideal.mul_mem_left _ _ (sub_mul_mem_span hg _))
      (Ideal.mul_mem_left _ _ (sub_mul_mem_span hg _))
  exact (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun zero x)

/-- If the complex of the covector with the components `g` has no first homology, a cycle whose
coordinate with the index `k` belongs to the ideal generated by `g` is a boundary. -/
private theorem exists_boundary (hg : ∀ i, f (b (k.succAbove i)) = g i)
    (exact : Function.Exact (contract (covector g) 1) (contract (covector g) 0))
    {z : ⋀[R]^1 M} (hz : z ∈ LinearMap.ker (contract f 0))
    (mem : b.coord k (exteriorPower.oneEquiv R M z) ∈ Ideal.span (Set.range g)) :
    ∃ x, contract f 1 x = z := by
  set m := exteriorPower.oneEquiv R M z with hm
  rw [mem_ker_contract_zero_iff, ← hm] at hz
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp mem
  -- the other coordinates of the cycle after subtraction of a boundary
  let u : Fin n → R := fun i ↦ b.coord (k.succAbove i) m + c i * f (b k)
  let φ : (Fin n → R) →ₗ[R] M := Fintype.linearCombination R fun i ↦ b (k.succAbove i)
  have hφ : f ∘ₗ φ = covector g := by
    refine LinearMap.ext fun v ↦ ?_
    simp [φ, Fintype.linearCombination_apply, hg]
  have hm_sum : m = b.coord k m • b k + ∑ i, b.coord (k.succAbove i) m • b (k.succAbove i) := by
    conv_lhs => rw [← b.sum_repr m, Fin.sum_univ_succAbove _ k]
    rfl
  have hu : covector g u = 0 := by
    have value : f m = b.coord k m * f (b k) + ∑ i, b.coord (k.succAbove i) m * g i := by
      conv_lhs => rw [hm_sum]
      simp [hg]
    rw [hz, ← hc, Finset.sum_mul, ← Finset.sum_add_distrib] at value
    rw [covector_apply, value]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [u]; ring
  obtain ⟨w, hw⟩ := (exact ((exteriorPower.oneEquiv R (Fin n → R)).symm u)).mp
    ((mem_ker_contract_zero_iff _ _).mpr (by rwa [LinearEquiv.apply_symm_apply]))
  refine ⟨exteriorPower.map 2 φ w + ∑ i, c i • exteriorPower.ιMulti R 2 ![b (k.succAbove i), b k],
    (exteriorPower.oneEquiv R M).injective ?_⟩
  have first : exteriorPower.oneEquiv R M (contract f 1 (exteriorPower.map 2 φ w)) = φ u := by
    rw [contract_map, hφ, hw]
    exact (DFunLike.congr_fun (exteriorPower.oneEquiv_naturality φ) _).trans
      (congrArg φ (LinearEquiv.apply_symm_apply _ u))
  have second (i : Fin n) : exteriorPower.oneEquiv R M (contract f 1
      (exteriorPower.ιMulti R 2 ![b (k.succAbove i), b k])) =
        g i • b k - f (b k) • b (k.succAbove i) := by
    rw [oneEquiv_contract_ιMulti]
    simp [hg]
  rw [map_add, map_add, first, map_sum, map_sum]
  simp only [map_smul, second]
  rw [← hm]
  conv_rhs => rw [hm_sum, ← hc]
  simp only [φ, u, Fintype.linearCombination_apply, add_smul, smul_sub, smul_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_smul]
  abel

/-- If the complex of the covector with the components `g` has no first homology, the cycles whose
coordinate with the index `k` belongs to the ideal generated by `g` are the boundaries. -/
private theorem ker_cycleCoordinate (hg : ∀ i, f (b (k.succAbove i)) = g i)
    (exact : Function.Exact (contract (covector g) 1) (contract (covector g) 0)) :
    LinearMap.ker (cycleCoordinate b f k g) =
      (LinearMap.range (contract f 1)).submoduleOf (LinearMap.ker (contract f 0)) := by
  ext z
  rw [LinearMap.mem_ker, Submodule.mem_submoduleOf, LinearMap.mem_range]
  refine (Submodule.Quotient.mk_eq_zero _).trans ⟨exists_boundary hg exact z.2, ?_⟩
  rintro ⟨x, hx⟩
  have := coord_boundary_mem_span hg x
  rwa [hx] at this

/-- Modulo the ideal generated by `g` let the value of `f` on `b k` be the product of `l` and a
non-zero-divisor `t`. Then the classes of the coordinates with the index `k` of the cycles are the
classes that are annihilated by `l`. -/
private theorem range_cycleCoordinate (hg : ∀ i, f (b (k.succAbove i)) = g i) {l t : R}
    (factor : f (b k) - l * t ∈ Ideal.span (Set.range g))
    (regular : ∀ a, a * t ∈ Ideal.span (Set.range g) → a ∈ Ideal.span (Set.range g)) :
    LinearMap.range (cycleCoordinate b f k g) =
      Submodule.torsionBy R (R ⧸ Ideal.span (Set.range g)) l := by
  refine le_antisymm ?_ fun q hq ↦ ?_
  · rintro _ ⟨z, rfl⟩
    rw [Submodule.mem_torsionBy_iff]
    refine (Submodule.Quotient.mk_eq_zero _).mpr (regular _ ?_)
    have zero := (mem_ker_contract_zero_iff f _).mp z.2
    have split : l • b.coord k (exteriorPower.oneEquiv R M z.1) * t =
        -(b.coord k (exteriorPower.oneEquiv R M z.1) * (f (b k) - l * t)) -
          (f (exteriorPower.oneEquiv R M z.1) -
            b.coord k (exteriorPower.oneEquiv R M z.1) * f (b k)) := by
      rw [zero, smul_eq_mul]
      ring
    change l • b.coord k (exteriorPower.oneEquiv R M z.1) * t ∈ _
    rw [split]
    exact sub_mem (neg_mem (Ideal.mul_mem_left _ _ factor)) (sub_mul_mem_span hg _)
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.mem_torsionBy_iff, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      smul_eq_mul] at hq
    have mem : a * f (b k) ∈ Ideal.span (Set.range g) := by
      have split : a * f (b k) = a * (f (b k) - l * t) + t * (l * a) := by ring
      rw [split]
      exact add_mem (Ideal.mul_mem_left _ _ factor) (Ideal.mul_mem_left _ _ hq)
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp mem
    let m : M := a • b k - ∑ i, c i • b (k.succAbove i)
    have zero : f m = 0 := by simp [m, hg, hc]
    refine ⟨⟨(exteriorPower.oneEquiv R M).symm m, ?_⟩, ?_⟩
    · rw [mem_ker_contract_zero_iff, LinearEquiv.apply_symm_apply, zero]
    · have coordinate : b.coord k m = a := by simp [m]
      change Submodule.Quotient.mk (b.coord k (exteriorPower.oneEquiv R M
        ((exteriorPower.oneEquiv R M).symm m))) = _
      rw [LinearEquiv.apply_symm_apply, coordinate]

/-- **The first homology of a covector.** Let `b` be a basis of a free module, `f` a covector and
`g` the family of the values of `f` on all basis vectors except `b k`. Suppose that the complex of
the covector with the components `g` has no first homology, and that modulo the ideal generated by
`g` the value `f (b k)` is the product of `l` and a non-zero-divisor `t`. Then the first homology of
the complex of `f` is isomorphic to the annihilator of `l` in the quotient `D` of the ring by this
ideal. The isomorphism takes the class of a cycle to the class of its coordinate with the
index `k`. -/
def contractHomologyEquiv (hg : ∀ i, f (b (k.succAbove i)) = g i)
    (exact : Function.Exact (contract (covector g) 1) (contract (covector g) 0)) {l t : R}
    (factor : f (b k) - l * t ∈ Ideal.span (Set.range g))
    (regular : ∀ a, a * t ∈ Ideal.span (Set.range g) → a ∈ Ideal.span (Set.range g)) :
    contractHomology f 0 ≃ₗ[R] Submodule.torsionBy R (R ⧸ Ideal.span (Set.range g)) l :=
  (Submodule.quotEquivOfEq _ _ (by exact (ker_cycleCoordinate hg exact).symm)).trans
    ((cycleCoordinate b f k g).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (by exact range_cycleCoordinate hg factor regular)))

/-- The isomorphism takes the class of a cycle to the class of its coordinate with the index `k`. -/
theorem contractHomologyEquiv_mk (hg : ∀ i, f (b (k.succAbove i)) = g i)
    (exact : Function.Exact (contract (covector g) 1) (contract (covector g) 0)) {l t : R}
    (factor : f (b k) - l * t ∈ Ideal.span (Set.range g))
    (regular : ∀ a, a * t ∈ Ideal.span (Set.range g) → a ∈ Ideal.span (Set.range g))
    (z : LinearMap.ker (contract f 0)) :
    (contractHomologyEquiv hg exact factor regular (Submodule.Quotient.mk z)).1 =
      Ideal.Quotient.mk _ (b.coord k (exteriorPower.oneEquiv R M z.1)) :=
  rfl

end Homology

/-! ### Frames and germs -/

section Frames

variable {R : Type} [CommRing R] {n : ℕ} {g h : Matrix (Fin n) (Fin n) R}

/-- The basis of `Rⁿ` that consists of the columns of an invertible matrix `h`. The coordinates of a
vector `v` in this basis are the components of `g v`, where `g` is the inverse of `h`. -/
def frameBasis (hg : h * g = 1) : Module.Basis (Fin n) R (Fin n → R) :=
  .ofEquivFun (Matrix.toLin'OfInv hg (mul_eq_one_comm.mp hg))

/-- The vectors of the basis are the columns of `h`. -/
theorem frameBasis_apply (hg : h * g = 1) (i a : Fin n) : frameBasis hg i a = h a i := by
  rw [frameBasis, Module.Basis.coe_ofEquivFun]
  change (h *ᵥ Pi.single i 1) a = h a i
  rw [Matrix.mulVec_single_one]
  rfl

end Frames

section Germs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {n : ℕ}

/-- The germ of a function of the parameter as the germ of a function on the tube that is constant
along the fibres. -/
def parameterGerm (s : E) (y : Coord n) : SmoothGerm s →+* SmoothGerm (s, y) :=
  germComp (q := Prod.fst) (p := (s, y)) (.of_contDiff contDiff_fst)

/-- The germ of a smooth function on `V`, regarded as a function on the tube, is the germ of the
constant polynomial with this coefficient. -/
theorem parameterGerm_germOn (s : V) (y : Coord n) (a : smoothOn V) :
    parameterGerm (s : E) y (germOn s a) = toGerm s y (MvPolynomial.C a) := by
  refine (germAt_eq_iff (f := fun x : E × Coord n ↦ extend a.1 x.1)
    (hf := SmoothNear.comp (q := Prod.fst) (p := ((s : E), y)) (smoothNear_extend a s)
      (.of_contDiff contDiff_fst)) (hg := smoothNear_value _ s y)).mpr ?_
  filter_upwards [(isOpen_tube V n).mem_nhds s.2] with x hx
  exact (extend_of_mem _ hx).trans (value_C a hx).symm

/-- A component of the covector depends only on the row of the matrix with the same index. -/
private theorem gradient_congr {A B : Matrix (Fin n) (Fin n) (smoothOn V)} {i j : Fin n}
    (row : A i = B j) : gradient A i = gradient B j := by
  simp only [gradient, row]

/-- The values of the covector `B(ξ, ·)` on the vectors of a frame, which are the columns of `h`,
are the components of the covector with the matrix `hᵀ B`. -/
private theorem germCovector_frameBasis {B g h : Matrix (Fin n) (Fin n) (smoothOn V)} (s : V)
    (y : Coord n) (hg : h.map ((toGerm s y).comp MvPolynomial.C) *
      g.map ((toGerm s y).comp MvPolynomial.C) = 1) (i : Fin n) :
    germCovector B s y (frameBasis hg i) = toGerm s y (gradient (hᵀ * B) i) := by
  rw [gradient_mul, map_sum, germCovector, covector_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [frameBasis_apply, map_mul]
  rfl

end Germs

/-! ### The covector in a frame with an invertible block -/

section Block

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {n : ℕ}
  {B g h L Q : Matrix (Fin (n + 1)) (Fin (n + 1)) (smoothOn V)} {k : Fin (n + 1)} {s : V}

/-- If a block is invertible at the parameter `s`, its determinant is a unit in the ring of germs at
`s`. -/
private theorem isUnit_det_block
    (block : ((Q.submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0) :
    IsUnit ((Q.map (germOn s)).submatrix k.succAbove k.succAbove).det := by
  have germ : ((Q.map (germOn s)).submatrix k.succAbove k.succAbove).det =
      germOn s (Q.submatrix k.succAbove k.succAbove).det := by
    rw [RingHom.map_det]
    rfl
  have value : ((Q.submatrix k.succAbove k.succAbove).map (evalAt s)).det =
      (Q.submatrix k.succAbove k.succAbove).det.1 s :=
    (AlgHom.map_det (evalAt s) _).symm
  rw [germ]
  exact isUnit_germAt (hf := smoothNear_extend _ s) (by rwa [extend_coe, ← value])

/-- Modulo the components of the covector with the matrix `L = Q g` that belong to the invertible
block, the remaining component is the product of the Schur complement and the fibre coordinate with
the index `k`. -/
private theorem sub_schurComplement_mul_mem_span (hQ : Q * g = L)
    (block : ((Q.submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0)
    (y : Coord (n + 1)) :
    toGerm s y (gradient L k) -
        parameterGerm (s : E) y (schurComplement (Q.map (germOn s)) k) *
          toGerm s y (gradient g k) ∈
      Ideal.span (Set.range fun i : Fin n ↦ toGerm s y (gradient L (k.succAbove i))) := by
  have unit := isUnit_det_block block
  set A := (Q.map (germOn s)).map (parameterGerm (s : E) y) with hA
  have unit' : IsUnit (A.submatrix k.succAbove k.succAbove).det := by
    have := unit.map (parameterGerm (s : E) y)
    rwa [RingHom.map_det] at this
  have component (i : Fin (n + 1)) :
      (A *ᵥ fun j ↦ toGerm s y (gradient g j)) i = toGerm s y (gradient L i) := by
    rw [← hQ, gradient_mul, map_sum]
    change ∑ j, A i j * toGerm s y (gradient g j) = _
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, ← parameterGerm_germOn]
    rfl
  have key := mulVec_sub_sum_eq_schurComplement_mul unit' fun j ↦ toGerm s y (gradient g j)
  simp only [component] at key
  rw [schurComplement_map _ unit] at key
  rw [← key, sub_sub_cancel]
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- The rows of `L` with the indices different from `k` and the row of `g` with the index `k` are
linearly independent at `s`. -/
private theorem det_updateRow_ne_zero (hg : h * g = 1) (hL : L * h = Q)
    (block : ((Q.submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0) :
    ((L.updateRow k (g k)).map (evalAt s)).det ≠ 0 := by
  have inverse : g * h = 1 := mul_eq_one_comm.mp hg
  have product : L.updateRow k (g k) * h = Q.updateRow k (Pi.single k 1) := by
    rw [Matrix.updateRow_mul, hL, ← Matrix.mul_apply_eq_vecMul, inverse]
    congr 1
    funext j
    rw [Matrix.one_apply, Pi.single_apply]
    simp only [eq_comm]
  have det_eq : (L.updateRow k (g k)).det * h.det =
      (-1) ^ (k + k : ℕ) * (Q.submatrix k.succAbove k.succAbove).det := by
    rw [← Matrix.det_mul, product, ← Matrix.adjugate_apply,
      Matrix.adjugate_fin_succ_eq_det_submatrix]
  have det_map (m : ℕ) (A : Matrix (Fin m) (Fin m) (smoothOn V)) :
      (A.map (evalAt s)).det = evalAt s A.det := (AlgHom.map_det (evalAt s) A).symm
  rw [det_map] at block ⊢
  intro zero
  have value := congrArg (evalAt s) det_eq
  rw [map_mul, zero, zero_mul, map_mul, map_pow, map_neg, map_one] at value
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) block value.symm

/-- Any selection of different rows of this matrix is linearly independent at `s`. -/
private theorem linearIndependent_block (hg : h * g = 1) (hL : L * h = Q)
    (block : ((Q.submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0) {r : ℕ}
    {e : Fin r → Fin (n + 1)} (inj : Function.Injective e) :
    LinearIndependent ℝ fun i j ↦ (L.updateRow k (g k) (e i) j).1 s :=
  (Matrix.linearIndependent_row_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
    (det_updateRow_ne_zero hg hL block).isUnit)).comp e inj

/-- The complex of the covector whose components belong to the invertible block has no first
homology. -/
private theorem exact_block [FiniteDimensional ℝ E] (hg : h * g = 1) (hL : L * h = Q)
    (block : ((Q.submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0)
    (y : Coord (n + 1)) :
    Function.Exact
      (contract (covector fun i : Fin n ↦ toGerm s y (gradient L (k.succAbove i))) 1)
      (contract (covector fun i : Fin n ↦ toGerm s y (gradient L (k.succAbove i))) 0) := by
  have component (i : Fin n) : covector (fun i : Fin n ↦ toGerm s y (gradient L (k.succAbove i)))
      (Pi.single i 1) = toGerm s y (gradient L (k.succAbove i)) := by
    simp [Pi.single_apply]
  by_cases zero : ∃ i : Fin n, value (gradient L (k.succAbove i)) ((s : E), y) ≠ 0
  · obtain ⟨i, hi⟩ := zero
    refine contract_exact_of_isUnit _ (v := Pi.single i 1) ?_ 0
    rw [component]
    exact isUnit_toGerm hi
  · push Not at zero
    let : Algebra ℚ (SmoothGerm ((s : E), y)) := (((toGerm s y).comp
      (MvPolynomial.C.comp (algebraMap ℝ (smoothOn V)))).comp (algebraMap ℚ ℝ)).toAlgebra
    refine IsRegularFamily.contract_exact (b := Pi.basisFun _ (Fin n)) ?_ 0
    simp only [Pi.basisFun_apply, component]
    have indep := linearIndependent_block hg hL block k.succAbove_right_injective
    simp only [Matrix.updateRow_ne (k.succAbove_ne _)] at indep
    exact isRegularFamily_germ (fun i ↦ smoothNear_value _ s y) zero
      (linearIndependent_fderiv indep y)

/-- The permutation of the indices that takes `i` to `k` and preserves the order of the other
indices. -/
private def moveIndex (i k : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' i).trans (finSuccEquiv' k).symm

private theorem moveIndex_self (i k : Fin (n + 1)) : moveIndex i k i = k := by
  simp [moveIndex]

private theorem moveIndex_succAbove (i k : Fin (n + 1)) (j : Fin n) :
    moveIndex i k (i.succAbove j) = k.succAbove j := by
  simp [moveIndex]

/-- Suppose that the components of the covector with the matrix `M`, ordered such that the one with
the index `k` is the last one, form a regular family at the point `(s, y)` if the other components
vanish there. Then this component is a non-zero-divisor modulo the other ones. At the points at
which one of these does not vanish, they generate the whole ring. -/
private theorem mem_span_of_mul_mem {M : Matrix (Fin (n + 1)) (Fin (n + 1)) (smoothOn V)}
    {y : Coord (n + 1)}
    (reg : (∀ i : Fin n, value (gradient M (k.succAbove i)) ((s : E), y) = 0) →
      IsRegularFamily fun i ↦ toGerm s y (gradient M (moveIndex (Fin.last n) k i)))
    (a : SmoothGerm ((s : E), y)) (mem : a * toGerm s y (gradient M k) ∈
      Ideal.span (Set.range fun i : Fin n ↦ toGerm s y (gradient M (k.succAbove i)))) :
    a ∈ Ideal.span (Set.range fun i : Fin n ↦ toGerm s y (gradient M (k.succAbove i))) := by
  by_cases zero : ∃ i : Fin n, value (gradient M (k.succAbove i)) ((s : E), y) ≠ 0
  · obtain ⟨i, hi⟩ := zero
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self i)) (isUnit_toGerm hi)]
    exact Submodule.mem_top
  · push Not at zero
    have last := reg zero (Fin.last n) a
    have initial : Set.Iio (Fin.last n) = Set.range (Fin.last n).succAbove := by
      rw [Fin.range_succAbove]
      exact Set.ext fun i ↦ Fin.lt_last_iff_ne_last
    rw [initial, ← Set.range_comp] at last
    simp only [Function.comp_def, moveIndex_succAbove, moveIndex_self] at last
    exact last mem

/-- The fibre coordinate with the index `k` is a non-zero-divisor modulo the components of the
covector that belong to the invertible block. This holds at every point, also if the coordinate
vanishes there. -/
private theorem mem_span_of_mul_coordinate_mem [FiniteDimensional ℝ E] (hg : h * g = 1)
    (hL : L * h = Q) (block : ((Q.submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0)
    (y : Coord (n + 1)) (a : SmoothGerm ((s : E), y))
    (mem : a * toGerm s y (gradient g k) ∈
      Ideal.span (Set.range fun i : Fin n ↦ toGerm s y (gradient L (k.succAbove i)))) :
    a ∈ Ideal.span (Set.range fun i : Fin n ↦ toGerm s y (gradient L (k.succAbove i))) := by
  by_cases ht : value (gradient g k) ((s : E), y) = 0
  · -- the components of the block and the coordinate form a regular family
    have row (i : Fin n) :
        gradient L (k.succAbove i) = gradient (L.updateRow k (g k)) (k.succAbove i) :=
      gradient_congr (Matrix.updateRow_ne (k.succAbove_ne i)).symm
    have last : gradient g k = gradient (L.updateRow k (g k)) k :=
      gradient_congr Matrix.updateRow_self.symm
    simp only [row] at mem ⊢
    rw [last] at mem ht
    refine mem_span_of_mul_mem (fun zero ↦ ?_) a mem
    have all : ∀ i, value (gradient (L.updateRow k (g k)) i) ((s : E), y) = 0 :=
      (Fin.forall_iff_succAbove k).mpr ⟨ht, zero⟩
    exact isRegularFamily_germ (fun i ↦ smoothNear_value _ s y) (fun i ↦ all _)
      (linearIndependent_fderiv (linearIndependent_block hg hL block (moveIndex _ k).injective) y)
  · exact (Ideal.mul_unit_mem_iff_mem _ (isUnit_toGerm ht)).mp mem

/-- If the parameters at which the matrix `L` is invertible are dense, the component of the covector
with the index `k` is a non-zero-divisor modulo the components that belong to the invertible
block. -/
private theorem mem_span_of_mul_component_mem [FiniteDimensional ℝ E] (hg : h * g = 1)
    (hL : L * h = Q) (block : ((Q.submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0)
    (dense : Dense {t : V | (L.map (evalAt t)).det ≠ 0}) (y : Coord (n + 1))
    (a : SmoothGerm ((s : E), y)) (mem : a * toGerm s y (gradient L k) ∈
      Ideal.span (Set.range fun i : Fin n ↦ toGerm s y (gradient L (k.succAbove i)))) :
    a ∈ Ideal.span (Set.range fun i : Fin n ↦ toGerm s y (gradient L (k.succAbove i))) := by
  have order (i : Fin n) : moveIndex (Fin.last n) k i.castSucc = k.succAbove i := by
    rw [← Fin.succAbove_last_apply, moveIndex_succAbove]
  refine mem_span_of_mul_mem (fun zero ↦ ?_) a mem
  refine kernel_isRegularFamily (A := L.submatrix (moveIndex (Fin.last n) k) id)
    (dense.mono fun t ht ↦ ?_) ?_ fun i ↦ ?_
  · change ((L.map (evalAt t)).submatrix (moveIndex (Fin.last n) k) id).det ≠ 0
    rw [Matrix.det_permute]
    exact mul_ne_zero (by exact_mod_cast (Equiv.Perm.sign _).ne_zero) ht
  · have indep := linearIndependent_block hg hL block k.succAbove_right_injective
    simp only [Matrix.updateRow_ne (k.succAbove_ne _)] at indep
    simpa only [Matrix.submatrix_apply, order, id] using indep
  · change value (gradient L (moveIndex (Fin.last n) k i.castSucc)) ((s : E), y) = 0
    rw [order, zero]

end Block

/-! ### The quotient of the tangent fields by the foliation -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {n : ℕ}
  {B g h : Matrix (Fin (n + 1)) (Fin (n + 1)) (smoothOn V)}

/-- The ring `D` of Remark 9.2: the quotient of the ring of smooth germs at the point `(s, y)` of
the tube by the germs of the linear forms `(L ξ)ᵢ`, where `i` runs through all indices except `k`.
For the matrix `L = B` these are the components of the covector `B(ξ, ·)`, and for `L = hᵀ B` the
components of this covector in the frame that consists of the columns of `h`. -/
abbrev BlockQuotient (L : Matrix (Fin (n + 1)) (Fin (n + 1)) (smoothOn V)) (k : Fin (n + 1))
    (s : V) (y : Coord (n + 1)) : Type :=
  SmoothGerm ((s : E), y) ⧸
    Ideal.span (Set.range fun i : Fin n ↦ toGerm s y (gradient L (k.succAbove i)))

/-- On the ring `D` the component of the covector `B(ξ, ·)` with the index `k` acts as the product
`λ t` of the Schur complement and the fibre coordinate `t` with the index `k`, in a given frame with
an invertible block. -/
theorem component_smul_blockQuotient (hg : h * g = 1) (k : Fin (n + 1)) {s : V}
    (block : (((hᵀ * B * h).submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0)
    (y : Coord (n + 1)) (q : BlockQuotient (hᵀ * B) k s y) :
    toGerm s y (gradient (hᵀ * B) k) • q =
      (parameterGerm (s : E) y (schurComplement ((hᵀ * B * h).map (germOn s)) k) *
        toGerm s y (gradient g k)) • q := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, ← sub_smul,
    smul_eq_mul]
  exact Ideal.mul_mem_right _ _
    (sub_schurComplement_mul_mem_span (by rw [mul_assoc, hg, mul_one]) block y)

/-- The fibre coordinate `t` with the index `k` in a given frame with an invertible block is a
non-zero-divisor on the ring `D`. This holds at every point, also if `t` vanishes there. -/
theorem isSMulRegular_coordinate [FiniteDimensional ℝ E] (hg : h * g = 1) (k : Fin (n + 1)) {s : V}
    (block : (((hᵀ * B * h).submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0)
    (y : Coord (n + 1)) :
    IsSMulRegular (BlockQuotient (hᵀ * B) k s y) (toGerm s y (gradient g k)) :=
  (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr fun a ha ↦
    mem_span_of_mul_coordinate_mem hg rfl block y a (by rwa [smul_eq_mul, mul_comm] at ha)

/-- **The annihilators in `D`** (proof of Theorem 9.1). The annihilator of the component of the
covector `B(ξ, ·)` with the index `k`, which acts as the product `λ t`, is the annihilator of the
Schur complement `λ`. -/
theorem torsionBy_component_eq [FiniteDimensional ℝ E] (hg : h * g = 1) (k : Fin (n + 1)) {s : V}
    (block : (((hᵀ * B * h).submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0)
    (y : Coord (n + 1)) :
    Submodule.torsionBy (SmoothGerm ((s : E), y)) (BlockQuotient (hᵀ * B) k s y)
        (toGerm s y (gradient (hᵀ * B) k)) =
      Submodule.torsionBy (SmoothGerm ((s : E), y)) (BlockQuotient (hᵀ * B) k s y)
        (parameterGerm (s : E) y (schurComplement ((hᵀ * B * h).map (germOn s)) k)) := by
  ext q
  rw [Submodule.mem_torsionBy_iff, Submodule.mem_torsionBy_iff,
    component_smul_blockQuotient hg k block y q, mul_comm, mul_smul]
  exact ⟨isSMulRegular_iff_right_eq_zero_of_smul.mp (isSMulRegular_coordinate hg k block y) _,
    fun zero ↦ by rw [zero, smul_zero]⟩

/-- The common construction for `schurHomologyFrameEquiv` and `schurHomologyEquiv`. The columns of
`h` are a frame, with the inverse matrix `g`, and `L` and `Q` are names for the products `hᵀ B` and
`hᵀ B h`. The first homology of the exterior complex with the covector `B(ξ, ·)` is isomorphic to
the annihilator of the Schur complement of the invertible block of `Q` in the ring `D`. -/
def schurHomologyOfEq [FiniteDimensional ℝ E]
    {L Q : Matrix (Fin (n + 1)) (Fin (n + 1)) (smoothOn V)} (hg : h * g = 1) (hL : hᵀ * B = L)
    (hQ : L * h = Q) (k : Fin (n + 1)) {s : V}
    (block : ((Q.submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0) (y : Coord (n + 1)) :
    contractHomology (germCovector B s y) 0 ≃ₗ[SmoothGerm ((s : E), y)]
      Submodule.torsionBy (SmoothGerm ((s : E), y)) (BlockQuotient L k s y)
        (parameterGerm (s : E) y (schurComplement (Q.map (germOn s)) k)) :=
  contractHomologyEquiv
    (b := frameBasis (g := g.map ((toGerm s y).comp MvPolynomial.C))
      (h := h.map ((toGerm s y).comp MvPolynomial.C))
      (by rw [← Matrix.map_mul, hg]; simp))
    (k := k) (t := toGerm s y (gradient g k))
    (g := fun i ↦ toGerm s y (gradient L (k.succAbove i)))
    (by exact fun i ↦ (germCovector_frameBasis s y _ (k.succAbove i)).trans (by rw [hL]))
    (by exact exact_block hg hQ block y)
    (by
      rw [germCovector_frameBasis, hL]
      exact sub_schurComplement_mul_mem_span (by rw [← hQ, mul_assoc, hg, mul_one]) block y)
    (by exact mem_span_of_mul_coordinate_mem hg hQ block y)

/-- **The first homology and the Schur complement** (Remark 9.2), with the exterior complex. Let `B`
be a square matrix of smooth functions, and let the columns of `h` be a frame, with the inverse
matrix `g`. Suppose that the block `C` that is obtained from the matrix `hᵀ B h` by removal of the
row and the column with the index `k` is invertible at the parameter `s`. Then over the ring of
smooth germs at an arbitrary point `(s, y)` the first homology of the exterior complex with the
covector `B(ξ, ·)` is isomorphic to the annihilator of the Schur complement `λ = c - bᵗ C⁻¹ b'` in
the quotient `D` of this ring by the components of the covector that belong to the block. -/
def schurHomologyFrameEquiv [FiniteDimensional ℝ E]
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) (smoothOn V)) (hg : h * g = 1) (k : Fin (n + 1)) {s : V}
    (block : (((hᵀ * B * h).submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0)
    (y : Coord (n + 1)) :
    contractHomology (germCovector B s y) 0 ≃ₗ[SmoothGerm ((s : E), y)]
      Submodule.torsionBy (SmoothGerm ((s : E), y)) (BlockQuotient (hᵀ * B) k s y)
        (parameterGerm (s : E) y (schurComplement ((hᵀ * B * h).map (germOn s)) k)) :=
  schurHomologyOfEq hg rfl rfl k block y

/-- The isomorphism takes the class of a cycle to the class of its component with the index `k` in
the given frame. -/
theorem schurHomologyFrameEquiv_mk [FiniteDimensional ℝ E] (hg : h * g = 1) (k : Fin (n + 1))
    {s : V} (block : (((hᵀ * B * h).submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0)
    (y : Coord (n + 1)) (z : LinearMap.ker (contract (germCovector B s y) 0)) :
    (schurHomologyFrameEquiv B hg k block y (Submodule.Quotient.mk z)).1 =
      Ideal.Quotient.mk _ (∑ j, toGerm s y (MvPolynomial.C (g k j)) *
        exteriorPower.oneEquiv _ _ z.1 j) :=
  rfl

/-- The class of a tangent field with the components `v` corresponds to the class of a cycle with
the same components. -/
private theorem exists_cycle {m : ℕ} {B : Matrix (Fin m) (Fin m) (smoothOn V)} (sym : B.IsSymm)
    {s : V} {y : Coord m} {v : Fin m → SmoothGerm ((s : E), y)}
    (hv : verticalGerm ((s : E), y) v ∈ quadraticTangentModule B ((s : E), y)) :
    ∃ z : LinearMap.ker (contract (germCovector B s y) 0), exteriorPower.oneEquiv _ _ z.1 = v ∧
      (quadraticHomologyEquiv sym s y).symm (Submodule.Quotient.mk ⟨verticalGerm _ v, hv⟩) =
        Submodule.Quotient.mk z := by
  obtain ⟨z, hz⟩ := (quadraticCycleEquiv sym s y).surjective ⟨verticalGerm _ v, hv⟩
  exact ⟨z, verticalGerm_injective _ (congrArg Subtype.val hz),
    (LinearEquiv.symm_apply_eq _).mpr (congrArg Submodule.Quotient.mk hz.symm)⟩

/-- **The quotient by the foliation and the Schur complement** (Remark 9.2). Let `B` be a smooth
family of quadratic forms on `ℝⁿ⁺¹`, and let the columns of `h` be a smooth frame, with the inverse
matrix `g`. Suppose that the block `C` of the matrix `hᵀ B h` of the forms in this frame that is
obtained by removal of the row and the column with the index `k` is invertible at the parameter
`s`. Then at every point `(s, y)` the quotient of the module of all tangent fields by the
quadratic-orbit foliation is isomorphic to the annihilator of the Schur complement
`λ = c - bᵗ C⁻¹ b` in the quotient `D` of the ring of smooth germs by the components of the covector
`B(ξ, ·)` that belong to the block. -/
def quadraticSchurFrameEquiv [FiniteDimensional ℝ E] (sym : B.IsSymm) (hg : h * g = 1)
    (k : Fin (n + 1)) {s : V}
    (block : (((hᵀ * B * h).submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0)
    (y : Coord (n + 1)) :
    (quadraticTangentModule B ((s : E), y) ⧸
      (quadraticModule B ((s : E), y)).submoduleOf (quadraticTangentModule B ((s : E), y)))
        ≃ₗ[SmoothGerm ((s : E), y)]
      Submodule.torsionBy (SmoothGerm ((s : E), y)) (BlockQuotient (hᵀ * B) k s y)
        (parameterGerm (s : E) y (schurComplement ((hᵀ * B * h).map (germOn s)) k)) :=
  (quadraticHomologyEquiv sym s y).symm.trans (schurHomologyFrameEquiv B hg k block y)

/-- The isomorphism takes the class of a tangent field with the components `v` to the class of its
component with the index `k` in the given frame. -/
theorem quadraticSchurFrameEquiv_mk [FiniteDimensional ℝ E] (sym : B.IsSymm) (hg : h * g = 1)
    (k : Fin (n + 1)) {s : V}
    (block : (((hᵀ * B * h).submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0)
    (y : Coord (n + 1)) {v : Fin (n + 1) → SmoothGerm ((s : E), y)}
    (hv : verticalGerm ((s : E), y) v ∈ quadraticTangentModule B ((s : E), y)) :
    (quadraticSchurFrameEquiv sym hg k block y (Submodule.Quotient.mk ⟨verticalGerm _ v, hv⟩)).1 =
      Ideal.Quotient.mk _ (∑ j, toGerm s y (MvPolynomial.C (g k j)) * v j) := by
  obtain ⟨z, rfl, class_eq⟩ := exists_cycle sym hv
  exact (congrArg (fun q ↦ (schurHomologyFrameEquiv B hg k block y q).1) class_eq).trans
    (schurHomologyFrameEquiv_mk hg k block y z)

/-- **The first homology and the Schur complement in the standard frame** (Remark 9.2), with the
exterior complex. This is `schurHomologyFrameEquiv` for the standard basis of `ℝⁿ⁺¹`. -/
def schurHomologyEquiv [FiniteDimensional ℝ E] (B : Matrix (Fin (n + 1)) (Fin (n + 1)) (smoothOn V))
    (k : Fin (n + 1)) {s : V}
    (block : ((B.submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0) (y : Coord (n + 1)) :
    contractHomology (germCovector B s y) 0 ≃ₗ[SmoothGerm ((s : E), y)]
      Submodule.torsionBy (SmoothGerm ((s : E), y)) (BlockQuotient B k s y)
        (parameterGerm (s : E) y (schurComplement (B.map (germOn s)) k)) :=
  schurHomologyOfEq (one_mul 1) (by simp) (mul_one B) k block y

/-- The isomorphism takes the class of a cycle to the class of its component with the index `k`. -/
theorem schurHomologyEquiv_mk [FiniteDimensional ℝ E] (k : Fin (n + 1)) {s : V}
    (block : ((B.submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0) (y : Coord (n + 1))
    (z : LinearMap.ker (contract (germCovector B s y) 0)) :
    (schurHomologyEquiv B k block y (Submodule.Quotient.mk z)).1 =
      Ideal.Quotient.mk _ (exteriorPower.oneEquiv _ _ z.1 k) :=
  congrArg (Ideal.Quotient.mk _) (show ((1 : Matrix _ _ (smoothOn V)).map
    ((toGerm s y).comp MvPolynomial.C) *ᵥ exteriorPower.oneEquiv _ _ z.1) k = _ by simp)

/-- **The quotient by the foliation and the Schur complement in the standard frame** (Remark 9.2).
Let `B` be a smooth family of quadratic forms on `ℝⁿ⁺¹`. Suppose that the block `C` that is obtained
from the matrix `B` by removal of the row and the column with the index `k` is invertible at the
parameter `s`. Then at every point `(s, y)` the quotient of the module of all tangent fields by the
quadratic-orbit foliation is isomorphic to the annihilator of the Schur complement
`λ = c - bᵗ C⁻¹ b` in the quotient `D` of the ring of smooth germs by the components of the covector
`B(ξ, ·)` with the indices different from `k`. -/
def quadraticSchurEquiv [FiniteDimensional ℝ E] (sym : B.IsSymm) (k : Fin (n + 1)) {s : V}
    (block : ((B.submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0) (y : Coord (n + 1)) :
    (quadraticTangentModule B ((s : E), y) ⧸
      (quadraticModule B ((s : E), y)).submoduleOf (quadraticTangentModule B ((s : E), y)))
        ≃ₗ[SmoothGerm ((s : E), y)]
      Submodule.torsionBy (SmoothGerm ((s : E), y)) (BlockQuotient B k s y)
        (parameterGerm (s : E) y (schurComplement (B.map (germOn s)) k)) :=
  (quadraticHomologyEquiv sym s y).symm.trans (schurHomologyEquiv B k block y)

/-- The isomorphism takes the class of a tangent field with the components `v` to the class of the
component with the index `k`. -/
theorem quadraticSchurEquiv_mk [FiniteDimensional ℝ E] (sym : B.IsSymm) (k : Fin (n + 1)) {s : V}
    (block : ((B.submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0) (y : Coord (n + 1))
    {v : Fin (n + 1) → SmoothGerm ((s : E), y)}
    (hv : verticalGerm ((s : E), y) v ∈ quadraticTangentModule B ((s : E), y)) :
    (quadraticSchurEquiv sym k block y (Submodule.Quotient.mk ⟨verticalGerm _ v, hv⟩)).1 =
      Ideal.Quotient.mk _ (v k) := by
  obtain ⟨z, rfl, class_eq⟩ := exists_cycle sym hv
  exact (congrArg (fun q ↦ (schurHomologyEquiv B k block y q).1) class_eq).trans
    (schurHomologyEquiv_mk k block y z)

/-! ### Points at which a component of the block is a unit -/

/-- The ring `D` is different from zero exactly at the common zeros of the components of the block.
At all other points one of these components is a unit. -/
theorem nontrivial_blockQuotient_iff {L : Matrix (Fin (n + 1)) (Fin (n + 1)) (smoothOn V)}
    {k : Fin (n + 1)} {s : V} {y : Coord (n + 1)} :
    Nontrivial (BlockQuotient L k s y) ↔
      ∀ i : Fin n, value (gradient L (k.succAbove i)) ((s : E), y) = 0 := by
  rw [Ideal.Quotient.nontrivial_iff]
  refine ⟨fun h i ↦ ?_, fun h eq ↦ ?_⟩
  · by_contra ne
    exact h (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self i))
      (isUnit_toGerm ne))
  · have le : Ideal.span (Set.range fun i : Fin n ↦ toGerm s y (gradient L (k.succAbove i))) ≤
        RingHom.ker (germEval ((s : E), y)) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact h i
    have one : (1 : SmoothGerm ((s : E), y)) ∈ RingHom.ker (germEval ((s : E), y)) :=
      le (eq ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at one
    exact one_ne_zero one

/-- At every point `(s, y)` for which `y` does not belong to the radical of `B(s)` the
quadratic-orbit foliation consists of all tangent fields. -/
theorem quadraticModule_eq_of_mulVec_ne_zero {m : ℕ} {B : Matrix (Fin m) (Fin m) (smoothOn V)}
    (sym : B.IsSymm) {s : V} {y : Coord m} (ne : B.map (evalAt s) *ᵥ y ≠ 0) :
    quadraticModule B ((s : E), y) = quadraticTangentModule B ((s : E), y) := by
  rw [quadraticModule_eq_map, quadraticTangentModule_eq_map sym, ← map_ker_contract_zero,
    LinearMap.range_comp, LinearMap.exact_iff.mp (germ_contract_exact_of_mulVec_ne_zero ne 0)]

/-- **Points at which a component of the block is a unit** (proof of Theorem 9.1). If one of the
components of the covector `B(ξ, ·)` that belong to the block is different from zero at the point
`(s, y)`, both sides of the isomorphism `quadraticSchurFrameEquiv` are zero: the quadratic-orbit
foliation consists of all tangent fields, and the ring `D` is zero. -/
theorem quadraticModule_eq_and_subsingleton (sym : B.IsSymm) {k : Fin (n + 1)} {s : V}
    {y : Coord (n + 1)} {i : Fin n}
    (ne : value (gradient (hᵀ * B) (k.succAbove i)) ((s : E), y) ≠ 0) :
    quadraticModule B ((s : E), y) = quadraticTangentModule B ((s : E), y) ∧
      Subsingleton (BlockQuotient (hᵀ * B) k s y) := by
  refine ⟨quadraticModule_eq_of_mulVec_ne_zero sym fun zero ↦ ne ?_, ?_⟩
  · have product : (hᵀ * B).map (evalAt s) *ᵥ y = 0 := by
      rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, zero, Matrix.mulVec_zero]
    exact (value_gradient (hᵀ * B) _ (x := ((s : E), y)) s.2).trans (congrFun product _)
  · rw [← not_nontrivial_iff_subsingleton, nontrivial_blockQuotient_iff]
    exact fun h ↦ ne (h i)

/-! ### The Schur complement as a function of the parameter -/

section Parameter

variable {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) (smoothOn V)} {k : Fin (n + 1)} {s : V}

omit [NormedSpace ℝ E] in
/-- A property holds for all points of the open set `V` near `s` if and only if it holds for all
points of the space near `s`. -/
private theorem eventually_nhds_coe {p : E → Prop} :
    (∀ᶠ e in 𝓝 (s : E), p e) ↔ ∀ᶠ t in 𝓝 s, p (t : V) := by
  rw [← V.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq s, eventually_map]
  rfl

/-- The value of the determinant is the determinant of the matrix of the values. -/
private theorem det_map_evalAt {m : ℕ} (A : Matrix (Fin m) (Fin m) (smoothOn V)) (t : V) :
    (A.map (evalAt t)).det = A.det.1 t := (AlgHom.map_det (evalAt t) A).symm

/-- The determinant of an invertible block, the Schur complement and the determinant of the matrix
as germs at `s`. -/
private theorem germOn_det_eq
    (block : ((Q.submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0) :
    germOn s Q.det =
      germOn s (Q.submatrix k.succAbove k.succAbove).det *
        schurComplement (Q.map (germOn s)) k := by
  have key := det_eq_det_mul_schurComplement (isUnit_det_block block)
  rw [RingHom.map_det, RingHom.map_det]
  exact key

/-- An invertible block is invertible at all parameters near `s`. -/
private theorem eventually_det_ne_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) (smoothOn V)}
    (ne : (A.map (evalAt s)).det ≠ 0) : ∀ᶠ t in 𝓝 s, (A.map (evalAt t)).det ≠ 0 := by
  simp only [det_map_evalAt] at ne ⊢
  have cont := (smoothNear_extend A.det s).continuousAt
  have := eventually_nhds_coe.mp (cont.eventually_ne (by rwa [extend_coe]))
  simpa only [extend_coe] using this

/-- **The values of the Schur complement.** Let the block `C` of the matrix `Q` be invertible at
`s`, and let `f` be a function that is smooth near `s`. The Schur complement of the matrix of the
germs at `s` is the germ of `f` if and only if `f(t) = c(t) - b(t)ᵗ C(t)⁻¹ b'(t)` for all parameters
`t` near `s`. -/
theorem schurComplement_map_germOn_eq_iff
    (block : ((Q.submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0) {f : E → ℝ}
    (hf : SmoothNear f (s : E)) :
    schurComplement (Q.map (germOn s)) k = germAt hf ↔
      ∀ᶠ t in 𝓝 s, f (t : V) = schurComplement (Q.map (evalAt t)) k := by
  obtain ⟨φ, hφ, eq⟩ := exists_germAt (schurComplement (Q.map (germOn s)) k)
  have product := germOn_det_eq block
  rw [← eq] at product ⊢
  have near : ∀ᶠ t in 𝓝 s, φ (t : V) = schurComplement (Q.map (evalAt t)) k := by
    have values := eventually_nhds_coe.mp ((germAt_eq_iff (hf := smoothNear_extend Q.det s)
      (hg := (smoothNear_extend (Q.submatrix k.succAbove k.succAbove).det s).mul hφ)).mp product)
    filter_upwards [values, eventually_det_ne_zero block] with t ht ne
    have key := det_eq_det_mul_schurComplement (A := Q.map (evalAt t)) (k := k) ne.isUnit
    rw [Matrix.submatrix_map, det_map_evalAt, det_map_evalAt] at key
    rw [det_map_evalAt] at ne
    rw [extend_coe, extend_coe, key] at ht
    exact (mul_left_cancel₀ ne ht).symm
  rw [germAt_eq_iff]
  refine eventually_nhds_coe.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, near] with t a b using a.symm.trans b
  · filter_upwards [h, near] with t a b using b.trans a.symm

/-- The Schur complement of an invertible block is zero as a germ at `s` if and only if the matrices
are degenerate at all parameters near `s`. -/
theorem schurComplement_map_germOn_eq_zero_iff
    (block : ((Q.submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0) :
    schurComplement (Q.map (germOn s)) k = 0 ↔ ∀ᶠ t in 𝓝 s, (Q.map (evalAt t)).det = 0 := by
  have zero := schurComplement_map_germOn_eq_iff block (f := fun _ ↦ 0) (.const 0)
  refine (show schurComplement (Q.map (germOn s)) k = 0 ↔ _ from zero).trans ?_
  refine eventually_congr ?_
  filter_upwards [eventually_det_ne_zero block] with t ne
  have key := det_eq_det_mul_schurComplement (A := Q.map (evalAt t)) (k := k) ne.isUnit
  rw [key, eq_comm]
  exact (mul_eq_zero_iff_left ne).symm

end Parameter

/-! ### Density and constant corank one -/

/-- **The Schur complement and the full module of tangent fields** (Remark 9.2). The Schur
complement `λ` is a non-zero-divisor on `D` if and only if the quadratic-orbit foliation consists of
all tangent fields at the given point. -/
theorem isSMulRegular_schurComplement_iff [FiniteDimensional ℝ E] (sym : B.IsSymm)
    (hg : h * g = 1) (k : Fin (n + 1)) {s : V}
    (block : (((hᵀ * B * h).submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0)
    (y : Coord (n + 1)) :
    IsSMulRegular (BlockQuotient (hᵀ * B) k s y)
        (parameterGerm (s : E) y (schurComplement ((hᵀ * B * h).map (germOn s)) k)) ↔
      quadraticModule B ((s : E), y) = quadraticTangentModule B ((s : E), y) := by
  rw [isSMulRegular_iff_torsionBy_eq_bot, ← Submodule.subsingleton_iff_eq_bot,
    ← (quadraticSchurFrameEquiv sym hg k block y).toEquiv.subsingleton_congr,
    Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top]
  exact ⟨fun le ↦ le_antisymm (quadraticModule_le_quadraticTangentModule sym s y) le,
    fun eq ↦ eq.ge⟩

/-- If the parameters at which `B` is nondegenerate are dense, the Schur complement is a
non-zero-divisor on `D` (Remark 9.2). The invertible block implies that the corank of `B(s)` is at
most one. No condition on the corank at the other parameters is necessary, and `B` need not be
symmetric. -/
theorem isSMulRegular_schurComplement [FiniteDimensional ℝ E]
    (dense : Dense {s : V | (B.map (evalAt s)).det ≠ 0}) (hg : h * g = 1) (k : Fin (n + 1)) {s : V}
    (block : (((hᵀ * B * h).submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0)
    (y : Coord (n + 1)) :
    IsSMulRegular (BlockQuotient (hᵀ * B) k s y)
      (parameterGerm (s : E) y (schurComplement ((hᵀ * B * h).map (germOn s)) k)) := by
  have unit : IsUnit hᵀ.det := by
    rw [Matrix.det_transpose]
    exact .of_mul_eq_one _ ((Matrix.det_mul h g).symm.trans (by rw [hg, Matrix.det_one]))
  have dense' : Dense {t : V | ((hᵀ * B).map (evalAt t)).det ≠ 0} := dense.mono fun t ht ↦ by
    rw [Set.mem_ofPred_eq, det_map_evalAt] at ht ⊢
    rw [Matrix.det_mul]
    exact mul_ne_zero (unit.map (evalAt t)).ne_zero ht
  rw [isSMulRegular_iff_torsionBy_eq_bot, ← torsionBy_component_eq hg k block y,
    ← isSMulRegular_iff_torsionBy_eq_bot, isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro a ha
  rw [smul_eq_mul, mul_comm] at ha
  exact mem_span_of_mul_component_mem hg rfl block dense' y a ha

/-- If the forms are degenerate at all parameters near `s`, all elements of `D` are annihilated by
the Schur complement. -/
private theorem torsionBy_schurComplement_eq_top (k : Fin (n + 1)) {s : V}
    (block : (((hᵀ * B * h).submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0)
    (zero : ∀ᶠ t in 𝓝 s, (B.map (evalAt t)).det = 0) (y : Coord (n + 1)) :
    Submodule.torsionBy (SmoothGerm ((s : E), y)) (BlockQuotient (hᵀ * B) k s y)
      (parameterGerm (s : E) y (schurComplement ((hᵀ * B * h).map (germOn s)) k)) = ⊤ := by
  have vanish : schurComplement ((hᵀ * B * h).map (germOn s)) k = 0 := by
    refine (schurComplement_map_germOn_eq_zero_iff block).mpr (zero.mono fun t ht ↦ ?_)
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.det_mul, Matrix.det_mul, ht, mul_zero, zero_mul]
  rw [vanish, map_zero]
  exact eq_top_iff.mpr fun q _ ↦ (Submodule.mem_torsionBy_iff _ _).mpr (zero_smul _ q)

/-- **Constant corank one** (Remark 9.2). If the forms are degenerate at all parameters near `s`,
the Schur complement vanishes near `s`, and the quotient of the module of all tangent fields by the
quadratic-orbit foliation is isomorphic to the whole ring `D`. By `nontrivial_blockQuotient_iff` it
is different from zero exactly at the common zeros of the components of the block. These are the
points `(s, y)` for which `y` belongs to the radical of `B(s)`; for families of corank at most one
see `nontrivial_contractHomology_iff`. -/
def quadraticDegenerateFrameEquiv [FiniteDimensional ℝ E] (sym : B.IsSymm) (hg : h * g = 1)
    (k : Fin (n + 1)) {s : V}
    (block : (((hᵀ * B * h).submatrix k.succAbove k.succAbove).map (evalAt s)).det ≠ 0)
    (zero : ∀ᶠ t in 𝓝 s, (B.map (evalAt t)).det = 0) (y : Coord (n + 1)) :
    (quadraticTangentModule B ((s : E), y) ⧸
      (quadraticModule B ((s : E), y)).submoduleOf (quadraticTangentModule B ((s : E), y)))
        ≃ₗ[SmoothGerm ((s : E), y)] BlockQuotient (hᵀ * B) k s y :=
  (quadraticSchurFrameEquiv sym hg k block y).trans
    (LinearEquiv.ofTop _ (by exact torsionBy_schurComplement_eq_top k block zero y))

/-! ### Frames with an invertible block -/

/-- A real symmetric matrix of corank at most one becomes diagonal in some frame, and at most one of
the diagonal entries is zero. -/
private theorem exists_diagonal_frame {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (sym : A.IsSymm)
    (hA : n ≤ A.rank) :
    ∃ (g h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (d : Fin (n + 1) → ℝ) (k : Fin (n + 1)),
      h * g = 1 ∧ hᵀ * A * h = Matrix.diagonal d ∧ ∀ i, i ≠ k → d i ≠ 0 := by
  have herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, sym.eq]
  -- at most one eigenvalue is zero
  have card : Fintype.card {i // herm.eigenvalues i = 0} ≤ 1 := by
    have le := Fintype.card_subtype_le fun i ↦ herm.eigenvalues i = 0
    have rank := hA.trans_eq (herm.rank_eq_card_non_zero_eigs.trans
      (Fintype.card_subtype_compl fun i ↦ herm.eigenvalues i = 0))
    rw [Fintype.card_fin] at le rank
    lia
  obtain ⟨k, hk⟩ : ∃ k, ∀ i, i ≠ k → herm.eigenvalues i ≠ 0 := by
    by_cases none : ∀ i, herm.eigenvalues i ≠ 0
    · exact ⟨0, fun i _ ↦ none i⟩
    push Not at none
    obtain ⟨k, hk⟩ := none
    exact ⟨k, fun i ne zero ↦
      ne (congrArg Subtype.val (Fintype.card_le_one_iff.mp card ⟨i, zero⟩ ⟨k, hk⟩))⟩
  refine ⟨star (herm.eigenvectorUnitary : Matrix _ _ ℝ), herm.eigenvectorUnitary,
    herm.eigenvalues, k, Unitary.coe_mul_star_self _, ?_, hk⟩
  have diagonal := herm.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at diagonal
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using diagonal

/-- **Frames with an invertible block** (the choice of the frame in the proof of Theorem 9.1). Let
the corank of the symmetric matrix `B(s)` be at most one, and let `k` be an index, for example the
last one. Then there is a frame, which consists of the columns of a matrix `h` with the inverse `g`,
such that the block of the matrix `hᵀ B h` that is obtained by removal of the row and the column
with the index `k` is invertible at all parameters near `s`. So `quadraticSchurFrameEquiv` applies
to this frame at all points over these parameters. -/
theorem exists_frame_det_ne_zero (sym : B.IsSymm) {s : V} (hB : n ≤ (B.map (evalAt s)).rank)
    (k : Fin (n + 1)) :
    ∃ g h : Matrix (Fin (n + 1)) (Fin (n + 1)) (smoothOn V), h * g = 1 ∧
      ∀ᶠ t in 𝓝 s,
        (((hᵀ * B * h).submatrix k.succAbove k.succAbove).map (evalAt t)).det ≠ 0 := by
  obtain ⟨g, h, d, j, hg, diagonal, ne⟩ := exists_diagonal_frame (sym.map (evalAt s)) hB
  -- the frame is permuted such that the exceptional index becomes `k`
  set e := moveIndex k j with he
  refine ⟨(g.submatrix e id).map (algebraMap ℝ (smoothOn V)),
    (h.submatrix id e).map (algebraMap ℝ (smoothOn V)), ?_, eventually_det_ne_zero ?_⟩
  · rw [← Matrix.map_mul, Matrix.submatrix_mul_equiv, hg]
    simp
  · have constant (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
        (A.map (algebraMap ℝ (smoothOn V))).map (evalAt s) = A := by
      ext a b
      exact (evalAt s).commutes (A a b)
    have value : (((h.submatrix id e).map (algebraMap ℝ (smoothOn V)))ᵀ * B *
        (h.submatrix id e).map (algebraMap ℝ (smoothOn V))).map (evalAt s) =
          (Matrix.diagonal d).submatrix e e := by
      rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.transpose_map, constant, constant, ← diagonal]
      ext a b
      simp [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [← Matrix.submatrix_map, value, Matrix.submatrix_submatrix, Matrix.submatrix_diagonal _ _
      (e.injective.comp k.succAbove_right_injective), Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ ne _ (by
      rw [Function.comp_apply, he, moveIndex_succAbove]
      exact j.succAbove_ne i)

end Resolution
