module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Three-dimensional Lie algebras given by scaled cross products

For a vector `b` in `ℝ³` the bracket `[u, v]ᵢ = bᵢ (u × v)ᵢ` makes `ℝ³` a Lie algebra. In the
standard basis `[u₁, u₂] = b₃ u₃`, `[u₂, u₃] = b₁ u₁` and `[u₃, u₁] = b₂ u₂`, and the Killing form
is diagonal with the entries `-2 b₂ b₃`, `-2 b₃ b₁`, `-2 b₁ b₂`. The isotropy algebras of dimension
three in Example 9.4 and in the remarks after Proposition 9.6 of the paper have this form, with
`b = (1, 1, a)` for arbitrary `a` and with `b = (1, a, 0)` for `a ≥ 0`. This file identifies them
with `so(3)`, `so(2,1)`, the Lie algebra `e(2)` of the motions of the plane and the Heisenberg
algebra. The numbers `0`, `1`, `2` stand for the indices `1`, `2`, `3`.
-/

@[expose] public section

noncomputable section

open Matrix Module
open scoped Matrix

namespace Resolution

/-! ### The scaled cross product -/

/-- The cross product of two vectors, with the entry `i` multiplied by `b i`. -/
def scaledCross (b u v : Fin 3 → ℝ) : Fin 3 → ℝ := fun i ↦ b i * crossProduct u v i

variable (b : Fin 3 → ℝ)

theorem scaledCross_apply (u v : Fin 3 → ℝ) (i : Fin 3) :
    scaledCross b u v i = b i * (u (i + 1) * v (i + 2) - u (i + 2) * v (i + 1)) := by
  fin_cases i <;> simp [scaledCross, cross_apply]

theorem scaledCross_add_left (u v w : Fin 3 → ℝ) :
    scaledCross b (u + v) w = scaledCross b u w + scaledCross b v w := by
  funext i
  simp [scaledCross, mul_add]

theorem scaledCross_add_right (u v w : Fin 3 → ℝ) :
    scaledCross b u (v + w) = scaledCross b u v + scaledCross b u w := by
  funext i
  simp [scaledCross, mul_add]

theorem scaledCross_self (u : Fin 3 → ℝ) : scaledCross b u u = 0 := by
  funext i
  simp [scaledCross]

theorem scaledCross_smul_right (t : ℝ) (u v : Fin 3 → ℝ) :
    scaledCross b u (t • v) = t • scaledCross b u v := by
  funext i
  simp [scaledCross, mul_left_comm]

/-- **The Jacobi identity** for the scaled cross product, in the form of the Leibniz rule. -/
theorem scaledCross_leibniz (u v w : Fin 3 → ℝ) :
    scaledCross b u (scaledCross b v w) =
      scaledCross b (scaledCross b u v) w + scaledCross b v (scaledCross b u w) := by
  funext i
  fin_cases i <;> simp [scaledCross, cross_apply] <;> ring

/-- The space `ℝ³` with the bracket `[u, v]ᵢ = bᵢ (u × v)ᵢ`. -/
def ScaledCross (_ : Fin 3 → ℝ) : Type := Fin 3 → ℝ

instance : AddCommGroup (ScaledCross b) := inferInstanceAs (AddCommGroup (Fin 3 → ℝ))

instance : Module ℝ (ScaledCross b) := inferInstanceAs (Module ℝ (Fin 3 → ℝ))

instance : LieRing (ScaledCross b) where
  bracket := scaledCross b
  add_lie := scaledCross_add_left b
  lie_add := scaledCross_add_right b
  lie_self := scaledCross_self b
  leibniz_lie := scaledCross_leibniz b

instance : LieAlgebra ℝ (ScaledCross b) where
  lie_smul := scaledCross_smul_right b

/-- The standard basis of `ℝ³` as a basis of the Lie algebra. -/
def ScaledCross.basis : Basis (Fin 3) ℝ (ScaledCross b) := Pi.basisFun ℝ (Fin 3)

theorem ScaledCross.lie_apply (u v : ScaledCross b) (i : Fin 3) :
    (⁅u, v⁆ : ScaledCross b) i = b i * (u (i + 1) * v (i + 2) - u (i + 2) * v (i + 1)) :=
  scaledCross_apply b u v i

/-- The coordinates of the members of the standard basis. -/
private theorem lieModels_basis_apply (i j : Fin 3) :
    ScaledCross.basis b i j = if i = j then 1 else 0 := by
  have single : ScaledCross.basis b i = Pi.single i 1 := Pi.basisFun_apply ℝ (Fin 3) i
  rw [single, Pi.single_apply]
  simp [eq_comm]

/-- The standard basis satisfies `[uᵢ, uᵢ₊₁] = bᵢ₊₂ uᵢ₊₂`, with the indices modulo three. -/
theorem ScaledCross.lie_basis (i : Fin 3) :
    ⁅ScaledCross.basis b i, ScaledCross.basis b (i + 1)⁆ =
      b (i + 2) • ScaledCross.basis b (i + 2) := by
  refine funext fun j ↦ ?_
  change _ = b (i + 2) * ScaledCross.basis b (i + 2) j
  rw [ScaledCross.lie_apply]
  simp only [lieModels_basis_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- **The Killing form** is diagonal in the standard basis, with the entries
`-2 bᵢ₊₁ bᵢ₊₂`. -/
theorem ScaledCross.killingForm_basis (i j : Fin 3) :
    killingForm ℝ (ScaledCross b) (ScaledCross.basis b i) (ScaledCross.basis b j) =
      if i = j then -2 * (b (i + 1) * b (i + 2)) else 0 := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℝ (ScaledCross.basis b),
    Matrix.trace, Fin.sum_univ_three]
  have repr (u : ScaledCross b) (k : Fin 3) : (ScaledCross.basis b).repr u k = u k :=
    Pi.basisFun_repr ℝ (Fin 3) u k
  simp only [Matrix.diag, LinearMap.toMatrix_apply, repr, LinearMap.comp_apply,
    LieAlgebra.ad_apply, ScaledCross.lie_apply, lieModels_basis_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- A Lie algebra with a nondegenerate Killing form is not isomorphic to one where it is
degenerate: if all entries of `b` are different from zero, but not all entries of `b'`, then the two
algebras are not isomorphic. -/
theorem ScaledCross.isEmpty_lieEquiv {b b' : Fin 3 → ℝ} (hb : ∀ i, b i ≠ 0) {i : Fin 3}
    (hb' : b' i = 0) : IsEmpty (ScaledCross b ≃ₗ⁅ℝ⁆ ScaledCross b') := by
  refine ⟨fun e ↦ (ScaledCross.basis b').ne_zero (i + 1) ?_⟩
  -- the Killing form of `b` is nondegenerate, and that of `b'` vanishes at this basis vector
  have nondeg : (killingForm ℝ (ScaledCross b)).Nondegenerate :=
    LinearMap.IsOrthoᵢ.nondegenerate_of_not_isOrtho_basis_self (ScaledCross.basis b)
      (fun j k ne ↦ (ScaledCross.killingForm_basis b j k).trans (ite_eq_right ne))
      fun j ↦ by simp [ScaledCross.killingForm_basis, hb]
  have zero : killingForm ℝ (ScaledCross b') (ScaledCross.basis b' (i + 1)) = 0 := by
    refine (ScaledCross.basis b').ext fun j ↦ ?_
    have : i + 1 + 2 = i := by fin_cases i <;> rfl
    simp [ScaledCross.killingForm_basis, this, hb']
  have symm : e.symm (ScaledCross.basis b' (i + 1)) = 0 := nondeg.1 _ fun w ↦ by
    rw [← LieAlgebra.killingForm_of_equiv_apply e, LieEquiv.apply_symm_apply, zero,
      LinearMap.zero_apply]
  simpa using congrArg e symm

/-- If `λᵢ₊₁ λᵢ₊₂ b'ᵢ = bᵢ λᵢ` for all `i`, with nonzero numbers `λᵢ`, then the algebras of `b` and
`b'` are isomorphic, by the multiplication of the coordinates with the numbers `λᵢ`. -/
theorem ScaledCross.nonempty_lieEquiv_of_scaling {b b' l : Fin 3 → ℝ} (hl : ∀ i, l i ≠ 0)
    (h : ∀ i, l (i + 1) * l (i + 2) * b' i = b i * l i) :
    Nonempty (ScaledCross b ≃ₗ⁅ℝ⁆ ScaledCross b') := by
  let f : ScaledCross b →ₗ⁅ℝ⁆ ScaledCross b' :=
    { toFun := fun u i ↦ l i * u i
      map_add' := fun u v ↦ _root_.funext fun i ↦ mul_add _ _ _
      map_smul' := fun t u ↦ _root_.funext fun i ↦ mul_left_comm _ _ _
      map_lie' := by
        intro u v
        refine _root_.funext fun i ↦ ?_
        refine (congrArg (l i * ·) (ScaledCross.lie_apply b u v i)).trans
          (Eq.trans ?_ (ScaledCross.lie_apply b' (fun i ↦ l i * u i) (fun i ↦ l i * v i) i).symm)
        linear_combination (-(u (i + 1) * v (i + 2) - u (i + 2) * v (i + 1))) * h i }
  refine ⟨LieEquiv.ofBijective f ⟨fun u v e ↦ ?_, fun v ↦ ⟨fun i ↦ (l i)⁻¹ * v i, ?_⟩⟩⟩
  · exact _root_.funext fun i ↦ mul_left_cancel₀ (hl i) (congrFun e i)
  · exact _root_.funext fun i ↦ mul_inv_cancel_left₀ (hl i) (v i)

/-! ### Algebras of matrices -/

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The matrices of the form described in the definition of `e(2)` are closed under brackets. -/
private theorem lieModels_planeMotions_lie {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 0 1 = -A 1 0 ∧ ∀ j, A 2 j = 0)
    (hB : B 0 0 = 0 ∧ B 1 1 = 0 ∧ B 0 1 = -B 1 0 ∧ ∀ j, B 2 j = 0) :
    (A * B - B * A) 0 0 = 0 ∧ (A * B - B * A) 1 1 = 0 ∧
      (A * B - B * A) 0 1 = -(A * B - B * A) 1 0 ∧ ∀ j, (A * B - B * A) 2 j = 0 := by
  obtain ⟨a₀, a₁, a₂, a₃⟩ := hA
  obtain ⟨b₀, b₁, b₂, b₃⟩ := hB
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃]
  exact ⟨by ring, by ring, by ring, fun j ↦ by ring⟩

/-- The Lie algebra `e(2)` of the motions of the plane, as the algebra of the matrices with a skew
symmetric upper left block of size two, an arbitrary third column above the diagonal and the last
row zero. -/
def planeMotions : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {A | A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 0 1 = -A 1 0 ∧ ∀ j, A 2 j = 0}
  add_mem' := by
    rintro A B ⟨a₀, a₁, a₂, a₃⟩ ⟨b₀, b₁, b₂, b₃⟩
    simp only [Set.mem_ofPred_eq, Matrix.add_apply, a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃]
    exact ⟨add_zero 0, add_zero 0, by ring, fun _ ↦ add_zero 0⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro t A ⟨a₀, a₁, a₂, a₃⟩
    simp [a₀, a₁, a₂, a₃]
  lie_mem' := by exact lieModels_planeMotions_lie

/-- The Heisenberg algebra, as the algebra of the strictly upper triangular matrices of
size three. -/
def heisenberg : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {A | A.IsStrictlyUpperTriangular}
  add_mem' hA hB := hA.add hB
  zero_mem' := .zero
  smul_mem' t _ hA := hA.smul t
  lie_mem' hA hB := (hA.mul hB).sub (hB.mul hA)

theorem mem_planeMotions {A : Matrix (Fin 3) (Fin 3) ℝ} :
    A ∈ planeMotions ↔ A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 0 1 = -A 1 0 ∧ ∀ j, A 2 j = 0 :=
  Iff.rfl

theorem mem_heisenberg {A : Matrix (Fin 3) (Fin 3) ℝ} :
    A ∈ heisenberg ↔ ∀ i j, j ≤ i → A i j = 0 :=
  Iff.rfl

/-! ### The identifications -/

/-- A bijective linear map from `ℝ³` to a Lie algebra of matrices that takes the scaled cross
product to the commutator is an isomorphism of Lie algebras. -/
private theorem lieModels_nonempty_lieEquiv {b : Fin 3 → ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : LieSubalgebra ℝ (Matrix ι ι ℝ)) (f : (Fin 3 → ℝ) → Matrix ι ι ℝ)
    (add : ∀ u v, f (u + v) = f u + f v) (smul : ∀ (t : ℝ) (u), f (t • u) = t • f u)
    (lie : ∀ u v, f (scaledCross b u v) = f u * f v - f v * f u) (mem : ∀ u, f u ∈ S)
    (inj : ∀ u, f u = 0 → u = 0) (surj : ∀ A ∈ S, ∃ u, f u = A) :
    Nonempty (ScaledCross b ≃ₗ⁅ℝ⁆ S) := by
  let g : ScaledCross b →ₗ⁅ℝ⁆ S :=
    { toFun := fun u ↦ ⟨f u, mem u⟩
      map_add' := fun u v ↦ Subtype.ext (add u v)
      map_smul' := fun t u ↦ Subtype.ext (smul t u)
      map_lie' := fun {u v} ↦ Subtype.ext (lie u v) }
  refine ⟨LieEquiv.ofBijective g ⟨(injective_iff_map_eq_zero g).mpr fun u h ↦ inj u
    (congrArg Subtype.val h), fun A ↦ ?_⟩⟩
  obtain ⟨u, hu⟩ := surj A A.2
  exact ⟨u, Subtype.ext hu⟩

/-- For `a > 0` the algebra with `b = (1, 1, a)` is `so(3)`. -/
theorem ScaledCross.nonempty_lieEquiv_so_three {a : ℝ} (ha : 0 < a) :
    Nonempty (ScaledCross ![1, 1, a] ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 3) ℝ) := by
  have hs : √a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  obtain ⟨e⟩ := ScaledCross.nonempty_lieEquiv_of_scaling (b := ![1, 1, a]) (b' := ![1, 1, 1])
    (l := ![√a, √a, 1]) (fun i ↦ by fin_cases i <;> simp [hs])
    fun i ↦ by fin_cases i <;> simp [ha.le]
  suffices h : Nonempty (ScaledCross ![1, 1, 1] ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 3) ℝ) from
    h.elim fun e' ↦ ⟨e.trans e'⟩
  refine lieModels_nonempty_lieEquiv _ (fun u ↦ !![0, -u 2, u 1; u 2, 0, -u 0; -u 1, u 0, 0])
    (fun u v ↦ ?_) (fun t u ↦ ?_) (fun u v ↦ ?_) (fun u ↦ ?_) (fun u h ↦ ?_) fun A hA ↦ ?_
  · simp [add_comm]
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [scaledCross, cross_apply] <;> ring
  · rw [LieAlgebra.Orthogonal.mem_so]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [← Matrix.ext_iff, Fin.forall_fin_succ] at h
    funext i
    fin_cases i <;> simp [h]
  · rw [LieAlgebra.Orthogonal.mem_so] at hA
    have e (i j) : A j i = -A i j := congrFun (congrFun hA i) j
    have d (i) : A i i = 0 := by linarith [e i i]
    refine ⟨![A 2 1, A 0 2, A 1 0], ?_⟩
    rw [Matrix.eta_fin_three A]
    simp [d, e 0 1, e 2 0, e 1 2]

/-- The members of `so(2,1)`: the entries `A i j` and `A j i` are opposite if `i` and `j` belong to
the same block, and equal otherwise. -/
private theorem lieModels_mem_so_two_one {A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ} :
    A ∈ LieAlgebra.Orthogonal.so' (Fin 2) (Fin 1) ℝ ↔
      (∀ i j, A (.inl j) (.inl i) = -A (.inl i) (.inl j)) ∧
        (∀ i j, A (.inr j) (.inl i) = A (.inl i) (.inr j)) ∧
          ∀ i j, A (.inr j) (.inr i) = -A (.inr i) (.inr j) := by
  rw [LieAlgebra.Orthogonal.so', mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, ← Matrix.ext_iff]
  simp [LieAlgebra.Orthogonal.indefiniteDiagonal]
  grind

/-- For `a < 0` the algebra with `b = (1, 1, a)` is `so(2,1)`. -/
theorem ScaledCross.nonempty_lieEquiv_so_two_one {a : ℝ} (ha : a < 0) :
    Nonempty (ScaledCross ![1, 1, a] ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so' (Fin 2) (Fin 1) ℝ) := by
  have hs : √(-a) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr ha)).ne'
  obtain ⟨e⟩ := ScaledCross.nonempty_lieEquiv_of_scaling (b := ![1, 1, a]) (b' := ![1, 1, -1])
    (l := ![√(-a), √(-a), 1]) (fun i ↦ by fin_cases i <;> simp [hs])
    fun i ↦ by fin_cases i <;> simp [ha.le]
  suffices h : Nonempty (ScaledCross ![1, 1, -1] ≃ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so' (Fin 2) (Fin 1) ℝ) from h.elim fun e' ↦ ⟨e.trans e'⟩
  refine lieModels_nonempty_lieEquiv _ (fun u ↦ fromBlocks !![0, -u 2; u 2, 0] !![u 1; -u 0]
    !![u 1, -u 0] 0) (fun u v ↦ ?_) (fun t u ↦ ?_) (fun u v ↦ ?_) (fun u ↦ ?_) (fun u h ↦ ?_)
    fun A hA ↦ ?_
  · simp [fromBlocks_add, add_comm]
  · simp [fromBlocks_smul]
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [fromBlocks_multiply, scaledCross, cross_apply] <;> ring
  · simp [lieModels_mem_so_two_one, Fin.forall_fin_succ]
  · rw [← fromBlocks_zero, fromBlocks_inj] at h
    simp [← Matrix.ext_iff, Fin.forall_fin_succ] at h
    funext i
    fin_cases i <;> simp [h]
  · obtain ⟨h₁, h₂, h₃⟩ := lieModels_mem_so_two_one.mp hA
    refine ⟨![-A (.inl 1) (.inr 0), A (.inl 0) (.inr 0), A (.inl 1) (.inl 0)], ?_⟩
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [h₁ 0 1, h₂] <;> linarith [h₁ 0 0, h₁ 1 1, h₃ 0 0]

/-- The algebra with `b = (1, 1, 0)` is `e(2)`. -/
theorem ScaledCross.nonempty_lieEquiv_planeMotions :
    Nonempty (ScaledCross ![1, 1, 0] ≃ₗ⁅ℝ⁆ planeMotions) := by
  refine lieModels_nonempty_lieEquiv _ (fun u ↦ !![0, -u 2, u 0; u 2, 0, u 1; 0, 0, 0])
    (fun u v ↦ ?_) (fun t u ↦ ?_) (fun u v ↦ ?_) (fun u ↦ ?_) (fun u h ↦ ?_) fun A hA ↦ ?_
  · simp [add_comm]
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [scaledCross, cross_apply] <;> ring
  · simp [mem_planeMotions, Fin.forall_fin_succ]
  · simp [← Matrix.ext_iff, Fin.forall_fin_succ] at h
    funext i
    fin_cases i <;> simp [h]
  · obtain ⟨h₀, h₁, h₂, h₃⟩ := mem_planeMotions.mp hA
    refine ⟨![A 0 2, A 1 2, A 1 0], ?_⟩
    rw [Matrix.eta_fin_three A]
    simp [h₀, h₁, h₂, h₃]

/-- For `a > 0` the algebra with `b = (1, a, 0)` is `e(2)`. -/
theorem ScaledCross.nonempty_lieEquiv_planeMotions_of_pos {a : ℝ} (ha : 0 < a) :
    Nonempty (ScaledCross ![1, a, 0] ≃ₗ⁅ℝ⁆ planeMotions) := by
  have hs : √a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  obtain ⟨e⟩ := ScaledCross.nonempty_lieEquiv_of_scaling (b := ![1, a, 0]) (b' := ![1, 1, 0])
    (l := ![√a, 1, √a]) (fun i ↦ by fin_cases i <;> simp [hs])
    fun i ↦ by fin_cases i <;> simp [ha.le]
  exact ScaledCross.nonempty_lieEquiv_planeMotions.elim fun e' ↦ ⟨e.trans e'⟩

/-- The algebra with `b = (1, 0, 0)` is the Heisenberg algebra. -/
theorem ScaledCross.nonempty_lieEquiv_heisenberg :
    Nonempty (ScaledCross ![1, 0, 0] ≃ₗ⁅ℝ⁆ heisenberg) := by
  refine lieModels_nonempty_lieEquiv _ (fun u ↦ !![0, u 1, u 0; 0, 0, u 2; 0, 0, 0])
    (fun u v ↦ ?_) (fun t u ↦ ?_) (fun u v ↦ ?_) (fun u ↦ ?_) (fun u h ↦ ?_) fun A hA ↦ ?_
  · simp
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [scaledCross, cross_apply]
    ring
  · simp [mem_heisenberg, Fin.forall_fin_succ]
  · simp [← Matrix.ext_iff, Fin.forall_fin_succ] at h
    funext i
    fin_cases i <;> simp [h]
  · rw [mem_heisenberg] at hA
    refine ⟨![A 0 2, A 0 1, A 1 2], ?_⟩
    rw [Matrix.eta_fin_three A]
    simp [hA 0 0, hA 1 1, hA 2 2, hA 1 0, hA 2 0, hA 2 1]

/-- The algebra `e(2)` is not isomorphic to the Heisenberg algebra. -/
theorem isEmpty_lieEquiv_planeMotions_heisenberg :
    IsEmpty (planeMotions ≃ₗ⁅ℝ⁆ heisenberg) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨f⟩ := ScaledCross.nonempty_lieEquiv_planeMotions
  obtain ⟨g⟩ := ScaledCross.nonempty_lieEquiv_heisenberg
  have zero : killingForm ℝ (ScaledCross ![1, 0, 0]) = 0 := by
    refine (ScaledCross.basis _).ext fun i ↦ (ScaledCross.basis _).ext fun j ↦ ?_
    rw [ScaledCross.killingForm_basis]
    fin_cases i <;> simp
  have value := ScaledCross.killingForm_basis ![1, 1, 0] 2 2
  rw [← LieAlgebra.killingForm_of_equiv_apply ((f.trans e).trans g.symm), zero] at value
  simp at value

/-- The algebra `so(3)` is not isomorphic to `e(2)`. -/
theorem isEmpty_lieEquiv_so_three_planeMotions :
    IsEmpty (LieAlgebra.Orthogonal.so (Fin 3) ℝ ≃ₗ⁅ℝ⁆ planeMotions) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨f⟩ := ScaledCross.nonempty_lieEquiv_so_three one_pos
  obtain ⟨g⟩ := ScaledCross.nonempty_lieEquiv_planeMotions
  exact (ScaledCross.isEmpty_lieEquiv (b := ![1, 1, 1]) (b' := ![1, 1, 0]) (i := 2)
    (fun i ↦ by fin_cases i <;> simp) rfl).false ((f.trans e).trans g.symm)

end Resolution
