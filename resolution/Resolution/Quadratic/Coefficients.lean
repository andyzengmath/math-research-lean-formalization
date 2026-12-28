module

public import Resolution.Quadratic.BigBracket
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Derivations acting on the coefficients of exterior elements

A derivation of `R` acts on the exterior algebra of `Rⁿ` through the coefficients in the standard
basis. This is a derivation of the exterior product. It is compatible with contractions, and with
the bracket defined by a matrix that the derivation annihilates.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra

namespace Resolution

variable {𝕜 R : Type} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R] {n : ℕ}

/-- The products of the standard basis vectors of `Rⁿ` form a basis of the exterior algebra. -/
def wedgeBasis (R : Type) [CommRing R] (n : ℕ) :
    Module.Basis (Finset (Fin n)) R (ExteriorAlgebra R (Fin n → R)) :=
  (Pi.basisFun R (Fin n)).ExteriorAlgebra

/-- A derivation of `R` applied to the coefficients of exterior elements. -/
def onCoefficients (X : Derivation 𝕜 R R) :
    ExteriorAlgebra R (Fin n → R) →+ ExteriorAlgebra R (Fin n → R) where
  toFun x := ∑ I, X ((wedgeBasis R n).repr x I) • wedgeBasis R n I
  map_zero' := by simp
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]

/-- The coefficients of `onCoefficients X x` are the derivatives of the coefficients of `x`. -/
private theorem wedgeBasis_repr_onCoefficients (X : Derivation 𝕜 R R)
    (x : ExteriorAlgebra R (Fin n → R)) (I : Finset (Fin n)) :
    (wedgeBasis R n).repr (onCoefficients X x) I = X ((wedgeBasis R n).repr x I) :=
  congrFun ((wedgeBasis R n).repr_sum_self fun J ↦ X ((wedgeBasis R n).repr x J)) I

theorem onCoefficients_add (X Y : Derivation 𝕜 R R) (x : ExteriorAlgebra R (Fin n → R)) :
    onCoefficients (X + Y) x = onCoefficients X x + onCoefficients Y x := by
  refine (wedgeBasis R n).ext_elem fun I ↦ ?_
  simp only [wedgeBasis_repr_onCoefficients, map_add, add_apply]

theorem onCoefficients_zero (x : ExteriorAlgebra R (Fin n → R)) :
    onCoefficients (0 : Derivation 𝕜 R R) x = 0 := by
  refine (wedgeBasis R n).ext_elem fun I ↦ ?_
  simp only [wedgeBasis_repr_onCoefficients, map_zero, zero_apply]

theorem onCoefficients_smul (h : R) (X : Derivation 𝕜 R R) (x : ExteriorAlgebra R (Fin n → R)) :
    onCoefficients (h • X) x = h • onCoefficients X x := by
  refine (wedgeBasis R n).ext_elem fun I ↦ ?_
  simp only [wedgeBasis_repr_onCoefficients, map_smul, smul_apply]

/-- The action on coefficients turns the commutator of derivations into the commutator of
operators. -/
theorem onCoefficients_lie (X Y : Derivation 𝕜 R R) (x : ExteriorAlgebra R (Fin n → R)) :
    onCoefficients ⁅X, Y⁆ x =
      onCoefficients X (onCoefficients Y x) - onCoefficients Y (onCoefficients X x) := by
  refine (wedgeBasis R n).ext_elem fun I ↦ ?_
  simp only [wedgeBasis_repr_onCoefficients, map_sub, sub_apply, Derivation.commutator_apply]

/-- The Leibniz rule for the multiplication with functions. -/
theorem onCoefficients_smul_right (X : Derivation 𝕜 R R) (h : R)
    (x : ExteriorAlgebra R (Fin n → R)) :
    onCoefficients X (h • x) = h • onCoefficients X x + X h • x := by
  refine (wedgeBasis R n).ext_elem fun I ↦ ?_
  simp only [wedgeBasis_repr_onCoefficients, map_add, map_smul, add_apply, smul_apply,
    Derivation.leibniz, smul_eq_mul]
  rw [mul_comm (X h)]

/-- `onCoefficients X` annihilates the members of the standard basis of the exterior algebra. -/
private theorem onCoefficients_wedgeBasis (X : Derivation 𝕜 R R) (I : Finset (Fin n)) :
    onCoefficients X (wedgeBasis R n I) = 0 := by
  refine (wedgeBasis R n).ext_elem fun J ↦ ?_
  rw [wedgeBasis_repr_onCoefficients, Module.Basis.repr_self, Finsupp.single_apply, map_zero,
    zero_apply]
  split_ifs
  exacts [X.map_one_eq_zero, X.map_zero]

/-- The members of degree one of the standard basis are the standard basis vectors. -/
private theorem wedgeBasis_singleton (i : Fin n) :
    wedgeBasis R n {i} = ExteriorAlgebra.ι R (Pi.single i 1) := by
  rw [wedgeBasis, ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_singleton i),
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one, Function.comp_apply, Pi.basisFun_apply]
  congr 2
  exact Finset.orderEmbOfFin_singleton i 0

theorem onCoefficients_ι (X : Derivation 𝕜 R R) (v : Fin n → R) :
    onCoefficients X (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι R fun i ↦ X (v i) := by
  have expand (w : Fin n → R) : ExteriorAlgebra.ι R w = ∑ i, w i • wedgeBasis R n {i} := by
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp only [map_sum, map_smul, wedgeBasis_singleton]
  rw [expand, expand, map_sum]
  simp only [onCoefficients_smul_right, onCoefficients_wedgeBasis, smul_zero, zero_add]

/-- `onCoefficients X` annihilates the product of two members of the standard basis. -/
private theorem onCoefficients_wedgeBasis_mul_wedgeBasis (X : Derivation 𝕜 R R)
    (I J : Finset (Fin n)) : onCoefficients X (wedgeBasis R n I * wedgeBasis R n J) = 0 := by
  let s : Set.powersetCard (Fin n) I.card := ⟨I, rfl⟩
  let t : Set.powersetCard (Fin n) J.card := ⟨J, rfl⟩
  by_cases h : Disjoint s.val t.val
  · -- the product is plus or minus a member of the basis
    have key := ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun R (Fin n)) s t h
    refine (congrArg (onCoefficients X) key).trans ?_
    rw [Units.smul_def, map_zsmul]
    exact (congrArg _ (onCoefficients_wedgeBasis X _)).trans (smul_zero _)
  · have key := ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun R (Fin n)) s t h
    exact (congrArg (onCoefficients X) key).trans (map_zero _)

/-- The Leibniz rule for the exterior product. -/
theorem onCoefficients_mul (X : Derivation 𝕜 R R) (x y : ExteriorAlgebra R (Fin n → R)) :
    onCoefficients X (x * y) = onCoefficients X x * y + x * onCoefficients X y := by
  have hx : x ∈ Submodule.span R (Set.range (wedgeBasis R n)) := (wedgeBasis R n).mem_span x
  have hy : y ∈ Submodule.span R (Set.range (wedgeBasis R n)) := (wedgeBasis R n).mem_span y
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, rfl⟩ := hx
    rw [onCoefficients_wedgeBasis, zero_mul, zero_add]
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨J, rfl⟩ := hy
      rw [onCoefficients_wedgeBasis, mul_zero, onCoefficients_wedgeBasis_mul_wedgeBasis]
    | zero => simp only [mul_zero, map_zero]
    | add y z _ _ hy hz => simp only [mul_add, map_add, hy, hz]
    | smul r y _ hy => simp only [mul_smul_comm, mul_add, onCoefficients_smul_right, hy]
  | zero => simp only [zero_mul, map_zero, add_zero]
  | add x z _ _ hx hz =>
    simp only [add_mul, map_add, hx, hz]
    abel
  | smul r x _ hx =>
    simp only [smul_mul_assoc, add_mul, onCoefficients_smul_right, hx, smul_add]
    abel

/-- On the exterior elements of degree zero `onCoefficients X` is the derivation `X`. -/
private theorem onCoefficients_scalar (X : Derivation 𝕜 R R) (r : R) :
    onCoefficients X (algebraMap R (ExteriorAlgebra R (Fin n → R)) r) =
      algebraMap R (ExteriorAlgebra R (Fin n → R)) (X r) := by
  have one : onCoefficients X (1 : ExteriorAlgebra R (Fin n → R)) = 0 := by
    have h := onCoefficients_mul X (1 : ExteriorAlgebra R (Fin n → R)) 1
    simpa only [mul_one, one_mul, left_eq_add] using h
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, onCoefficients_smul_right,
    one, smul_zero, zero_add]

theorem onCoefficients_mem (X : Derivation 𝕜 R R) {k : ℕ} {x : ExteriorAlgebra R (Fin n → R)}
    (hx : x ∈ ⋀[R]^k (Fin n → R)) : onCoefficients X x ∈ ⋀[R]^k (Fin n → R) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [onCoefficients_scalar, ExteriorAlgebra.exteriorPower, pow_zero]
    exact Submodule.algebraMap_mem _
  | add x y i _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mem_mul m hm i x hx ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [onCoefficients_mul, onCoefficients_ι, ExteriorAlgebra.exteriorPower, pow_succ']
    exact add_mem (Submodule.mul_mem_mul ⟨_, rfl⟩ hx) (Submodule.mul_mem_mul ⟨v, rfl⟩ ih)

/-- The first component of the image of an exterior element in the trivial square-zero extension is
its component of degree zero. -/
private theorem fst_toTrivSqZeroExt {M : Type} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [IsCentralScalar R M] (x : ExteriorAlgebra R M) :
    (ExteriorAlgebra.toTrivSqZeroExt x).fst = ExteriorAlgebra.algebraMapInv x := by
  have key : (TrivSqZeroExt.fstHom R R M).comp ExteriorAlgebra.toTrivSqZeroExt =
      ExteriorAlgebra.algebraMapInv := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun m ↦ ?_)
    simp [ExteriorAlgebra.algebraMapInv]
  exact DFunLike.congr_fun key x

/-- The component of degree one of the product of a vector and an exterior element. -/
theorem ιInv_ι_mul {M : Type} [AddCommGroup M] [Module R M] (v : M)
    (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.ιInv (ExteriorAlgebra.ι R v * x) = ExteriorAlgebra.algebraMapInv x • v := by
  let : Module Rᵐᵒᵖ M := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R M := ⟨fun _ _ ↦ rfl⟩
  change (ExteriorAlgebra.toTrivSqZeroExt (ExteriorAlgebra.ι R v * x)).snd = _
  rw [map_mul, ExteriorAlgebra.toTrivSqZeroExt_ι, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr,
    TrivSqZeroExt.snd_inr, zero_smul, zero_add, op_smul_eq_smul, fst_toTrivSqZeroExt]

/-- The exterior elements of degree zero have no component of degree one. -/
private theorem ιInv_scalar {M : Type} [AddCommGroup M] [Module R M] (r : R) :
    ExteriorAlgebra.ιInv (algebraMap R (ExteriorAlgebra R M) r) = 0 := by
  let : Module Rᵐᵒᵖ M := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R M := ⟨fun _ _ ↦ rfl⟩
  change (ExteriorAlgebra.toTrivSqZeroExt (algebraMap R (ExteriorAlgebra R M) r)).snd = 0
  rw [AlgHom.commutes, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl]

/-- The component of degree zero of `onCoefficients X x`. -/
private theorem algebraMapInv_onCoefficients (X : Derivation 𝕜 R R)
    (x : ExteriorAlgebra R (Fin n → R)) :
    ExteriorAlgebra.algebraMapInv (onCoefficients X x) = X (ExteriorAlgebra.algebraMapInv x) := by
  have vector (v : Fin n → R) : ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι R v) = 0 := by
    simp [ExteriorAlgebra.algebraMapInv]
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [onCoefficients_scalar, ExteriorAlgebra.algebraMap_leftInverse,
      ExteriorAlgebra.algebraMap_leftInverse]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | ι_mul x v _ =>
    rw [onCoefficients_mul, onCoefficients_ι, map_add, map_mul, map_mul, map_mul, vector, vector,
      zero_mul, zero_mul, add_zero, X.map_zero]

/-- The component of degree one of `onCoefficients X x`. -/
theorem ιInv_onCoefficients (X : Derivation 𝕜 R R) (x : ExteriorAlgebra R (Fin n → R)) :
    ExteriorAlgebra.ιInv (onCoefficients X x) = fun i ↦ X (ExteriorAlgebra.ιInv x i) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [onCoefficients_scalar, ιInv_scalar, ιInv_scalar]
    exact funext fun i ↦ X.map_zero.symm
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy]
    exact funext fun i ↦ (X.map_add _ _).symm
  | ι_mul x v _ =>
    rw [onCoefficients_mul, onCoefficients_ι, map_add, ιInv_ι_mul, ιInv_ι_mul, ιInv_ι_mul,
      algebraMapInv_onCoefficients]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz]
    rw [mul_comm (v i)]

/-- The Leibniz rule for the value of a covector on a vector. -/
private theorem derivation_covector (X : Derivation 𝕜 R R) (g v : Fin n → R) :
    X (covector g v) = covector (fun i ↦ X (g i)) v + covector g fun i ↦ X (v i) := by
  simp only [covector_apply, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  simp only [mul_comm (g _)]

/-- The Leibniz rule for the contraction with a covector. -/
theorem onCoefficients_contractLeft (X : Derivation 𝕜 R R) (g : Fin n → R)
    (x : ExteriorAlgebra R (Fin n → R)) :
    onCoefficients X (contractLeft (covector g) x) =
      contractLeft (covector fun i ↦ X (g i)) x +
        contractLeft (covector g) (onCoefficients X x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [onCoefficients_scalar, contractLeft_algebraMap, map_zero, add_zero]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | ι_mul x v hx =>
    simp only [contractLeft_ι_mul, onCoefficients_mul, onCoefficients_ι, map_sub, map_add, hx,
      onCoefficients_smul_right, derivation_covector, add_smul, mul_add]
    abel

/-- The action on coefficients commutes with the grading involution. -/
private theorem onCoefficients_involute (X : Derivation 𝕜 R R)
    (x : ExteriorAlgebra R (Fin n → R)) :
    onCoefficients X (involute x) = involute (onCoefficients X x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp only [onCoefficients_scalar, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    simp only [map_mul, onCoefficients_mul, onCoefficients_ι, map_add, involute_ι, map_neg, hx]

/-- The action on coefficients commutes with the contraction with a coordinate. -/
private theorem onCoefficients_lower (X : Derivation 𝕜 R R) (i : Fin n)
    (x : ExteriorAlgebra R (Fin n → R)) :
    onCoefficients X (lower i x) = lower i (onCoefficients X x) := by
  have coordinate : (LinearMap.proj i : (Fin n → R) →ₗ[R] R) = covector (Pi.single i 1) := by
    ext j
    simp [Pi.single_apply]
  have constant : (covector fun j ↦ X ((Pi.single i 1 : Fin n → R) j)) = 0 := by
    ext j
    simp [Pi.single_apply, apply_ite X]
  rw [lower, coordinate, onCoefficients_contractLeft, constant, map_zero, LinearMap.zero_apply,
    zero_add]

/-- A derivation that annihilates the matrix `B` acts by a derivation of the bracket defined
by `B`. -/
theorem onCoefficients_bigBracket (X : Derivation 𝕜 R R) {B : Matrix (Fin n) (Fin n) R}
    (hB : ∀ i j, X (B i j) = 0) (x y : ExteriorAlgebra R (Fin n → R)) :
    onCoefficients X (bigBracket B x y) =
      bigBracket B (onCoefficients X x) y + bigBracket B x (onCoefficients X y) := by
  simp only [bigBracket_apply, map_sum, onCoefficients_smul_right, hB, zero_smul, add_zero,
    onCoefficients_mul, onCoefficients_involute, onCoefficients_lower, smul_add,
    Finset.sum_add_distrib]

end Resolution
