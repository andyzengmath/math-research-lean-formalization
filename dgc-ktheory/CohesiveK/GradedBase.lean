module

public import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Graded free right modules over a general dg algebra

The coefficient ring A⁰ may be noncommutative. In a finite homogeneous frame
with generator degrees w, the degree-n vectors have component i in Aⁿ⁻ʷ⁽ⁱ⁾.
The canonical differential carries the sign of the generator degree.
-/

@[expose] public section

noncomputable section

namespace CohesiveK

open Module LinearMap

universe u v w

/-- The nonnegative associative dg algebra of §2, in internal direct-sum form. -/
structure Dga (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] where
  part : ℤ → Submodule k A
  grading : GradedAlgebra part
  nonnegative : ∀ n : ℤ, n < 0 → part n = ⊥
  d : Module.End k A
  degree : ∀ n x, x ∈ part n → d x ∈ part (n + 1)
  square : ∀ x, d (d x) = 0
  leibniz : ∀ n x, x ∈ part n → ∀ a, d (x * a) = d x * a + (-1 : k) ^ n • (x * d a)

attribute [instance] Dga.grading

namespace Dga

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {I : Type w} (B : Dga k A) (w : I → ℤ)

/-- The degree-zero subalgebra. -/
def coefficients : Subalgebra k A where
  carrier := B.part 0
  add_mem' := fun hx hy ↦ add_mem hx hy
  zero_mem' := zero_mem _
  one_mem' := SetLike.one_mem_graded B.part
  mul_mem' := by
    intro x y hx hy
    simpa using (SetLike.mul_mem_graded (A := B.part) hx hy)
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (SetLike.one_mem_graded B.part)

/-- Multiplication on the right, on every free coordinate. -/
def act (k : Type u) [Field k] [Algebra k A] (a : A) : Module.End k (I → A) where
  toFun x i := x i * a
  map_add' x y := funext fun i ↦ add_mul (x i) (y i) a
  map_smul' c x := funext fun i ↦ smul_mul_assoc c (x i) a

theorem act_zero (x : I → A) : act k (0 : A) x = 0 := funext fun _ ↦ mul_zero _

/-- Homogeneous vectors of a finite free right module with shifts w. -/
def piece (n : ℤ) : Submodule k (I → A) where
  carrier := {x | ∀ i, x i ∈ B.part (n - w i)}
  zero_mem' := fun _ ↦ zero_mem _
  add_mem' := fun hx hy i ↦ add_mem (hx i) (hy i)
  smul_mem' := fun c _ hx i ↦ Submodule.smul_mem _ c (hx i)

theorem act_mem {m n : ℤ} {x : I → A} {a : A} (hx : x ∈ B.piece w m) (ha : a ∈ B.part n) :
    act k a x ∈ B.piece w (m + n) := by
  intro i
  rw [show m + n - w i = m - w i + n by omega]
  exact SetLike.mul_mem_graded (hx i) ha

/-- Testing an equality on homogeneous vectors suffices on a finite free module. -/
theorem on_pieces [Fintype I] {V : Type*} [AddCommGroup V] [Module k V]
    {f g : (I → A) →ₗ[k] V} (h : ∀ n x, x ∈ B.piece w n → f x = g x) : f = g := by
  classical
  let e (i : I) := LinearMap.single k (fun _ : I ↦ A) i
  have he (i : I) : f.comp (e i) = g.comp (e i) := by
    apply DirectSum.decompose_lhom_ext B.part
    intro n
    apply LinearMap.ext
    intro x
    apply h (w i + n) (e i x.val)
    intro j
    by_cases ij : i = j
    · subst j
      simp [e]
    · change (Pi.single i x.val : I → A) j ∈ B.part (w i + n - w j)
      rw [Pi.single_eq_of_ne (Ne.symm ij)]
      exact zero_mem _
  apply LinearMap.ext
  intro x
  have sum : ∑ i, e i (x i) = x := by
    funext j
    simp [e, Finset.sum_apply, Pi.single_apply]
  rw [← sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ DFunLike.congr_fun (he i) (x i)

/-- A Leibniz operator can have nonzero curvature. -/
structure Operator (D : Module.End k (I → A)) : Prop where
  degree : ∀ n x, x ∈ B.piece w n → D x ∈ B.piece w (n + 1)
  leibniz : ∀ n x, x ∈ B.piece w n → ∀ a,
    D (act k a x) = act k a (D x) + (-1 : k) ^ n • act k (B.d a) x

def canonical : Module.End k (I → A) where
  toFun x i := (-1 : k) ^ w i • B.d (x i)
  map_add' x y := funext fun i ↦ by simp [smul_add]
  map_smul' c x := funext fun i ↦ by simp [smul_comm c]

theorem canonical_apply (x : I → A) (i : I) :
    B.canonical w x i = (-1 : k) ^ w i • B.d (x i) := rfl

theorem canonical_op : B.Operator w (B.canonical w) := by
  constructor
  · intro n x hx i
    rw [canonical_apply, show n + 1 - w i = n - w i + 1 by omega]
    exact Submodule.smul_mem _ _ (B.degree _ _ (hx i))
  · intro n x hx a
    funext i
    change (-1 : k) ^ w i • B.d (x i * a) =
      ((-1 : k) ^ w i • B.d (x i)) * a + (-1 : k) ^ n • (x i * B.d a)
    rw [B.leibniz _ _ (hx i), smul_add, smul_mul_assoc, smul_smul,
      ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), add_sub_cancel]

theorem canonical_square (x : I → A) : B.canonical w (B.canonical w x) = 0 := by
  funext i
  rw [canonical_apply, canonical_apply, map_smul, B.square, smul_zero, smul_zero]
  rfl

variable {B w} {D D' : Module.End k (I → A)}

/-- The curvature of a Leibniz operator is a right-linear operator. -/
theorem Operator.curvature [Fintype I] (h : B.Operator w D) (x : I → A) (a : A) :
    D (D (act k a x)) = act k a (D (D x)) := by
  have eq : (D.comp D).comp (act k a) = (act k a).comp (D.comp D) := by
    apply B.on_pieces w
    intro n y hy
    change D (D (act k a y)) = act k a (D (D y))
    rw [h.leibniz n _ hy, map_add, map_smul, h.leibniz _ _ (h.degree _ _ hy),
      h.leibniz n _ hy, B.square, act_zero, smul_zero, add_zero,
      zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_one, mul_neg_one, neg_smul]
    abel
  exact DFunLike.congr_fun eq x

theorem Operator.difference [Fintype I] (h : B.Operator w D) (g : B.Operator w D')
    (x : I → A) (a : A) : (D - D') (act k a x) = act k a ((D - D') x) := by
  have eq : (D - D').comp (act k a) = (act k a).comp (D - D') := by
    apply B.on_pieces w
    intro n y hy
    change D (act k a y) - D' (act k a y) = act k a (D y - D' y)
    rw [h.leibniz n _ hy, g.leibniz n _ hy, map_sub, add_sub_add_right_eq_sub]
  exact DFunLike.congr_fun eq x

end Dga

end CohesiveK
