module

public import GlobalResolutions.CochainFaces
public import GlobalResolutions.Convolution
public import GlobalResolutions.TwistedPrism

@[expose] public section

/-!
# Total cochains and the inner differential

Assemble the bidegree identities of Section 7 on simplicial sets with fixed
graded coefficients. The grading is by total degree, even when the coefficient
degree is negative. Each evaluation uses a finite sum over cuts.
-/

open CategoryTheory
open scoped Simplicial

namespace GlobalResolutions.Raw

open GlobalResolutions.Prism

variable {X : SSet} {R : Type*} [Ring R]

/-- The component at zero is zero. At n+1 use just the n inner faces. -/
def differential : Cochain X R →+ Cochain X R where
  toFun x := ⟨fun n => match n with
    | 0 => 0
    | k + 1 => innerCochain (x.val k)⟩
  map_zero' := by
    ext n σ
    cases n with
    | zero => rfl
    | succ n => simp [innerCochain, inner]
  map_add' := by
    intro x y
    ext n σ
    cases n with
    | zero => exact (zero_add _).symm
    | succ n => simp [innerCochain, inner, smul_add, Finset.sum_add_distrib]

@[simp] theorem differential_zero (x : Cochain X R) : (differential x).val 0 = 0 := rfl

@[simp] theorem differential_succ (x : Cochain X R) (n : ℕ) :
    (differential x).val (n + 1) = innerCochain (x.val n) := rfl

theorem differential_sq (x : Cochain X R) : differential (differential x) = 0 := by
  ext n σ
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => exact congrFun (innerCochain_sq (x.val n)) σ

variable [Coeff R]

/-- A degree-m cochain has internal degree m - p on p-simplices. -/
def grade (X : SSet) (R : Type*) [Ring R] [Coeff R] (m : ℤ) : AddSubgroup (Cochain X R) where
  carrier := {x | ∀ (p : ℕ) σ, x.val p σ ∈ Coeff.grade (m - p)}
  zero_mem' _ _ := (Coeff.grade _).zero_mem
  add_mem' hx hy p σ := (Coeff.grade _).add_mem (hx p σ) (hy p σ)
  neg_mem' hx p σ := (Coeff.grade _).neg_mem (hx p σ)

variable {m l : ℤ} {x y : Cochain X R}

theorem one_mem : (1 : Cochain X R) ∈ grade X R 0 := by
  intro p σ
  cases p with
  | zero => simpa using (Coeff.one_mem (R := R))
  | succ p => exact (Coeff.grade _).zero_mem

theorem mul_mem (hx : x ∈ grade X R m) (hy : y ∈ grade X R l) :
    x * y ∈ grade X R (m + l) := by
  intro n σ
  rw [Cochain.mul_val]
  apply splits_mem
  intro p r h
  rw [twist_apply r (hx p _), smul_mul_assoc,
    show m + l - n = m - p + (l - r) by omega]
  exact (Coeff.grade _).zsmul_mem (Coeff.mul_mem (hx p _) (hy r _)) _

theorem differential_mem (hx : x ∈ grade X R m) :
    differential x ∈ grade X R (m + 1) := by
  intro n σ
  cases n with
  | zero => exact (Coeff.grade _).zero_mem
  | succ n =>
    rw [differential_succ, show m + 1 - ↑(n + 1) = m - n by omega]
    unfold innerCochain inner
    apply AddSubgroup.sum_mem
    intro i _
    exact (Coeff.grade _).zsmul_mem (hx n _) _

/-- Bounded internal degree makes each homogeneous product locally finite. -/
theorem val_eq_zero (hx : x ∈ grade X R m) {p : ℕ}
    (hp : m + Coeff.width (R := R) < (p : ℤ)) (σ : X _⦋p⦌) : x.val p σ = 0 :=
  Coeff.below (by omega) (hx p σ)

omit [Coeff R] in
private theorem inner_splits {n : ℕ} (F : ∀ p r : ℕ, p + r = n → X _⦋n⦌ → R)
    (σ : X _⦋n + 1⦌) :
    innerCochain (fun t => splits n fun p r h => F p r h t) σ =
      splits n (fun p r h => innerCochain (F p r h) σ) := by
  simp only [innerCochain, inner, smul_splits, sum_splits]

/-- The two extreme cuts in the product rule vanish because δ has zero
component in simplicial degree zero. -/
theorem differential_mul (hx : x ∈ grade X R m) (y : Cochain X R) :
    differential (x * y) = differential x * y + koszul m • (x * differential y) := by
  ext n σ
  rw [Cochain.add_val, Cochain.smul_val, Cochain.mul_val_homogeneous (differential_mem hx),
    Cochain.mul_val_homogeneous hx]
  cases n with
  | zero => simp [cochainProduct]
  | succ n =>
    rw [differential_succ, show (x * y).val n = _ from
      funext (Cochain.mul_val_homogeneous hx y n), inner_splits, splits_succ_left
        (n := n) (fun p r h => cochainProduct (m + 1 - p) AddMonoidHom.mul
          ((differential x).val p) (y.val r) h σ), splits_succ_right
        (n := n) (fun p r h => cochainProduct (m - p) AddMonoidHom.mul
          (x.val p) ((differential y).val r) h σ)]
    have hfront : cochainProduct (n := n + 1) (m + 1 - ↑(0 : ℕ)) AddMonoidHom.mul
        ((differential x).val 0) (y.val (n + 1)) (Nat.zero_add _) σ = 0 := by
      simp [cochainProduct]
    have hback : cochainProduct (m - ↑(n + 1)) AddMonoidHom.mul
        (x.val (n + 1)) ((differential y).val 0) rfl σ = 0 := by
      simp [cochainProduct]
    rw [hfront, hback, zero_add, add_zero, smul_splits, ← splits_add]
    apply splits_congr
    intro p r h
    rw [innerCochain_product, Pi.add_apply, Pi.smul_apply, differential_succ, differential_succ,
      show (p : ℤ) + (m - p) = m by omega, show m + 1 - ↑(p + 1) = m - p by omega]

/-- Lemma 7.1 in the total cochain algebra, before twisting. -/
def algebra (X : SSet) (R : Type*) [Ring R] [Coeff R] :
    TwistedPrism.Cochains (Cochain X R) where
  grade := grade X R
  one_mem := one_mem
  mul_mem := mul_mem
  δ := differential
  δ_mem := differential_mem
  δ_sq _ := differential_sq _
  δ_mul hx _ := differential_mul hx _

end GlobalResolutions.Raw
