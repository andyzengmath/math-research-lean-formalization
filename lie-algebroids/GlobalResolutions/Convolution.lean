module

public import GlobalResolutions.SimplicialPrism
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Ring.Aut

@[expose] public section

/-!
# Signed Alexander–Whitney convolution

All simplicial cochains with values in a graded ring form an ordinary associative
ring under convolution. The parity automorphism handles sums of internal degrees.
On a homogeneous front factor it gives the sign in the product of Section 7.

The finite sum over cuts is defined by peeling off the cut at the first vertex.
Its dependent index records the lengths of both blocks, including length zero.
-/

open CategoryTheory
open scoped Simplicial

namespace GlobalResolutions.Raw

section Splits

variable {B L : Type*} [AddCommMonoid B] [AddCommMonoid L] {n : ℕ}

/-- Sum `F p r` over the `n + 1` decompositions `p + r = n`. -/
def splits : (n : ℕ) → (∀ p r : ℕ, p + r = n → B) → B
  | 0, F => F 0 0 rfl
  | n + 1, F =>
    F 0 (n + 1) (Nat.zero_add _) + splits n (fun p r h => F (p + 1) r (by omega))

@[simp] theorem splits_zero_degree (F : ∀ p r : ℕ, p + r = 0 → B) :
    splits 0 F = F 0 0 rfl := rfl

theorem splits_succ_left (F : ∀ p r : ℕ, p + r = n + 1 → B) :
    splits (n + 1) F =
      F 0 (n + 1) (Nat.zero_add _) + splits n (fun p r h => F (p + 1) r (by omega)) := rfl

theorem splits_succ_right (F : ∀ p r : ℕ, p + r = n + 1 → B) :
    splits (n + 1) F =
      splits n (fun p r h => F p (r + 1) (by omega)) + F (n + 1) 0 rfl := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [splits_succ_left, ih, ← add_assoc]
    rfl

theorem splits_congr {F G : ∀ p r : ℕ, p + r = n → B}
    (h : ∀ p r e, F p r e = G p r e) : splits n F = splits n G :=
  congrArg (splits n) (funext fun p => funext fun r => funext (h p r))

@[simp] theorem splits_zero (n : ℕ) : splits n (fun _ _ _ => (0 : B)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [splits_succ_left, ih, zero_add]

theorem splits_eq_zero (F : ∀ p r : ℕ, p + r = n → B) (h : ∀ p r e, F p r e = 0) :
    splits n F = 0 := (splits_congr (G := fun _ _ _ => 0) h).trans (splits_zero n)

/-- A sum over the cuts of a simplex in which only the cut at the position `p` contributes. -/
theorem splits_eq_single {p r : ℕ} (h : p + r = n) (F : ∀ p r : ℕ, p + r = n → B)
    (hF : ∀ p' r' e, p' ≠ p → F p' r' e = 0) : splits n F = F p r h := by
  induction n generalizing p with
  | zero =>
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ r = 0 := by omega
    rfl
  | succ n ih =>
    rw [splits_succ_left]
    cases p with
    | zero =>
      obtain rfl : r = n + 1 := by omega
      rw [splits_eq_zero _ fun p' r' e => hF _ _ _ (Nat.succ_ne_zero p'), add_zero]
    | succ p =>
      rw [hF 0 _ _ (Nat.succ_ne_zero p).symm, zero_add]
      exact ih (by omega) (fun p r e => F (p + 1) r (by omega))
        fun p' r' e hp => hF _ _ _ fun h => hp (Nat.succ_injective h)

theorem splits_add (F G : ∀ p r : ℕ, p + r = n → B) :
    splits n (fun p r e => F p r e + G p r e) = splits n F + splits n G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [splits_succ_left, ih, splits_succ_left F, splits_succ_left G]
    exact add_add_add_comm _ _ _ _

theorem map_splits {M : Type*} [FunLike M B L] [AddMonoidHomClass M B L]
    (f : M) (F : ∀ p r : ℕ, p + r = n → B) :
    f (splits n F) = splits n (fun p r e => f (F p r e)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [splits_succ_left, map_add, ih]
    rfl

theorem sum_splits {ι : Type*} (s : Finset ι) (F : ι → ∀ p r : ℕ, p + r = n → B) :
    (∑ i ∈ s, splits n (F i)) = splits n (fun p r e => ∑ i ∈ s, F i p r e) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [splits_succ_left, Finset.sum_add_distrib]
    rw [ih]

/-- Rebracket a sum over all triples of consecutive block lengths. -/
theorem splits_assoc (F : ∀ p r t : ℕ, p + r + t = n → B) :
    splits n (fun i t hi => splits i (fun p r h => F p r t (by omega))) =
      splits n (fun p j hj => splits j (fun r t h => F p r t (by omega))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [splits_succ_left, splits_zero_degree, splits_add, ← add_assoc]
    exact congrArg (_ + ·) (ih (fun p r t h => F (p + 1) r t (by omega)))

end Splits

variable {n : ℕ}

theorem splits_mem {B : Type*} [AddCommGroup B] {S : AddSubgroup B}
    (F : ∀ p r : ℕ, p + r = n → B) (h : ∀ p r e, F p r e ∈ S) : splits n F ∈ S := by
  induction n with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    rw [splits_succ_left]
    exact S.add_mem (h _ _ _) (ih _ fun p r _ => h (p + 1) r _)

theorem smul_splits {B : Type*} [AddCommGroup B] (z : ℤ) (F : ∀ p r : ℕ, p + r = n → B) :
    z • splits n F = splits n (fun p r e => z • F p r e) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [splits_succ_left, smul_add, ih]
    rfl

/-- The internal grading, parity, and lower bound on coefficient degrees. -/
class Coeff (R : Type*) [Ring R] where
  grade : ℤ → AddSubgroup R
  one_mem : (1 : R) ∈ grade 0
  mul_mem : ∀ {q s : ℤ} {x y : R}, x ∈ grade q → y ∈ grade s → x * y ∈ grade (q + s)
  sign : R ≃+* R
  involutive : Function.Involutive sign
  sign_apply : ∀ {q : ℤ} {x : R}, x ∈ grade q → sign x = koszul q • x
  width : ℕ
  below : ∀ {q : ℤ} {x : R}, q < -(width : ℤ) → x ∈ grade q → x = 0

variable {R : Type*} [Ring R]

theorem splits_mul (F : ∀ p r : ℕ, p + r = n → R) (x : R) :
    splits n F * x = splits n (fun p r e => F p r e * x) :=
  map_splits (AddMonoidHom.mulRight x) F

theorem mul_splits (x : R) (F : ∀ p r : ℕ, p + r = n → R) :
    x * splits n F = splits n (fun p r e => x * F p r e) :=
  map_splits (AddMonoidHom.mulLeft x) F

section Twist

variable [Coeff R]

/-- Move a coefficient through a block of simplicial length `r`. -/
def twist (r : ℕ) : R ≃+* R := Coeff.sign ^ r

@[simp] theorem twist_zero (x : R) : twist 0 x = x := by
  rw [twist, pow_zero, RingAut.one_apply]

theorem twist_add (r t : ℕ) (x : R) : twist (r + t) x = twist t (twist r x) := by
  simp only [twist, Nat.add_comm r t, pow_add, RingAut.mul_apply]

theorem twist_apply {q : ℤ} {x : R} (r : ℕ) (hx : x ∈ Coeff.grade q) :
    twist r x = koszul (q * r) • x := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : twist 1 x = koszul q • x := by rw [twist, pow_one, Coeff.sign_apply hx]
    rw [twist_add, ih, map_zsmul, h1, smul_smul, Nat.cast_succ, mul_add, mul_one, koszul_add]

end Twist

open GlobalResolutions.Prism

variable {X : SSet}

@[simp] theorem slice_full (σ : X _⦋n⦌) : slice 0 n (by omega) σ = σ := by
  have e : sliceMap 0 n (by omega) = 𝟙 ⦋n⦌ := by
    ext i
    exact Nat.zero_add _
  unfold slice
  rw [e]
  simp

/-- The full family of simplicial cochains, before imposing a total degree. -/
structure Cochain (X : SSet) (R : Type*) where
  val : ∀ n : ℕ, X _⦋n⦌ → R

namespace Cochain

omit [Ring R] in
@[ext] theorem ext {x y : Cochain X R} (h : ∀ n σ, x.val n σ = y.val n σ) : x = y := by
  cases x
  cases y
  exact congrArg Cochain.mk (funext fun n => funext (h n))

instance : Zero (Cochain X R) := ⟨⟨0⟩⟩
instance : Add (Cochain X R) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (Cochain X R) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (Cochain X R) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul ℕ (Cochain X R) := ⟨fun n x => ⟨n • x.val⟩⟩
instance : SMul ℤ (Cochain X R) := ⟨fun z x => ⟨z • x.val⟩⟩

instance : AddCommGroup (Cochain X R) :=
  Function.Injective.addCommGroup val (fun _ _ h => ext fun n σ => congrFun (congrFun h n) σ)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem zero_val (n : ℕ) (σ : X _⦋n⦌) : (0 : Cochain X R).val n σ = 0 := rfl

@[simp] theorem add_val (x y : Cochain X R) (n : ℕ) (σ : X _⦋n⦌) :
    (x + y).val n σ = x.val n σ + y.val n σ := rfl

@[simp] theorem sub_val (x y : Cochain X R) (n : ℕ) (σ : X _⦋n⦌) :
    (x - y).val n σ = x.val n σ - y.val n σ := rfl

@[simp] theorem neg_val (x : Cochain X R) (n : ℕ) (σ : X _⦋n⦌) :
    (-x).val n σ = -x.val n σ := rfl

@[simp] theorem smul_val (z : ℤ) (x : Cochain X R) (n : ℕ) (σ : X _⦋n⦌) :
    (z • x).val n σ = z • x.val n σ := rfl

instance : One (Cochain X R) := ⟨⟨fun n _ => if n = 0 then 1 else 0⟩⟩

@[simp] theorem one_val_zero (σ : X _⦋0⦌) : (1 : Cochain X R).val 0 σ = 1 := rfl

@[simp] theorem one_val_succ (n : ℕ) (σ : X _⦋n + 1⦌) :
    (1 : Cochain X R).val (n + 1) σ = 0 := rfl

variable [Coeff R]

instance : Mul (Cochain X R) where
  mul x y := ⟨fun n σ => splits n fun p r h =>
    twist r (x.val p (slice 0 p (by omega) σ)) * y.val r (slice p r h.le σ)⟩

theorem mul_val (x y : Cochain X R) (n : ℕ) (σ : X _⦋n⦌) :
    (x * y).val n σ = splits n (fun p r h =>
      twist r (x.val p (slice 0 p (by omega) σ)) * y.val r (slice p r h.le σ)) := rfl

/-- A homogeneous front cochain recovers the bidegree sign `(-1)^(q*r)`. -/
theorem mul_val_homogeneous {m : ℤ} {x : Cochain X R}
    (hx : ∀ (p : ℕ) σ, x.val p σ ∈ Coeff.grade (m - p)) (y : Cochain X R) (n : ℕ) (σ : X _⦋n⦌) :
    (x * y).val n σ = splits n (fun p r h =>
      cochainProduct (m - p) AddMonoidHom.mul (x.val p) (y.val r) h σ) := by
  rw [mul_val]
  apply splits_congr
  intro p r h
  rw [twist_apply r (hx p _), smul_mul_assoc]
  rfl

theorem convolution_assoc (x y z : Cochain X R) : x * y * z = x * (y * z) := by
  apply ext
  intro n σ
  let F : ∀ p r t : ℕ, p + r + t = n → R := fun p r t h =>
    twist (r + t) (x.val p (slice 0 p (by omega) σ)) *
      (twist t (y.val r (slice p r (by omega) σ)) * z.val t (slice (p + r) t h.le σ))
  simp only [mul_val, map_splits, splits_mul, mul_splits, map_mul, mul_assoc, slice_slice,
    zero_add, add_zero]
  refine Eq.trans ?_ ((splits_assoc F).trans ?_)
  · apply splits_congr
    intro i t hi
    apply splits_congr
    intro p r h
    subst i
    simp only [F, twist_add]
  · apply splits_congr
    intro p j hj
    apply splits_congr
    intro r t h
    subst j
    rfl

theorem unit_mul (x : Cochain X R) : 1 * x = x := by
  apply ext
  intro n σ
  cases n with
  | zero => simp only [mul_val, splits_zero_degree, one_val_zero, map_one, one_mul, slice_full]
  | succ n =>
    rw [mul_val, splits_succ_left]
    simp only [one_val_zero, one_val_succ, map_one, map_zero, zero_mul, splits_zero, add_zero,
      one_mul, slice_full]

theorem mul_unit (x : Cochain X R) : x * 1 = x := by
  apply ext
  intro n σ
  cases n with
  | zero => simp only [mul_val, splits_zero_degree, one_val_zero, twist_zero, mul_one, slice_full]
  | succ n =>
    rw [mul_val, splits_succ_right]
    simp only [one_val_zero, one_val_succ, twist_zero, mul_zero, splits_zero, zero_add, mul_one,
      slice_full]

instance : Ring (Cochain X R) where
  mul_assoc := convolution_assoc
  one_mul := unit_mul
  mul_one := mul_unit
  zero_mul x := by
    ext n σ
    simp only [mul_val, zero_val, map_zero, zero_mul, splits_zero]
  mul_zero x := by
    ext n σ
    simp only [mul_val, zero_val, mul_zero, splits_zero]
  left_distrib x y z := by
    ext n σ
    simp only [mul_val, add_val, mul_add, splits_add]
  right_distrib x y z := by
    ext n σ
    simp only [mul_val, add_val, map_add, add_mul, splits_add]

end Cochain

end GlobalResolutions.Raw
