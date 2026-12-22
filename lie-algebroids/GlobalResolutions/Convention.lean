module

public import GlobalResolutions.RawCochains
public import GlobalResolutions.Degeneracy
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cochain signs in all degrees

Section 9 compares the signed Alexander–Whitney product and the inner differential
with the Arias Abad–Schätz convention. The latter uses the total degree of the
back cochain in composition and the total degree of the input in the face signs.
Both operations below act directly on the simplicial cochains of Section 7.
-/

open scoped Simplicial

namespace GlobalResolutions.Convention

open Raw

/-- The exponent for total degree `m` and simplicial degree `p`. -/
def t (p : ℕ) (m : ℤ) : ℤ := p * m + (p : ℤ) * ((p : ℤ) + 1) / 2

/-- The object exponent. -/
def e (p : ℕ) : ℤ := (p : ℤ) * ((p : ℤ) - 1) / 2

private theorem twice_triangle (p : ℤ) : 2 * (p * (p + 1) / 2) = p * (p + 1) :=
  Int.mul_ediv_cancel' (Int.two_dvd_mul_add_one p)

private theorem triangle_add (p r : ℤ) :
    (p + r) * (p + r + 1) / 2 = p * (p + 1) / 2 + r * (r + 1) / 2 + p * r := by
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  rw [twice_triangle (p + r), mul_add (2 : ℤ), mul_add (2 : ℤ), twice_triangle p,
    twice_triangle r]
  ring

theorem product_exponent (p r : ℕ) (m n : ℤ) :
    t (p + r) (m + n) + (m - p) * r =
      p * n + (t p m + t r n) + 2 * (m * r) := by
  unfold t
  rw [Nat.cast_add, triangle_add]
  ring

theorem inner_exponent (p : ℕ) (m : ℤ) :
    t (p + 1) (m + 1) = m + t p m + 2 * ((p : ℤ) + 1) := by
  unfold t
  rw [Nat.cast_succ, triangle_add, show (1 : ℤ) * (1 + 1) / 2 = 1 by decide]
  ring

theorem object_exponent (p : ℕ) : t p 1 = e p + 2 * p := by
  have hp : (p : ℤ) * ((p : ℤ) + 1) = (p : ℤ) * ((p : ℤ) - 1) + (p : ℤ) * 2 := by ring
  unfold t e
  rw [hp, Int.add_mul_ediv_right _ _ (by decide : (2 : ℤ) ≠ 0)]
  ring

theorem left_twist_exponent (p r : ℕ) (m : ℤ) :
    t (p + r) (m + 1) + (1 - (p : ℤ)) * r =
      p * m + e p + t r m + 2 * ((p : ℤ) + r) := by
  rw [add_comm m 1, product_exponent, object_exponent]
  ring

theorem right_twist_exponent (p r : ℕ) (m : ℤ) :
    t (p + r) (m + 1) + m + 1 + (m - p) * r =
      m + p + 1 + t p m + e r + 2 * (r * (m + 1)) := by
  rw [show t (p + r) (m + 1) + m + 1 + (m - p) * r =
    t (p + r) (m + 1) + (m - p) * r + (m + 1) by ring, product_exponent, object_exponent]
  ring

private theorem koszul_even_shift (a b : ℤ) : koszul (a + 2 * b) = koszul a := by
  rw [two_mul, koszul_add, koszul_add, koszul_sq, mul_one]

variable {X : SSet} {R : Type*} [Ring R] {m : ℤ} {x : Cochain X R}

def rescale (m : ℤ) (x : Cochain X R) : Cochain X R :=
  ⟨fun p σ => koszul (t p m) • x.val p σ⟩

theorem twice (m : ℤ) (x : Cochain X R) : rescale m (rescale m x) = x := by
  ext p σ
  change koszul (t p m) • koszul (t p m) • x.val p σ = x.val p σ
  rw [smul_smul, koszul_sq, one_smul]

/-- The sign dictionary is an additive involution, defined for every integer degree. -/
def T (m : ℤ) : Cochain X R ≃+ Cochain X R where
  toFun := rescale m
  invFun := rescale m
  left_inv := twice m
  right_inv := twice m
  map_add' x y := by
    ext p σ
    exact smul_add (koszul (t p m)) (x.val p σ) (y.val p σ)

theorem T_val (m : ℤ) (x : Cochain X R) (p : ℕ) (σ : X _⦋p⦌) :
    (T m x).val p σ = koszul (t p m) • x.val p σ := rfl

@[simp] theorem T_T (m : ℤ) (x : Cochain X R) : T m (T m x) = x := twice m x

theorem T_object (x : Cochain X R) (p : ℕ) (σ : X _⦋p⦌) :
    (T 1 x).val p σ = koszul (e p) • x.val p σ := by
  rw [T_val, object_exponent, koszul_even_shift]

@[simp] theorem T_vertex (m : ℤ) (x : Cochain X R) (σ : X _⦋0⦌) :
    (T m x).val 0 σ = x.val 0 σ := by
  simp [T_val, t]

/-- The underlying object edge map itself is preserved. -/
@[simp] theorem T_edge (x : Cochain X R) (σ : X _⦋1⦌) :
    (T 1 x).val 1 σ = x.val 1 σ := by
  simp [T_object, e]

@[simp] theorem T_unit (m : ℤ) : T m (1 : Cochain X R) = 1 := by
  ext p σ
  cases p with
  | zero => exact T_vertex m _ σ
  | succ p => simp [T_val]

theorem T_val_zero_iff (m : ℤ) (x : Cochain X R) (p : ℕ) (σ : X _⦋p⦌) :
    (T m x).val p σ = 0 ↔ x.val p σ = 0 := by
  constructor
  · intro h
    have h' := T_val m (T m x) p σ
    rw [T_T, h, smul_zero] at h'
    exact h'
  · intro h
    rw [T_val, h, smul_zero]

theorem T_normalized_component (m : ℤ) (x : Cochain X R) (p : ℕ) :
    Prism.Normalized ((T m x).val (p + 1)) ↔ Prism.Normalized (x.val (p + 1)) := by
  simp only [Prism.Normalized, T_val_zero_iff]

theorem T_normalized_iff (m : ℤ) (x : Cochain X R) :
    (T m x).Normalized ↔ x.Normalized := by
  simp only [Cochain.Normalized, T_normalized_component]

theorem T_strictUnit_iff (x : Cochain X R) : (T 1 x).StrictUnit ↔ x.StrictUnit := by
  simp only [Cochain.StrictUnit, T_edge, Prism.Normalized, T_val_zero_iff]

/-- AAS composition with a back cochain of total degree `n`. -/
def aasProduct (n : ℤ) (x y : Cochain X R) : Cochain X R :=
  ⟨fun k σ => splits k fun p r h =>
    koszul (p * n) • (x.val p (Prism.slice 0 p (by omega) σ) *
      y.val r (Prism.slice p r h.le σ))⟩

/-- The inner differential with the AAS input-degree sign. -/
def aasInner (m : ℤ) (x : Cochain X R) : Cochain X R := koszul m • differential x

theorem aasInner_succ (m : ℤ) (x : Cochain X R) (p : ℕ) (σ : X _⦋p + 1⦌) :
    (aasInner m x).val (p + 1) σ = ∑ i : Fin p, koszul ((i.val : ℤ) + 1 + m) •
      x.val p (X.δ i.castSucc.succ σ) := by
  simp only [aasInner, Cochain.smul_val, differential_succ, Prism.innerCochain, Prism.inner,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← koszul_natCast, ← koszul_add, Nat.cast_succ, add_comm m]

theorem T_differential (m : ℤ) (x : Cochain X R) :
    T (m + 1) (differential x) = aasInner m (T m x) := by
  ext k σ
  cases k with
  | zero => simp [aasInner]
  | succ p =>
    simp only [T_val, aasInner, Cochain.smul_val, differential_succ, Prism.innerCochain,
      Prism.inner, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_exponent, koszul_even_shift, koszul_add, mul_smul]
    exact congrArg (koszul m • ·) (smul_comm _ _ _)

/-- Twisted differential expressed entirely in the AAS convention. -/
def aasD (W V : Cochain X R) (m : ℤ) (x : Cochain X R) : Cochain X R :=
  aasInner m x + aasProduct m W x - koszul m • aasProduct 1 x V

/-- The AAS structure equation, with the inner faces on the left. -/
def aasMC (F : Cochain X R) : Prop := differential F = aasProduct 1 F F

variable [Coeff R]

theorem T_mem (a : ℤ) (hx : x ∈ grade X R m) : T a x ∈ grade X R m := by
  intro p σ
  exact (Coeff.grade _).zsmul_mem (hx p σ) _

theorem T_mem_iff (a : ℤ) : T a x ∈ grade X R m ↔ x ∈ grade X R m := by
  refine ⟨fun h => ?_, T_mem a⟩
  simpa only [T_T] using T_mem a h

theorem T_mul (hx : x ∈ grade X R m) (n : ℤ) (y : Cochain X R) :
    T (m + n) (x * y) = aasProduct n (T m x) (T n y) := by
  ext k σ
  rw [T_val, Cochain.mul_val_homogeneous hx, smul_splits]
  apply splits_congr
  intro p r h
  subst k
  simp only [Prism.cochainProduct, AddMonoidHom.mul_apply, T_val, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  rw [← koszul_add, product_exponent, koszul_even_shift, koszul_add, koszul_add,
    mul_comm (koszul (t p m)) (koszul (t r n))]

theorem mc_iff (hx : x ∈ grade X R 1) :
    differential x + x * x = 0 ↔ aasMC (T 1 x) := by
  rw [← (T (X := X) (R := R) ((1 : ℤ) + 1)).map_eq_zero_iff, map_add,
    T_differential, T_mul hx 1, aasInner, koszul_one, neg_smul, one_smul, neg_add_eq_zero]
  rfl

theorem T_object_mc (W : TwistedPrism.Twisting (algebra X R)) : aasMC (T 1 W.r) :=
  (mc_iff W.degree).mp W.mc

/-- Conversion of the degree-one Maurer–Cartan data in either direction. -/
def twistingEquiv (X : SSet) (R : Type*) [Ring R] [Coeff R] :
    TwistedPrism.Twisting (algebra X R) ≃
      {F : Cochain X R // F ∈ grade X R 1 ∧ aasMC F} where
  toFun W := ⟨T 1 W.r, T_mem 1 W.degree, T_object_mc W⟩
  invFun F := ⟨T 1 F.val, T_mem 1 F.property.1, by
    apply (mc_iff (T_mem 1 F.property.1)).mpr
    rw [T_T]
    exact F.property.2⟩
  left_inv W := by
    have ext : ∀ U V : TwistedPrism.Twisting (algebra X R), U.r = V.r → U = V := by
      rintro ⟨u, _, _⟩ ⟨v, _, _⟩ huv
      change u = v at huv
      subst v
      rfl
    exact ext _ _ (T_T 1 W.r)
  right_inv F := Subtype.ext (T_T 1 F.val)

/-- Composition and the two object twists use the same rescaling in every degree. -/
theorem T_D (W V : TwistedPrism.Twisting (algebra X R)) (hx : x ∈ grade X R m) :
    T (m + 1) ((algebra X R).D W V m x) = aasD (T 1 W.r) (T 1 V.r) m (T m x) := by
  have hW := T_mul (m := 1) W.degree m x
  rw [add_comm (1 : ℤ) m] at hW
  change T (m + 1) (differential x + W.r * x - koszul m • (x * V.r)) = _
  rw [map_sub, map_add, map_zsmul, T_differential, hW, T_mul hx 1]
  rfl

end GlobalResolutions.Convention
