module

public import GlobalResolutions.Sign
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Twisting cochains and the mixed prism identity

This file treats the algebra in Proposition 7.3, Lemma 8.2 and the gauge-adjusted
homotopy in Theorem 8.3. Multiplication in the ambient ring is the cochain product,
with the right factor applied first. The integer-indexed additive subgroups record
homogeneous components. Only their unit and multiplication laws are needed.

The raw differential and prism identities of Lemmas 7.1 and 8.1 are inputs on
homogeneous elements. For the finite inverse, pointedness and the internal degree
bound enter through membership of `U - 1` in filtration level one and a vanishing
level. The files RawPrism and Pointed construct these data for cochains on simplicial
sets, and PlotOperations and PlotInvariance treat regular cochains on framed plots.
-/

namespace GlobalResolutions.TwistedPrism

/-- An abstract graded cochain algebra. It is a ring with additive subgroups of homogeneous elements
and an additive map `δ` of degree one, which has square zero and satisfies the graded product rule
on homogeneous elements. It is not assumed that the ring is the direct sum of these subgroups. In
the applications `δ` is the differential of cochains with the inner faces. -/
structure Cochains (A : Type*) [Ring A] where
  grade : ℤ → AddSubgroup A
  one_mem : (1 : A) ∈ grade 0
  mul_mem : ∀ {m n : ℤ} {x y : A}, x ∈ grade m → y ∈ grade n → x * y ∈ grade (m + n)
  δ : A →+ A
  δ_mem : ∀ {m : ℤ} {x : A}, x ∈ grade m → δ x ∈ grade (m + 1)
  δ_sq : ∀ {m : ℤ} {x : A}, x ∈ grade m → δ (δ x) = 0
  δ_mul : ∀ {m n : ℤ} {x y : A}, x ∈ grade m → y ∈ grade n →
    δ (x * y) = δ x * y + koszul m • (x * δ y)

variable {A B : Type*} [Ring A] [Ring B]

/-- A homogeneous Maurer–Cartan element. -/
structure Twisting (C : Cochains A) where
  r : A
  degree : r ∈ C.grade 1
  mc : C.δ r + r * r = 0

variable {C : Cochains A} {E : Cochains B} {m n : ℤ} {x y : A}

namespace Cochains

variable (C)

/-- The Hom differential on maps from `V` to `W`, at total degree `m`. -/
def D (W V : Twisting C) (m : ℤ) : A →+ A where
  toFun x := C.δ x + W.r * x - koszul m • (x * V.r)
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add, mul_add, add_mul, smul_add]
    abel

theorem D_apply (W V : Twisting C) (m : ℤ) (x : A) :
    C.D W V m x = C.δ x + W.r * x - koszul m • (x * V.r) := rfl

theorem D_mem (W V : Twisting C) (hx : x ∈ C.grade m) :
    C.D W V m x ∈ C.grade (m + 1) := by
  have hw : W.r * x ∈ C.grade (m + 1) := by
    simpa only [add_comm (1 : ℤ) m] using C.mul_mem W.degree hx
  exact (C.grade _).sub_mem ((C.grade _).add_mem (C.δ_mem hx) hw)
    ((C.grade _).zsmul_mem (C.mul_mem hx V.degree) _)

/-- Squaring the twisted differential cancels both Maurer–Cartan curvatures. -/
theorem D_sq (W V : Twisting C) (hx : x ∈ C.grade m) :
    C.D W V (m + 1) (C.D W V m x) = 0 := by
  rw [D_apply, D_apply, map_sub, map_add, map_zsmul, C.δ_sq hx,
    C.δ_mul W.degree hx, C.δ_mul hx V.degree,
    eq_neg_of_add_eq_zero_left W.mc, eq_neg_of_add_eq_zero_left V.mc]
  simp only [koszul_add_one, koszul_one, neg_smul, one_smul, mul_sub, sub_mul, mul_add,
    add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, smul_sub,
    smul_add, smul_neg, smul_smul, koszul_sq]
  abel

/-- Composition of twisted morphisms, with the same twist on both sides of the cut. -/
theorem D_mul (W T V : Twisting C) (hx : x ∈ C.grade m) (hy : y ∈ C.grade n) :
    C.D W V (m + n) (x * y) =
      C.D W T m x * y + koszul m • (x * C.D T V n y) := by
  simp only [D_apply, C.δ_mul hx hy, koszul_add, mul_sub, sub_mul, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, mul_assoc, smul_sub, smul_add, smul_smul]
  abel

theorem D_one (V : Twisting C) : C.D V V 0 1 = 0 := by
  have h := C.δ_mul C.one_mem C.one_mem
  simp only [one_mul, mul_one, koszul_zero, one_smul] at h
  have hδ : C.δ 1 = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
  simp [D_apply, hδ]

theorem D_closed_mul (W T V : Twisting C) {u : A} (hu : u ∈ C.grade 0) (hc : C.D W T 0 u = 0)
    (hx : x ∈ C.grade m) : C.D W V m (u * x) = u * C.D T V m x := by
  simpa only [zero_add, koszul_zero, one_smul, hc, zero_mul] using C.D_mul W T V hu hx

theorem pow_mem_zero (hx : x ∈ C.grade 0) (i : ℕ) : x ^ i ∈ C.grade 0 := by
  induction i with
  | zero => simpa only [pow_zero] using C.one_mem
  | succ i ih =>
    rw [pow_succ]
    simpa only [add_zero] using C.mul_mem ih hx

end Cochains

/-- A morphism of cochain algebras. It is a ring homomorphism which preserves the degrees and
commutes with the differentials. The main example is the pullback of cochains along a simplicial
map, for instance along an endpoint of a homotopy. -/
structure Endpoint (C : Cochains A) (E : Cochains B) where
  map : A →+* B
  map_mem : ∀ {m : ℤ} {x : A}, x ∈ C.grade m → map x ∈ E.grade m
  map_δ : ∀ {m : ℤ} {x : A}, x ∈ C.grade m → map (C.δ x) = E.δ (map x)

namespace Endpoint

variable (f : Endpoint C E)

/-- The image of a Maurer–Cartan element under a morphism of cochain algebras. -/
def pull (V : Twisting C) : Twisting E where
  r := f.map V.r
  degree := f.map_mem V.degree
  mc := by
    simpa only [map_add, map_mul, map_zero, f.map_δ V.degree] using congrArg f.map V.mc

theorem map_D (W V : Twisting C) (hx : x ∈ C.grade m) :
    f.map (C.D W V m x) = E.D (f.pull W) (f.pull V) m (f.map x) := by
  simp only [Cochains.D_apply, pull, map_sub, map_add, map_zsmul, map_mul, f.map_δ hx]

end Endpoint

/-- The degree −1 additive prism, with the two raw identities of Lemma 8.1. -/
structure Prism (f g : Endpoint C E) where
  P : A →+ B
  P_mem : ∀ {m : ℤ} {x : A}, x ∈ C.grade m → P x ∈ E.grade (m - 1)
  anticomm : ∀ {m : ℤ} {x : A}, x ∈ C.grade m → E.δ (P x) + P (C.δ x) = 0
  P_mul : ∀ {m n : ℤ} {x y : A}, x ∈ C.grade m → y ∈ C.grade n →
    P (x * y) = P x * g.map y + koszul m • (f.map x * P y)

variable {f g : Endpoint C E}

namespace Prism

variable (H : Prism f g)

/-- The gauge from the time-one pullback to the time-zero pullback. -/
def U (V : Twisting C) : B := H.P V.r

theorem gauge_mem (V : Twisting C) : H.U V ∈ E.grade 0 := by
  simpa only [U, sub_self] using H.P_mem V.degree

theorem gauge_closed (V : Twisting C) : E.D (f.pull V) (g.pull V) 0 (H.U V) = 0 := by
  have h := H.anticomm V.degree
  rw [eq_neg_of_add_eq_zero_left V.mc, map_neg, H.P_mul V.degree V.degree] at h
  simp only [Cochains.D_apply, Endpoint.pull, U, eq_neg_of_add_eq_zero_left h,
    koszul_zero, koszul_one, neg_smul, one_smul]
  abel

/-- The mixed differential has target `f.pull W` and source `g.pull V`. -/
theorem twisted_prism (W V : Twisting C) (hx : x ∈ C.grade m) :
    E.D (f.pull W) (g.pull V) (m - 1) (H.P x) + H.P (C.D W V m x) =
      H.U W * g.map x - f.map x * H.U V := by
  simp only [Cochains.D_apply, Endpoint.pull, U, map_sub, map_add, map_zsmul,
    H.P_mul W.degree hx, H.P_mul hx V.degree, eq_neg_of_add_eq_zero_left (H.anticomm hx),
    koszul_one, koszul_sub_one, neg_smul, one_smul, smul_add, smul_smul, koszul_sq]
  abel

end Prism

/-- A specified degree-zero two-sided inverse. Closedness is a consequence. -/
structure Inverse (C : Cochains A) (u v : A) : Prop where
  degree : v ∈ C.grade 0
  left : v * u = 1
  right : u * v = 1

theorem Inverse.closed {W V : Twisting C} {u v : A} (hv : Inverse C u v)
    (hu : u ∈ C.grade 0) (hc : C.D W V 0 u = 0) : C.D V W 0 v = 0 := by
  have h := C.D_closed_mul W V W hu hc hv.degree
  rw [hv.right, C.D_one] at h
  calc
    C.D V W 0 v = (v * u) * C.D V W 0 v := by rw [hv.left, one_mul]
    _ = 0 := by rw [mul_assoc, ← h, mul_zero]

/-- Multiplication on the two sides of a morphism by the chosen gauges. -/
def conjugate (l r : A) : A →+ A where
  toFun x := l * x * r
  map_zero' := by simp
  map_add' x y := by simp only [mul_add, add_mul]

theorem conjugate_apply (l r x : A) : conjugate l r x = l * x * r := rfl

theorem Cochains.conjugate_mem (C : Cochains A) {l r : A}
    (hl : l ∈ C.grade 0) (hr : r ∈ C.grade 0) (hx : x ∈ C.grade m) :
    conjugate l r x ∈ C.grade m := by
  simpa only [conjugate_apply, zero_add, add_zero] using C.mul_mem (C.mul_mem hl hx) hr

/-- This applies in both directions since inverse gauges are closed. -/
theorem Cochains.D_conjugate (C : Cochains A) (W V W' V' : Twisting C) {l r : A}
    (hl : l ∈ C.grade 0) (hcl : C.D W W' 0 l = 0)
    (hr : r ∈ C.grade 0) (hcr : C.D V' V 0 r = 0) (hx : x ∈ C.grade m) :
    C.D W V m (conjugate l r x) = conjugate l r (C.D W' V' m x) := by
  have hlx : l * x ∈ C.grade m := by simpa only [zero_add] using C.mul_mem hl hx
  simpa only [conjugate_apply, add_zero, hcr, mul_zero, smul_zero, C.D_closed_mul W W' V' hl hcl hx]
    using C.D_mul W V' V hlx hr

theorem Inverse.conjugate_inverse {l l' r r' : A} (hl : Inverse C l l') (hr : Inverse C r r') :
    Function.LeftInverse (conjugate l r') (conjugate l' r) ∧
      Function.RightInverse (conjugate l r') (conjugate l' r) := by
  constructor
  · intro x
    rw [conjugate_apply, conjugate_apply, ← mul_assoc, ← mul_assoc, hl.right, one_mul,
      mul_assoc, hr.right, mul_one]
  · intro x
    rw [conjugate_apply, conjugate_apply, ← mul_assoc, ← mul_assoc, hl.left, one_mul,
      mul_assoc, hr.left, mul_one]

/-- Level `i` consists of maps lowering internal degree by at least `i`.
For coefficients in [a,b], the width is b − a. -/
structure Filtration (A : Type*) [Ring A] where
  width : ℕ
  level : ℕ → AddSubgroup A
  descending : Antitone level
  one_mem : (1 : A) ∈ level 0
  mul_mem : ∀ {i j : ℕ} {x y : A}, x ∈ level i → y ∈ level j → x * y ∈ level (i + j)
  cutoff : ∀ {x : A}, x ∈ level (width + 1) → x = 0

namespace Filtration

variable (F : Filtration A)

theorem pow_mem (hx : x ∈ F.level 1) (i : ℕ) : x ^ i ∈ F.level i := by
  induction i with
  | zero => simpa only [pow_zero] using F.one_mem
  | succ i ih =>
    rw [pow_succ]
    exact F.mul_mem ih hx

theorem pow_vanish (hx : x ∈ F.level 1) {i : ℕ} (hi : F.width < i) : x ^ i = 0 :=
  F.cutoff (F.descending (show F.width + 1 ≤ i from hi) (F.pow_mem hx i))

/-- The sum of the powers of `-(u - 1)` up to and including the width. -/
def geometricInverse (u : A) : A := ∑ i ∈ Finset.range (F.width + 1), (1 - u) ^ i

theorem inverse {u : A} (hu : u ∈ C.grade 0) (h : u - 1 ∈ F.level 1) :
    Inverse C u (F.geometricInverse u) := by
  have hlow : 1 - u ∈ F.level 1 := by simpa only [neg_sub] using (F.level 1).neg_mem h
  have hz := F.pow_vanish hlow (Nat.lt_succ_self F.width)
  constructor
  · exact (C.grade 0).sum_mem fun i _ => C.pow_mem_zero ((C.grade 0).sub_mem C.one_mem hu) i
  · simpa only [geometricInverse, sub_sub_cancel, hz, sub_zero] using
      geom_sum_mul_neg (1 - u) (F.width + 1)
  · simpa only [geometricInverse, sub_sub_cancel, hz, sub_zero] using
      mul_neg_geom_sum (1 - u) (F.width + 1)

end Filtration

namespace Prism

variable (H : Prism f g)

/-- If the gauge differs from the unit by an element of filtration level one, then the finite
geometric series is a two-sided inverse of the gauge, and this inverse is closed. For a pointed
homotopy the assumption holds by `Raw.gauge_positive`. -/
theorem gauge_inverse (W : Twisting C) (F : Filtration B) (h : H.U W - 1 ∈ F.level 1) :
    Inverse E (H.U W) (F.geometricInverse (H.U W)) ∧
      E.D (g.pull W) (f.pull W) 0 (F.geometricInverse (H.U W)) = 0 := by
  have hv := F.inverse (H.gauge_mem W) h
  exact ⟨hv, hv.closed (H.gauge_mem W) (H.gauge_closed W)⟩

/-- Left multiplication by the inverse gauge after the prism. -/
def K (v : B) : A →+ B where
  toFun x := v * H.P x
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

theorem K_mem {v : B} (hv : v ∈ E.grade 0) (hx : x ∈ C.grade m) :
    H.K v x ∈ E.grade (m - 1) := by
  change v * H.P x ∈ E.grade (m - 1)
  simpa only [zero_add] using E.mul_mem hv (H.P_mem hx)

/-- With endpoints `GF` and the identity, this is `DK + KD = id - C ∘ GF`. -/
theorem adjusted_homotopy (W V : Twisting C) {v : B} (hv : Inverse E (H.U W) v)
    (hx : x ∈ C.grade m) :
    E.D (g.pull W) (g.pull V) (m - 1) (H.K v x) + H.K v (C.D W V m x) =
      g.map x - v * f.map x * H.U V := by
  have hc := hv.closed (H.gauge_mem W) (H.gauge_closed W)
  change E.D _ _ _ (v * H.P x) + v * H.P (C.D W V m x) = _
  rw [E.D_closed_mul _ _ _ hv.degree hc (H.P_mem hx), ← mul_add, H.twisted_prism W V hx,
    mul_sub, ← mul_assoc, hv.left, one_mul, ← mul_assoc]

end Prism

end GlobalResolutions.TwistedPrism
