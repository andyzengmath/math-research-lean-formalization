import Std

/-!
# Coefficient and comparison lemmas for the rational rotation family

Run this file with Lean 4.37.1. The final theorem requires the two
geometric estimates spelled out by Rotation.Bounds. The accompanying
proof derives them from the metric by smooth differential geometry.
-/

namespace Rotation

open Std Lean.Grind

variable {R : Type} [Field R]

/-- Upper triangle of a symmetric two-by-two matrix. -/
structure Sym2 (R : Type) where
  a : R
  b : R
  d : R

private def Sym2.scale (s : R) (m : Sym2 R) : Sym2 R :=
  ⟨s*m.a, s*m.b, s*m.d⟩

private def Sym2.det (m : Sym2 R) : R := m.a*m.d - m.b^2

/-- The quadratic form of the adjugate, evaluated at the column (x,y). -/
private def Sym2.adjQuad (m : Sym2 R) (x y : R) : R :=
  m.d*x^2 - 2*m.b*x*y + m.a*y^2

private def delta (c : R) : R := 9-c^2

/-- The even block in (18), before multiplication by 3/(64 Δ³). -/
private def raw (c : R) : Sym2 R :=
  let z := c^2
  let a0 := 227*z^2 + 2466*z + 891
  let a1 := -c*(z^2 + 822*z + 6345)
  let a2 := 13*z^2 + 4158*z + 2997
  let a3 := c*(z^2 - 1290*z - 2295)
  let a4 := 3*(z^2 + 1014*z + 4617)
  let a5 := c*(z-201)*(z+63)
  ⟨a0+a3, a1+a2, a4+a5⟩

private def evenMatrix (c : R) : Sym2 R :=
  (raw c).scale (3 / (64*(delta c)^3))

private def u (c : R) : R := 7*c^3 - 51*c^2 + 30*c - 6
private def v (c : R) : R := 13*c^3 - 15*c^2 + 38*c - 144
private def gaussNum (c : R) : R := c*(c^4 - 9*c^3 + 2*c^2 + 52*c + 38)

private def profileNum (c : R) : R :=
  100*c^7 + 8712*c^6 + 2765*c^5 - 35153*c^4 - 14006*c^3 +
    51322*c^2 + 20933*c - 14193

def profile (c : R) : R := profileNum c / (432*(6-c))

/-- Equation (19), including the scaling of the column and the reversal norm. -/
def reduced (c : R) : R :=
  let m := evenMatrix c
  let r₁ := u c / (16*delta c)
  let r₂ := v c / (16*delta c)
  ((16/9)/2) * (gaussNum c/6 - 2*(1-c^2)*(m.adjQuad r₁ r₂ / m.det))

private theorem scale_det (s : R) (m : Sym2 R) :
    (m.scale s).det = s^2*m.det := by
  simp only [Sym2.scale, Sym2.det]
  grobner

private theorem scale_adj (s : R) (m : Sym2 R) (x y t : R) :
    (m.scale s).adjQuad (x/t) (y/t) = s*(m.adjQuad x y)*(t⁻¹)^2 := by
  simp only [Sym2.scale, Sym2.adjQuad, Field.div_eq_mul_inv]
  grobner

private theorem rawDet (c : R) :
    (raw c).det = 256*(6-c)*(1-c)*(3-c)^4*(3+c)^3 := by
  simp only [raw, Sym2.det]
  grobner

/-- A division-free polynomial certificate for the last cancellation. -/
private theorem polynomial (c : R) :
    64*(6-c)*(gaussNum c*(raw c).det -
      (1-c^2)*delta c*((raw c).adjQuad (u c) (v c))) = profileNum c*(raw c).det := by
  simp only [gaussNum, raw, Sym2.det, Sym2.adjQuad, delta, u, v, profileNum]
  grobner

/-- Clear the matrix and column scales, then use the polynomial certificate. -/
private theorem assemble [IsCharP R 0] (d t z w g p s : R)
    (hd : d ≠ 0) (ht : t ≠ 0) (hz : z ≠ 0)
    (h : 64*t*(g*z - s*d*w) = p*z) :
    ((16/9)/2)*(g/6 - 2*s*((3/(64*d^3)*w*((16*d)⁻¹)^2) / ((3/(64*d^3))^2*z))) =
      p/(432*t) := by
  simp only [Field.div_eq_mul_inv, Field.inv_mul, Field.inv_inv, Field.inv_pow]
  have := Field.mul_inv_cancel hd
  have := Field.mul_inv_cancel ht
  have := Field.mul_inv_cancel hz
  grobner

private theorem mulNZ {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 := by
  intro h
  exact (Field.of_mul_eq_zero h).elim hx hy

private theorem powNZ {x : R} (hx : x ≠ 0) (n : Nat) : x^n ≠ 0 :=
  fun h => hx (Field.of_pow_eq_zero _ _ h)

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem deltaNZ (c : R) (lo : -1 < c) (hi : c < 1) : delta c ≠ 0 := by
  have h : delta c = (3-c)*(3+c) := by
    unfold delta
    grobner
  rw [h]
  exact mulNZ (by grind) (by grind)

private theorem rawDetNZ (c : R) (lo : -1 < c) (hi : c < 1) : (raw c).det ≠ 0 := by
  rw [rawDet]
  exact mulNZ (mulNZ (mulNZ (mulNZ (by grind) (by grind)) (by grind))
    (powNZ (by grind) 4)) (powNZ (by grind) 3)

/-- Nonvanishing of each denominator used by the even matrix, column and profile. -/
theorem evenDenominators (c : R) (lo : -1 < c) (hi : c < 1) :
    64*(delta c)^3 ≠ 0 ∧ 16*delta c ≠ 0 ∧ (evenMatrix c).det ≠ 0 ∧ 432*(6-c) ≠ 0 ∧
      (9 : R) ≠ 0 ∧ (2 : R) ≠ 0 ∧ (6 : R) ≠ 0 := by
  have hd := deltaNZ c lo hi
  have hscale : 64*(delta c)^3 ≠ 0 := mulNZ (by grind) (powNZ hd 3)
  refine ⟨hscale, mulNZ (by grind) hd, ?_, mulNZ (by grind) (by grind),
    by grind, by grind, by grind⟩
  rw [evenMatrix, scale_det, Field.div_eq_mul_inv]
  exact mulNZ (powNZ (mulNZ (by grind) (fun h => hscale (Field.inv_eq_zero_iff.mp h))) 2)
    (rawDetNZ c lo hi)

theorem evenProfile (c : R) (lo : -1 < c) (hi : c < 1) : reduced c = profile c := by
  simp only [reduced, evenMatrix, profile, scale_det, scale_adj]
  exact assemble (delta c) (6-c) (raw c).det ((raw c).adjQuad (u c) (v c))
    (gaussNum c) (profileNum c) (1-c^2) (deltaNZ c lo hi) (by grind)
    (rawDetNZ c lo hi) (polynomial c)

end Rotation

/-!
# Polynomial jets of the explicit correction

The triples carry ordinary zeroth, first and second derivatives in d = v - u.
The two targets in 'tiltAndDensity' are polynomial identities on the entire
unit circle. Scaling the shape W by 4 and the rotation shape by 2 avoids
division. No inverse at a collinear pair enters either equality.
-/

open Std Lean.Grind
namespace Rotation

variable {R : Type} [CommRing R]

structure Jet (R : Type) where
  v : R
  d : R
  d2 : R

def constant (a : R) : Jet R := ⟨a, 0, 0⟩

instance {n : Nat} : OfNat (Jet R) n where
  ofNat := constant (OfNat.ofNat n)

instance : Add (Jet R) where
  add a b := ⟨a.v + b.v, a.d + b.d, a.d2 + b.d2⟩

instance : Neg (Jet R) where
  neg a := ⟨-a.v, -a.d, -a.d2⟩

instance : Sub (Jet R) where
  sub a b := ⟨a.v-b.v, a.d-b.d, a.d2-b.d2⟩

instance : Mul (Jet R) where
  mul a b := ⟨a.v*b.v, a.d*b.v + a.v*b.d, a.d2*b.v + 2*a.d*b.d + a.v*b.d2⟩

theorem jet_sub (a b : Jet R) :
    a - b = (⟨a.v-b.v, a.d-b.d, a.d2-b.d2⟩ : Jet R) := rfl

theorem jet_neg (a : Jet R) :
    -a = (⟨-a.v, -a.d, -a.d2⟩ : Jet R) := rfl

theorem jet_add (a b : Jet R) :
    a + b = (⟨a.v+b.v, a.d+b.d, a.d2+b.d2⟩ : Jet R) := rfl

theorem jet_mul (a b : Jet R) :
    a*b = (⟨a.v*b.v, a.d*b.v + a.v*b.d, a.d2*b.v + 2*a.d*b.d + a.v*b.d2⟩ : Jet R) := rfl

theorem jet_num (n : Nat) :
    (OfNat.ofNat n : Jet R) = (⟨OfNat.ofNat n, 0, 0⟩ : Jet R) := rfl

/-- The two normal components in each of the uu, uv and vv slots. -/
structure Shape (R : Type) where
  xs : Jet R
  xt : Jet R
  ys : Jet R
  yt : Jet R
  zs : Jet R
  zt : Jet R

/-- Four times W. -/
def fourW (C S : Jet R) : Shape R where
  xs := S*(-4+5*C)
  xt := S*(4+4*C)
  ys := S*(4-4*C)
  yt := -2*S*C
  zs := 4*S*C
  zt := 0

/-- Twice the first channel's rotation shape, for the tensor √2 H in (20). -/
def twoH (C : Jet R) : Shape R :=
  let xs := 2*(1-2*C-3*C*C)
  let xt := 2*(3*C+2*C*C)
  let ys := C*(6+5*C)
  ⟨xs, xt, ys, -ys, -xt, -xs⟩

/-- x and y are the two components of a tilt. Their nonzero derivatives are
p = ∂u x and q = ∂v y, with ∂uu x = -x and ∂vv y = -y. This is
∂vv(f·X) + ∂uu(f·Z) - 2∂uv(f·Y). -/
def lin (x p y q : R) (a : Shape R) : R :=
  x*a.xs.d2 + y*a.xt.d2 + 2*q*a.xt.d - y*a.xt.v
  + x*a.zs.d2 + y*a.zt.d2 - 2*p*a.zs.d - x*a.zs.v
  + 2*(x*a.ys.d2 + y*a.yt.d2 - p*a.ys.d + q*a.yt.d)

/-- ∂u(f·Z) - ∂v(f·Y). -/
def flux (x p y q : R) (a : Shape R) : R :=
  p*a.zs.v - x*a.zs.d - y*a.zt.d - x*a.ys.d - q*a.yt.v - y*a.yt.d

def vv (x y : R) (a : Shape R) : R := x*a.zs.v + y*a.zt.v

theorem tiltAndDensity (c s x p : R) (circle : c^2 + s^2 = 1) :
    let C : Jet R := ⟨c, -s, -c⟩
    let S : Jet R := ⟨s, c, -s⟩
    let y := c*x + s*p
    let q := -s*x + c*p
    let w := fourW C S
    let h := twoH C
    lin x p y q w = 4 * flux x p y q h ∧ flux x p y q w = vv x y h := by
  simp only [fourW, twoH, lin, flux, vv, jet_add, jet_neg, jet_sub, jet_mul, jet_num]
  constructor <;> grobner

/-- For z = -cos v, t = sin v, add the curvature response of -z^2 du^2
to the cubic rotation term. -/
theorem cubic (z t : R) (circle : z^2 + t^2 = 1) :
    let Z : Jet R := ⟨z, t, -z⟩
    4*z^2 - (-(Z*Z)).d2 = 2 := by
  simp only [jet_mul, jet_neg]
  grobner

end Rotation

namespace Rotation

open Std Lean.Grind
variable {R : Type} [Field R]

/-- Four times the new scalar potential. -/
def potential4 (C : Jet R) : Jet R := C*C*C*C - 7*C*C - 11*C

def response (c s : R) : R :=
  ((16/9)/4) * (potential4 (⟨c, -s, -c⟩ : Jet R)).d2

private def numerator (c : R) : R :=
  profileNum c - 192*(6-c)*(-16*c^4 + 40*c^2 + 11*c - 14)

private theorem potentialDerivative (c s : R) (circle : c^2 + s^2 = 1) :
    (potential4 (⟨c, -s, -c⟩ : Jet R)).d2 = -16*c^4 + 40*c^2 + 11*c - 14 := by
  simp only [potential4, jet_mul, jet_num, jet_sub]
  grobner

/-- Bernstein expansions on the two half-intervals, with binomials absorbed. -/
private def positiveSide (x y : R) : R :=
  1743*y^7 + 17774*(x*y^6) + 77395*(x^2*y^5) + 175044*(x^3*y^4) +
    203980*(x^4*y^3) + 105312*(x^5*y^2) + 15040*(x^6*y) + 128*x^7

private def negativeSide (x y : R) : R :=
  1743*y^7 + 6628*(x*y^6) + 10519*(x^2*y^5) + 20506*(x^3*y^4) +
    31668*(x^4*y^3) + 14648*(x^5*y^2) + 2048*x^7

private theorem expansion (x : R) :
    numerator x = 192 + positiveSide x (1-x) ∧
    numerator (-x) = 192 + negativeSide x (1-x) := by
  simp only [numerator, profileNum, positiveSide, negativeSide]
  constructor <;> grobner

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem powNN {x : R} (h : 0 ≤ x) (n : Nat) : 0 ≤ x^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_le_one
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih h

private theorem sidesNN (x y : R) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ positiveSide x y ∧ 0 ≤ negativeSide x y := by
  have h₀ := powNN hy 7
  have h₁ := OrderedRing.mul_nonneg hx (powNN hy 6)
  have h₂ := OrderedRing.mul_nonneg (powNN hx 2) (powNN hy 5)
  have h₃ := OrderedRing.mul_nonneg (powNN hx 3) (powNN hy 4)
  have h₄ := OrderedRing.mul_nonneg (powNN hx 4) (powNN hy 3)
  have h₅ := OrderedRing.mul_nonneg (powNN hx 5) (powNN hy 2)
  have h₆ := OrderedRing.mul_nonneg (powNN hx 6) hy
  have h₇ := powNN hx 7
  unfold positiveSide negativeSide
  grind

private theorem numeratorBound (c : R) (lo : -1 ≤ c) (hi : c ≤ 1) :
    192 ≤ numerator c := by
  by_cases h : 0 ≤ c
  · have a := (expansion c).1
    have b := (sidesNN c (1-c) h (by grind)).1
    grind
  · have a := (expansion (-c)).2
    rw [show - -c = c by grobner] at a
    have b := (sidesNN (-c) (1- -c) (by grind) (by grind)).2
    grind

theorem correctedProfile (c s : R) (circle : c^2 + s^2 = 1)
    (lo : -1 ≤ c) (hi : c ≤ 1) :
    4/63 ≤ profile c - response c s := by
  have den : 0 < 432*(6-c) := by grind
  have red : profile c - response c s = numerator c / (432*(6-c)) := by
    unfold profile response numerator
    rw [potentialDerivative c s circle]
    simp only [Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel (Preorder.ne_of_gt den)
    grobner
  rw [red, Field.div_eq_mul_inv (numerator c), Field.IsOrdered.le_mul_inv_iff_mul_le _ _ den]
  have h := numeratorBound c lo hi
  grind

theorem correctedReduction (c s : R) (circle : c^2 + s^2 = 1)
    (lo : -1 < c) (hi : c < 1) :
    4/63 ≤ reduced c - response c s := by
  rw [evenProfile c lo hi]
  exact correctedProfile c s circle (Std.le_of_lt lo) (Std.le_of_lt hi)

end Rotation

namespace Rotation

open Std Lean.Grind
variable {R : Type} [Field R]

private def squareConstant (t h l n zh bw ySq qvv : R) : R :=
  let a := 16*t^2*zh + 64*t^3*ySq
  let gaussT := (h - a + 16*n) / 2
  let gaussCross := l - 8*t^2*bw
  let secondTensor := -8*(n + t^3*qvv)
  gaussT + gaussCross + secondTensor - (h - a + l) + h/2

private theorem squareConstant_eq [IsCharP R 0] (t h l n zh bw ySq qvv : R)
    (balance : bw = zh) (gain : 4*ySq - qvv = 2) :
    squareConstant t h l n zh bw ySq qvv = 16*t^3 := by
  simp only [squareConstant]
  grobner

/-- Nine times the part through degree three of the coefficient of r²
after changing the transverse variable to w + r p₀. h and l stand for
9 p₀ᵀ H p₀ and 9 p₀ᵀ L(t² W). n is the second v derivative of |f|².
The terms linear in these placeholders cancel identically. -/
def shifted (t c s x p h l n : R) : R :=
  let C : Jet R := ⟨c, -s, -c⟩
  let S : Jet R := ⟨s, c, -s⟩
  let y := c*x + s*p
  let q := -s*x + c*p
  let Y : Jet R := ⟨y, q, -y⟩
  squareConstant t h l n (vv x y (twoH C)) (flux x p y q (fourW C S)) (y^2) (-(Y*Y)).d2

theorem angularLift [IsCharP R 0] (t c s x p h l n : R)
    (phase : c^2 + s^2 = 1) (longitude : x^2 + p^2 = 1) :
    shifted t c s x p h l n = 16*t^3 := by
  have tilt := (tiltAndDensity c s x p phase).2
  have unit : (c*x + s*p)^2 + (-s*x + c*p)^2 = 1 := by grobner
  have sign := cubic _ _ unit
  exact squareConstant_eq t h l n _ _ _ _ tilt sign

/-- Completion of both squares. The variables u and v here are sizes
of the regular and rescaled tilt components of the translated displacement. -/
private theorem squares (a m t r u v : R) :
    2*a*((a-m*t)*(u^2+v^2) - m*t^2*r*(u+v) + r^2*(16*t^3-m*t^4)) =
      (a*u-m*t^2*r)^2 + (a*v-m*t^2*r)^2 +
      a*(a-2*m*t)*(u^2+v^2) + 2*(16*a-(a*m+m^2)*t)*t^3*r^2 := by
  grobner

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The two channels with the tensor scaling used by the rational path.
The scalar formula is the continuous extension, valid on the two seams. -/
theorem combinedProfile (c s a b : R) (circle : c^2 + s^2 = 1)
    (lo : -1 ≤ c) (hi : c ≤ 1) :
    8/63 * (a^2 + b^2) ≤
      2*(a^2 * (profile c - response c s) + b^2 * (profile (-c) - response (-c) (-s))) := by
  have left := correctedProfile c s circle lo hi
  have right := correctedProfile (-c) (-s) (by grobner) (by grind) (by grind)
  have aa := OrderedRing.mul_le_mul_of_nonneg_left left (OrderedRing.sq_nonneg (a:=a))
  have bb := OrderedRing.mul_le_mul_of_nonneg_left right (OrderedRing.sq_nonneg (a:=b))
  grind

/-- Quantitative lower estimate in the inner region. -/
def nearBound (a m t u v c s x p h l n : R) : R :=
  let r := t^15
  (a-m*t)*(u^2+v^2) - m*t^2*r*(u+v) + r^2*(shifted t c s x p h l n - m*t^4)

omit [LawfulOrderLT R] in
private theorem powPos {t : R} (ht : 0 < t) (n : Nat) : 0 < t^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih ht

theorem nearPositive (a m t u v c s x p h l n : R)
    (ha : 0 < a) (ht : 0 < t) (h₁ : 2*m*t < a) (h₂ : (a*m + m^2)*t < 16*a)
    (phase : c^2+s^2=1) (longitude : x^2+p^2=1) :
    0 < nearBound a m t u v c s x p h l n := by
  have hsum : 0 ≤ u^2+v^2 := by
    have := OrderedRing.sq_nonneg (a:=u)
    have := OrderedRing.sq_nonneg (a:=v)
    grind
  have hreg := OrderedRing.mul_nonneg
    (Std.le_of_lt (OrderedRing.mul_pos ha (show 0 < a-2*m*t by grind))) hsum
  have htail := OrderedRing.mul_pos (OrderedRing.mul_pos
    (show 0 < 2*(16*a-(a*m+m^2)*t) by grind) (powPos ht 3)) (powPos (powPos ht 15) 2)
  have hu := OrderedRing.sq_nonneg (a:=a*u-m*t^2*t^15)
  have hv := OrderedRing.sq_nonneg (a:=a*v-m*t^2*t^15)
  have product : 0 < 2*a*nearBound a m t u v c s x p h l n := by
    dsimp only [nearBound]
    rw [angularLift t c s x p h l n phase longitude, squares]
    grind
  exact (OrderedRing.mul_pos_iff.mp product).elim (fun pair => pair.2)
    (fun pair => by have neg := pair.1; grind)

theorem farPositive (a m t d : R) (ha : 0 < a) (ht : 0 < t)
    (h₁ : 2*m*t < a) (outside : t^5 ≤ d) : 0 < a*t^4*d^2 - m*t^15 := by
  have hs := OrderedRing.mul_nonneg (show 0 ≤ d+t^5 by have := powPos ht 5; grind)
    (show 0 ≤ d-t^5 by grind)
  have diff := OrderedRing.mul_nonneg (Std.le_of_lt (OrderedRing.mul_pos ha (powPos ht 4))) hs
  have margin := OrderedRing.mul_pos (show 0 < a-m*t by grind) (powPos ht 14)
  have split : a*t^4*d^2-m*t^15 =
      a*t^4*((d+t^5)*(d-t^5)) + (a-m*t)*t^14 := by grobner
  rw [split]
  grind

/-- Analytic inputs for a scalar F, scaled by 9. The outer estimate is
a coercive bound before perturbation and a perturbation of size t^15.
The inner estimate is the result of a uniform Taylor estimate. -/
def Bounds (a m t d F : R) : Prop :=
  (t^5 ≤ d → a*t^4*d^2 - m*t^15 ≤ F) ∧
  (d < t^5 → ∃ u v c s x p h l n : R, c^2+s^2=1 ∧ x^2+p^2=1 ∧
    nearBound a m t u v c s x p h l n ≤ F)

theorem uniformFromBounds {X : Type} (F : R → X → R) (dist : X → R) (a m t : R)
    (ha : 0 < a) (ht : 0 < t) (h₁ : 2*m*t < a) (h₂ : (a*m + m^2)*t < 16*a)
    (bounds : ∀ z : X, Bounds a m t (dist z) (F t z)) :
    ∀ z : X, 0 < F t z := by
  intro z
  obtain ⟨far, near⟩ := bounds z
  by_cases outer : t^5 ≤ dist z
  · exact Std.lt_of_lt_of_le (farPositive a m t (dist z) ha ht h₁ outer) (far outer)
  · obtain ⟨u,v,c,s,x,p,h,l,n,phase,longitude,lower⟩ := near (by grind)
    exact Std.lt_of_lt_of_le
      (nearPositive a m t u v c s x p h l n ha ht h₁ h₂ phase longitude) lower

/-- The single positive interval follows uniformly over X, conditional on
the two analytic bounds over that same X with fixed constants. -/
theorem sufficientlySmallFromBounds {X : Type} (F : R → X → R) (dist : X → R)
    (a m η : R) (ha : 0 < a) (hm : 0 < m) (hη : 0 < η)
    (input : ∀ t : R, 0 < t → t < η → ∀ z : X, Bounds a m t (dist z) (F t z)) :
    ∃ ε : R, 0 < ε ∧ ∀ t : R, 0 < t → t < ε → ∀ z : X, 0 < F t z := by
  let b := 2*m + (a*m + m^2)
  have coeff : 0 < a*m + m^2 := by
    have := OrderedRing.mul_pos ha hm
    have := OrderedRing.sq_nonneg (a := m)
    grind
  have hb : 0 < b := by unfold b; grind
  have limit := OrderedRing.mul_pos ha (Field.IsOrdered.inv_pos_iff.mpr hb)
  have interval : ∃ ε : R, 0 < ε ∧ ε ≤ η ∧ ε ≤ a*b⁻¹ := by
    by_cases h : η ≤ a*b⁻¹
    · exact ⟨η, hη, by grind, h⟩
    · exact ⟨a*b⁻¹, limit, by grind, by grind⟩
  obtain ⟨ε, positive, leη, leb⟩ := interval
  refine ⟨ε, positive, ?_⟩
  intro t ht small
  have constraint := (Field.IsOrdered.lt_mul_inv_iff_mul_lt t a hb).mp
    (Std.lt_of_lt_of_le small leb)
  have combine : t*b = 2*m*t + (a*m + m^2)*t := by unfold b; grobner
  rw [combine] at constraint
  have h₁ := OrderedRing.mul_pos (show 0 < 2*m by grind) ht
  have h₂ := OrderedRing.mul_pos coeff ht
  exact uniformFromBounds F dist a m t ha ht (by grind) (by grind)
    (input t ht (Std.lt_of_lt_of_le small leη))

end Rotation

#check @Rotation.evenDenominators
#print axioms Rotation.evenDenominators
#check @Rotation.evenProfile
#print axioms Rotation.evenProfile
#check @Rotation.tiltAndDensity
#print axioms Rotation.tiltAndDensity
#check @Rotation.cubic
#print axioms Rotation.cubic
#check @Rotation.correctedReduction
#print axioms Rotation.correctedReduction
#check @Rotation.correctedProfile
#print axioms Rotation.correctedProfile
#check @Rotation.combinedProfile
#print axioms Rotation.combinedProfile
#check @Rotation.angularLift
#print axioms Rotation.angularLift
#check @Rotation.uniformFromBounds
#print axioms Rotation.uniformFromBounds
#check @Rotation.sufficientlySmallFromBounds
#print axioms Rotation.sufficientlySmallFromBounds
