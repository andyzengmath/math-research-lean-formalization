import Rotation

/-!
# The scalar slope minimum in Proposition 3.1

The variables α and β are the slopes of the ordered generators D + α d and E + β e.
The slope numerator is unnormalized. Multiplication by 4/9 gives the coefficient for
twice the sectional curvature. The two collinear seams use the scalar profile only.
-/

namespace Hopf.Profile

open Std Lean.Grind

variable {R : Type} [Field R]

/-- The article polynomial in (3.5), in increasing degree. -/
def P (c : R) : R :=
  1935 + 5573*c + 7354*c^2 - 6326*c^3 - 16721*c^4 - 307*c^5 + 8712*c^6 + 100*c^7

/-- The reduced coefficient for the first label, in the normalization F = 2 sec. -/
def j (c : R) : R := P c / (216*(6-c))

/-- The three independent entries of the slope matrix, in the printed frame (3.8). -/
def q11 (c : R) : R := 3*(81-48*c-c^2) / (8*(3+c)*(3-c)^2)
def q12 (c : R) : R := 3*(15-7*c) / ((3-c)*(3+c)^2)
def q22 (c : R) : R := 24*(3-c) / (3+c)^3

/-- Mixed terms from (3.10). -/
def ell1 (c s : R) : R := s*(-23+9*c+3*c^2)/(3-c)
def ell2 (c s : R) : R := -s*(25-3*c+10*c^2)/(3+c)

/-- The coefficient of σ² at the plane of zero slope. -/
def t0 (c : R) : R := (2*c^5+78*c^4+4*c^3-136*c^2+10*c+84)/3

def detQ (c : R) : R := q11 c*q22 c - (q12 c)^2

/-- Quadratic form of Q and of its adjugate evaluated on the Codazzi column. -/
def slopeForm (c a b : R) : R := q11 c*a^2 + 2*q12 c*a*b + q22 c*b^2
def adjEll (c s : R) : R :=
  q22 c*(ell1 c s)^2 - 2*q12 c*ell1 c s*ell2 c s + q11 c*(ell2 c s)^2

/-- Unminimized curvature numerator of degree two in (σ, α, β). -/
def slopeNumerator (c s σ α β : R) : R :=
  slopeForm c α β + σ*(ell1 c s*α + ell2 c s*β) + σ^2*t0 c

private def adjPoly (c : R) : R :=
  let a := 3*(81-48*c-c^2)
  let b := 3*(15-7*c)
  let d := 24*(3-c)
  let u := -23+9*c+3*c^2
  let v := -(25-3*c+10*c^2)
  8*d*u^2 - 16*b*u*v + a*v^2

private theorem detPoly (c : R) :
    3*(81-48*c-c^2)*(24*(3-c)) - 8*(3*(15-7*c))^2 = 72*(1-c)*(6-c)*(3+c) := by
  grobner

private theorem coefficientPoly [IsCharP R 0] (c : R) :
    288*(6-c)*t0 c - (1+c)*adjPoly c = 3*P c := by
  unfold t0 adjPoly P
  grobner

/-- Clear the denominators of the two-by-two determinant before inserting its polynomials. -/
private theorem detScale [IsCharP R 0] (x y a b d : R) (hx : x ≠ 0) (hy : y ≠ 0) :
    (a/(8*y*x^2)*(d/y^3) - (b/(x*y^2))^2)*(8*x^2*y^4) = a*d - 8*b^2 := by
  simp only [Field.div_eq_mul_inv, Field.inv_mul, Field.inv_pow]
  have := Field.mul_inv_cancel hx
  have := Field.mul_inv_cancel hy
  grobner

private theorem adjScale [IsCharP R 0] (x y a b d s u v : R) (hx : x ≠ 0) (hy : y ≠ 0) :
    (d/y^3*(s*u/x)^2 - 2*(b/(x*y^2))*(s*u/x)*(s*v/y) + a/(8*y*x^2)*(s*v/y)^2) *
      (8*x^2*y^3) = s^2*(8*d*u^2 - 16*b*u*v + a*v^2) := by
  simp only [Field.div_eq_mul_inv, Field.inv_mul, Field.inv_pow]
  have := Field.mul_inv_cancel hx
  have := Field.mul_inv_cancel hy
  grobner

private theorem schurAlgebra [IsCharP R 0] (m z k h w a d t p : R)
    (hd : d ≠ 0) (hz : z ≠ 0) (hm : m ≠ 0)
    (det : d*m = 9*k*z) (adj : a*(8*m) = k*w*h) (co : 288*z*t-w*h=3*p) :
    t - a/(4*d) = p/(96*z) := by
  simp only [Field.div_eq_mul_inv, Field.inv_mul]
  have := Field.mul_inv_cancel hd
  have := Field.mul_inv_cancel hz
  have := Field.mul_inv_cancel hm
  grobner

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [LawfulOrderLT R] in
private theorem powPos {x : R} (h : 0 < x) (n : Nat) : 0 < x^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih h

private theorem divPos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a/b := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos ha (Field.IsOrdered.inv_pos_iff.mpr hb)

private theorem detTimes (c : R) (lo : -1 < c) (hi : c < 1) :
    detQ c*((3-c)^2*(3+c)^3) = 9*(1-c)*(6-c) := by
  have hx : 3-c ≠ 0 := by grind
  have hy : 3+c ≠ 0 := by grind
  have h := detScale (3-c) (3+c) (3*(81-48*c-c^2)) (3*(15-7*c)) (24*(3-c)) hx hy
  rw [detPoly] at h
  change detQ c*(8*(3-c)^2*(3+c)^4) = _ at h
  have cancel (t y v : R) (nz : y ≠ 0) (e : t*(8*y)=v*(8*y)) : t=v := by
    have := Field.mul_inv_cancel nz
    grobner
  apply cancel _ (3+c) _ hy
  calc
    _ = detQ c*(8*(3-c)^2*(3+c)^4) := by grobner
    _ = _ := h
    _ = _ := by grobner

theorem detQ_formula (c : R) (lo : -1 < c) (hi : c < 1) :
    detQ c = 9*(1-c)*(6-c) / ((3-c)^2*(3+c)^3) := by
  have hm := OrderedRing.mul_pos (powPos (show 0 < 3-c by grind) 2)
    (powPos (show 0 < 3+c by grind) 3)
  have := Field.mul_inv_cancel (Preorder.ne_of_gt hm)
  have := detTimes c lo hi
  rw [Field.div_eq_mul_inv]
  grobner

theorem detQ_pos (c : R) (lo : -1 < c) (hi : c < 1) : 0 < detQ c := by
  rw [detQ_formula c lo hi]
  exact divPos (OrderedRing.mul_pos (show 0 < 9*(1-c) by grind) (by grind))
    (OrderedRing.mul_pos (powPos (by grind) 2) (powPos (by grind) 3))

theorem q22_pos (c : R) (lo : -1 < c) (hi : c < 1) : 0 < q22 c :=
  divPos (by grind) (powPos (by grind) 3)

/-- The adjugate formula (3.11) for the actual unnormalized slope numerator. -/
theorem schurCoefficient (c s : R) (circle : c^2+s^2=1) (lo : -1<c) (hi : c<1) :
    t0 c - adjEll c s / (4*detQ c) = P c / (96*(6-c)) := by
  have hx : 3-c ≠ 0 := by grind
  have hy : 3+c ≠ 0 := by grind
  have hm := OrderedRing.mul_pos (powPos (show 0 < 3-c by grind) 2)
    (powPos (show 0 < 3+c by grind) 3)
  apply schurAlgebra ((3-c)^2*(3+c)^3) (6-c) (1-c) (adjPoly c) (1+c)
    (adjEll c s) (detQ c) (t0 c) (P c) (Preorder.ne_of_gt (detQ_pos c lo hi)) (by grind)
    (Preorder.ne_of_gt hm) (detTimes c lo hi) _ (coefficientPoly c)
  have h := adjScale (3-c) (3+c) (3*(81-48*c-c^2)) (3*(15-7*c)) (24*(3-c))
    s (-23+9*c+3*c^2) (-(25-3*c+10*c^2)) hx hy
  have negMul (a b : R) : -a*b = a*(-b) := by grobner
  rw [show (1-c)*(1+c) = s^2 by grobner]
  unfold adjEll ell1 ell2 q11 q12 q22
  rw [negMul s, show 8*((3-c)^2*(3+c)^3) = 8*(3-c)^2*(3+c)^3 by grobner]
  exact h

/-- Positive definiteness of the printed slope matrix on the open interval. -/
theorem slopeForm_pos (c a b : R) (lo : -1 < c) (hi : c < 1) (nonzero : a ≠ 0 ∨ b ≠ 0) :
    0 < slopeForm c a b := by
  have hd := q22_pos c lo hi
  by_cases ha : a = 0
  · have hb := nonzero.resolve_left (by intro h; exact h ha)
    subst a
    rw [show slopeForm c 0 b = q22 c*b^2 by unfold slopeForm; grobner]
    exact OrderedRing.mul_pos hd (OrderedRing.sq_pos hb)
  · have factor :
        q22 c*slopeForm c a b = (q12 c*a+q22 c*b)^2 + detQ c*a^2 := by
      unfold slopeForm detQ
      grobner
    have h₁ := OrderedRing.sq_nonneg (a := q12 c*a+q22 c*b)
    have h₂ := OrderedRing.mul_pos (detQ_pos c lo hi) (OrderedRing.sq_pos ha)
    have hprod : 0 < q22 c*slopeForm c a b := by rw [factor]; grind
    exact (OrderedRing.mul_pos_iff.mp hprod).elim (fun h ↦ h.2) (fun h ↦ by have := h.1; grind)

/-- The first coordinate of −σ Q⁻¹ ℓ / 2. -/
def alphaMin (c s σ : R) : R :=
  -σ*(q22 c*ell1 c s - q12 c*ell2 c s)/(2*detQ c)

/-- The second coordinate of −σ Q⁻¹ ℓ / 2. -/
def betaMin (c s σ : R) : R :=
  -σ*(q11 c*ell2 c s - q12 c*ell1 c s)/(2*detQ c)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem translate [IsCharP R 0] (a b d l k σ x y t m : R)
    (det : m = a*d-b^2) (hm : m ≠ 0) :
    let u := -σ*(d*l-b*k)/(2*m)
    let v := -σ*(a*k-b*l)/(2*m)
    a*x^2+2*b*x*y+d*y^2 + σ*(l*x+k*y) + σ^2*t =
      a*(x-u)^2+2*b*(x-u)*(y-v)+d*(y-v)^2 +
      σ^2*(t-(d*l^2-2*b*l*k+a*k^2)/(4*m)) := by
  dsimp only
  simp only [Field.div_eq_mul_inv, Field.inv_mul]
  have := Field.mul_inv_cancel hm
  grobner

/-- Exact completion of the square in the original two slopes, with σ still arbitrary. -/
theorem completedSquare (c s σ α β : R) (circle : c^2+s^2=1) (lo : -1<c) (hi : c<1) :
    slopeNumerator c s σ α β =
      slopeForm c (α-alphaMin c s σ) (β-betaMin c s σ) + σ^2*(P c/(96*(6-c))) := by
  rw [← schurCoefficient c s circle lo hi]
  exact translate (q11 c) (q12 c) (q22 c) (ell1 c s) (ell2 c s) σ α β (t0 c) (detQ c)
    rfl (Preorder.ne_of_gt (detQ_pos c lo hi))

/-- The factor 4/9 converts the numerator to F = 2 sec. -/
theorem scaledCompletedSquare (c s σ α β : R) (circle : c^2+s^2=1) (lo : -1<c) (hi : c<1) :
    (4/9)*slopeNumerator c s σ α β = (4/9)*slopeForm c (α-alphaMin c s σ) (β-betaMin c s σ)
      + σ^2*j c := by
  rw [completedSquare c s σ α β circle lo hi]
  unfold j
  simp only [Field.div_eq_mul_inv, Field.inv_mul]
  grobner

/-- Attainment and the lower bound for all slopes, for each fixed σ. -/
theorem slopeMinimum (c s σ : R) (circle : c^2+s^2=1) (lo : -1<c) (hi : c<1) :
    (4/9)*slopeNumerator c s σ (alphaMin c s σ) (betaMin c s σ) = σ^2*j c ∧
    ∀ α β : R, σ^2*j c ≤ (4/9)*slopeNumerator c s σ α β := by
  constructor
  · rw [scaledCompletedSquare c s σ _ _ circle lo hi]
    unfold slopeForm
    grobner
  · intro α β
    rw [scaledCompletedSquare c s σ _ _ circle lo hi]
    have nn (x y : R) : 0 ≤ slopeForm c x y := by
      by_cases h : x ≠ 0 ∨ y ≠ 0
      · exact Std.le_of_lt (slopeForm_pos c x y lo hi h)
      · have hx : x=0 := by grind
        have hy : y=0 := by grind
        rw [hx, hy, show slopeForm c 0 0 = 0 by unfold slopeForm; grobner]
        grind
    have := nn (α-alphaMin c s σ) (β-betaMin c s σ)
    grind

/-- Relation to the certified Bernstein bound for the old single-channel normalization. -/
theorem j_eq_twice_corrected (c s : R) (circle : c^2+s^2=1) :
    j c = 2*(Rotation.profile c - Rotation.response c s) := by
  have deriv : (Rotation.potential4 (⟨c,-s,-c⟩ : Rotation.Jet R)).d2 =
      -16*c^4 + 40*c^2 + 11*c - 14 := by
    simp only [Rotation.potential4, Rotation.jet_mul, Rotation.jet_num, Rotation.jet_sub]
    grobner
  have hz : 6-c ≠ 0 := by
    intro h
    have : c=6 := by grind
    rw [this] at circle
    have := OrderedRing.sq_nonneg (a := s)
    grind
  have hc := Field.mul_inv_cancel hz
  unfold Rotation.response
  rw [deriv]
  change P c/(216*(6-c)) =
    2*((100*c^7+8712*c^6+2765*c^5-35153*c^4-14006*c^3+51322*c^2+20933*c-14193) /
      (432*(6-c)) - ((16/9)/4)*(-16*c^4+40*c^2+11*c-14))
  unfold P
  simp only [Field.div_eq_mul_inv, Field.inv_mul]
  grobner

/-- Proposition 3.1's lower bound, including both seams. -/
theorem j_lower (c s : R) (circle : c^2+s^2=1) (lo : -1 ≤ c) (hi : c ≤ 1) : 8/63 ≤ j c := by
  rw [j_eq_twice_corrected c s circle]
  have := Rotation.correctedProfile c s circle lo hi
  grind

/-- The two values of the extended rational profile, evaluated without inverting det Q. -/
theorem seamValues : j (1 : R) = 8/27 ∧ j (-1 : R) = 40/27 := by
  unfold j P
  constructor <;> grobner

end Hopf.Profile
