import Hopf.Cancellation
import Hopf.Analysis

/-!
# Real angle derivatives for the two rotation fields

The variables are arbitrary real lifts of the longitudes. Each component of a shape depends
on their difference. Its jet stores ordinary first and second derivatives in that difference.
-/

namespace Hopf

open Rotation

noncomputable section

/-- The angular specialization of the phase in the cancellation module. -/
def angles (u v : ℝ) : Phase ℝ where
  c := Real.cos (v - u)
  s := Real.sin (v - u)
  x := -Real.cos u
  p := Real.sin u
  circle := Real.cos_sq_add_sin_sq _
  longitude := by simp

/-- The rotation about the second basis vector or about the negative first basis vector. -/
inductive AngleRotation where
  | first
  | second

namespace AngleRotation

/-- The two components of a rotation at longitudes `u,v` are `value u,value v`. -/
def value : AngleRotation → ℝ → ℝ
  | first, t => -Real.cos t
  | second, t => -Real.sin t

/-- First derivative of a component with respect to its own longitude. -/
def slope : AngleRotation → ℝ → ℝ
  | first, t => Real.sin t
  | second, t => -Real.cos t

theorem hasDerivAt_value (i : AngleRotation) (t : ℝ) : HasDerivAt i.value (i.slope t) t := by
  cases i with
  | first =>
    change HasDerivAt (-Real.cos) (Real.sin t) t
    simpa only [neg_neg] using (Real.hasDerivAt_cos t).neg
  | second => exact (Real.hasDerivAt_sin t).neg

theorem hasDerivAt_slope (i : AngleRotation) (t : ℝ) : HasDerivAt i.slope (-i.value t) t := by
  cases i with
  | first =>
    change HasDerivAt Real.sin (- -Real.cos t) t
    simpa only [neg_neg] using Real.hasDerivAt_sin t
  | second =>
    change HasDerivAt (-Real.cos) (- -Real.sin t) t
    exact (Real.hasDerivAt_cos t).neg

/-- Angle addition transports the value and the actual derivative for each rotation. -/
theorem transport (i : AngleRotation) (u v : ℝ) :
    i.value v = (angles u v).c * i.value u + (angles u v).s * deriv i.value u ∧
    deriv i.value v = -(angles u v).s * i.value u + (angles u v).c * deriv i.value u := by
  rw [(i.hasDerivAt_value u).deriv, (i.hasDerivAt_value v).deriv]
  have hc := Real.cos_add (v - u) u
  have hs := Real.sin_add (v - u) u
  rw [sub_add_cancel] at hc hs
  cases i <;> constructor <;> simp only [angles, value, slope] <;> linarith

end AngleRotation

/-- Both derivative fields of a jet family are genuine one-variable derivatives. -/
structure RealizesAngleJet (j : ℝ → Jet ℝ) : Prop where
  first : ∀ t, HasDerivAt (fun x ↦ (j x).v) (j t).d t
  second : ∀ t, HasDerivAt (fun x ↦ (j x).d) (j t).d2 t

namespace RealizesAngleJet

variable {a b : ℝ → Jet ℝ}

theorem constant (r : ℝ) : RealizesAngleJet (fun _ ↦ Rotation.constant r) :=
  ⟨fun t ↦ hasDerivAt_const t r, fun t ↦ hasDerivAt_const t 0⟩

theorem num (n : ℕ) : RealizesAngleJet (fun _ ↦ (OfNat.ofNat n : Jet ℝ)) :=
  constant (OfNat.ofNat n)

theorem add (ha : RealizesAngleJet a) (hb : RealizesAngleJet b) :
    RealizesAngleJet (fun t ↦ a t + b t) :=
  ⟨fun t ↦ (ha.first t).add (hb.first t), fun t ↦ (ha.second t).add (hb.second t)⟩

theorem neg (ha : RealizesAngleJet a) : RealizesAngleJet (fun t ↦ -a t) :=
  ⟨fun t ↦ (ha.first t).neg, fun t ↦ (ha.second t).neg⟩

theorem sub (ha : RealizesAngleJet a) (hb : RealizesAngleJet b) :
    RealizesAngleJet (fun t ↦ a t - b t) :=
  ⟨fun t ↦ (ha.first t).sub (hb.first t), fun t ↦ (ha.second t).sub (hb.second t)⟩

/-- The ordinary second derivative of a product contains two first-derivative cross terms. -/
theorem mul (ha : RealizesAngleJet a) (hb : RealizesAngleJet b) :
    RealizesAngleJet (fun t ↦ a t * b t) := by
  refine ⟨fun t ↦ (ha.first t).mul (hb.first t), fun t ↦ ?_⟩
  have h := ((ha.second t).mul (hb.first t)).add ((ha.first t).mul (hb.second t))
  convert h using 1
  simp only [jet_mul]
  ring

end RealizesAngleJet

/-- The cosine jet in the variable `v - u`. -/
def angleCos (t : ℝ) : Jet ℝ := ⟨Real.cos t, -Real.sin t, -Real.cos t⟩

/-- The sine jet in the variable `v - u`. -/
def angleSin (t : ℝ) : Jet ℝ := ⟨Real.sin t, Real.cos t, -Real.sin t⟩

theorem angleCos_realizes : RealizesAngleJet angleCos :=
  ⟨Real.hasDerivAt_cos, fun t ↦ (Real.hasDerivAt_sin t).neg⟩

theorem angleSin_realizes : RealizesAngleJet angleSin :=
  ⟨Real.hasDerivAt_sin, Real.hasDerivAt_cos⟩

/-- Partial differentiation in the first longitude. -/
def angleDu (g : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ := deriv (fun w ↦ g w v) u

/-- Partial differentiation in the second longitude. -/
def angleDv (g : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ := deriv (g u) v

/-- Pair a rotation field with one column whose entries depend on the angle difference. -/
def anglePair (i : AngleRotation) (a b : ℝ → Jet ℝ) (u v : ℝ) : ℝ :=
  i.value u * (a (v - u)).v + i.value v * (b (v - u)).v

private theorem shiftU {f : ℝ → ℝ} {d u v : ℝ} (h : HasDerivAt f d (v - u)) :
    HasDerivAt (fun w ↦ f (v - w)) (-d) u := by
  simpa [Function.comp_def] using h.comp u ((hasDerivAt_id u).const_sub v)

private theorem shiftV {f : ℝ → ℝ} {d u v : ℝ} (h : HasDerivAt f d (v - u)) :
    HasDerivAt (fun w ↦ f (w - u)) d v := by
  simpa [Function.comp_def] using h.comp v ((hasDerivAt_id v).sub_const u)

private theorem du_pair (i : AngleRotation) {a b : ℝ → Jet ℝ}
    (ha : RealizesAngleJet a) (hb : RealizesAngleJet b) (u v : ℝ) :
    angleDu (anglePair i a b) u v =
      (i.slope u * (a (v - u)).v + i.value u * (-(a (v - u)).d)) +
        i.value v * (-(b (v - u)).d) :=
  (((i.hasDerivAt_value u).mul (shiftU (ha.first _))).add
    ((shiftU (hb.first _)).const_mul (i.value v))).deriv

private theorem dv_pair (i : AngleRotation) {a b : ℝ → Jet ℝ}
    (ha : RealizesAngleJet a) (hb : RealizesAngleJet b) (u v : ℝ) :
    angleDv (anglePair i a b) u v =
      i.value u * (a (v - u)).d + (i.slope v * (b (v - u)).v + i.value v * (b (v - u)).d) :=
  (((shiftV (ha.first _)).const_mul (i.value u)).add
    ((i.hasDerivAt_value v).mul (shiftV (hb.first _)))).deriv

private theorem duu_pair (i : AngleRotation) {a b : ℝ → Jet ℝ}
    (ha : RealizesAngleJet a) (hb : RealizesAngleJet b) (u v : ℝ) :
    angleDu (angleDu (anglePair i a b)) u v =
      i.value u * (a (v - u)).d2 + i.value v * (b (v - u)).d2 -
      2 * i.slope u * (a (v - u)).d - i.value u * (a (v - u)).v := by
  change deriv (fun w ↦ angleDu (anglePair i a b) w v) u = _
  simp only [du_pair i ha hb]
  have h := ((((i.hasDerivAt_slope u).mul (shiftU (ha.first (v - u)))).add
    ((i.hasDerivAt_value u).mul (shiftU (ha.second (v - u))).neg)).add
    ((shiftU (hb.second (v - u))).neg.const_mul (i.value v))).deriv
  exact h.trans (by simp only [Pi.neg_apply]; ring)

private theorem dvv_pair (i : AngleRotation) {a b : ℝ → Jet ℝ}
    (ha : RealizesAngleJet a) (hb : RealizesAngleJet b) (u v : ℝ) :
    angleDv (angleDv (anglePair i a b)) u v =
      i.value u * (a (v - u)).d2 + i.value v * (b (v - u)).d2 +
      2 * i.slope v * (b (v - u)).d - i.value v * (b (v - u)).v := by
  change deriv (fun w ↦ angleDv (anglePair i a b) u w) v = _
  simp only [dv_pair i ha hb]
  have h := (((shiftV (ha.second (v - u))).const_mul (i.value u)).add
    (((i.hasDerivAt_slope v).mul (shiftV (hb.first (v - u)))).add
      ((i.hasDerivAt_value v).mul (shiftV (hb.second (v - u)))))).deriv
  exact h.trans (by ring)

private theorem duv_pair (i : AngleRotation) {a b : ℝ → Jet ℝ}
    (ha : RealizesAngleJet a) (hb : RealizesAngleJet b) (u v : ℝ) :
    angleDu (angleDv (anglePair i a b)) u v =
      i.slope u * (a (v - u)).d - i.value u * (a (v - u)).d2 -
      i.slope v * (b (v - u)).d - i.value v * (b (v - u)).d2 := by
  change deriv (fun w ↦ angleDv (anglePair i a b) w v) u = _
  simp only [dv_pair i ha hb]
  have h := (((i.hasDerivAt_value u).mul (shiftU (ha.second (v - u)))).add
    (((shiftU (hb.first (v - u))).const_mul (i.slope v)).add
      ((shiftU (hb.second (v - u))).const_mul (i.value v)))).deriv
  exact h.trans (by ring)

/-- All six coefficients have their indicated ordinary jets. -/
structure RealizesAngleShape (a : ℝ → Shape ℝ) : Prop where
  xs : RealizesAngleJet (fun t ↦ (a t).xs)
  xt : RealizesAngleJet (fun t ↦ (a t).xt)
  ys : RealizesAngleJet (fun t ↦ (a t).ys)
  yt : RealizesAngleJet (fun t ↦ (a t).yt)
  zs : RealizesAngleJet (fun t ↦ (a t).zs)
  zt : RealizesAngleJet (fun t ↦ (a t).zt)

/-- The differential expression E applied to the three paired columns. -/
def angleE (i : AngleRotation) (a : ℝ → Shape ℝ) (u v : ℝ) : ℝ :=
  angleDv (angleDv (anglePair i (fun t ↦ (a t).xs) (fun t ↦ (a t).xt))) u v +
  angleDu (angleDu (anglePair i (fun t ↦ (a t).zs) (fun t ↦ (a t).zt))) u v -
  2 * angleDu (angleDv (anglePair i (fun t ↦ (a t).ys) (fun t ↦ (a t).yt))) u v

/-- The first-order expression Ξ applied to a shape. -/
def angleXi (i : AngleRotation) (a : ℝ → Shape ℝ) (u v : ℝ) : ℝ :=
  angleDu (anglePair i (fun t ↦ (a t).zs) (fun t ↦ (a t).zt)) u v -
  angleDv (anglePair i (fun t ↦ (a t).ys) (fun t ↦ (a t).yt)) u v

/-- The pairing with the vv column. -/
def angleVV (i : AngleRotation) (a : ℝ → Shape ℝ) (u v : ℝ) : ℝ :=
  anglePair i (fun t ↦ (a t).zs) (fun t ↦ (a t).zt) u v

/-- The algebraic second-order formula is the partial differential expression at every angle. -/
theorem angleE_eq_lin (i : AngleRotation) {a : ℝ → Shape ℝ} (ha : RealizesAngleShape a)
    (u v : ℝ) :
    angleE i a u v = lin (i.value u) (i.slope u) (i.value v) (i.slope v) (a (v - u)) := by
  rw [angleE, dvv_pair i ha.xs ha.xt, duu_pair i ha.zs ha.zt, duv_pair i ha.ys ha.yt]
  unfold lin
  ring

/-- The algebraic flux is the first-order partial differential expression at every angle. -/
theorem angleXi_eq_flux (i : AngleRotation) {a : ℝ → Shape ℝ} (ha : RealizesAngleShape a)
    (u v : ℝ) :
    angleXi i a u v = flux (i.value u) (i.slope u) (i.value v) (i.slope v) (a (v - u)) := by
  rw [angleXi, du_pair i ha.zs ha.zt, dv_pair i ha.ys ha.yt]
  unfold flux
  ring

private def scaleShape (k : ℝ) (a : Shape ℝ) : Shape ℝ :=
  ⟨constant k * a.xs, constant k * a.xt, constant k * a.ys,
    constant k * a.yt, constant k * a.zs, constant k * a.zt⟩

private theorem scale_realizes (k : ℝ) {a : ℝ → Shape ℝ} (ha : RealizesAngleShape a) :
    RealizesAngleShape (fun t ↦ scaleShape k (a t)) :=
  let hc := RealizesAngleJet.constant k
  ⟨hc.mul ha.xs, hc.mul ha.xt, hc.mul ha.ys, hc.mul ha.yt, hc.mul ha.zs, hc.mul ha.zt⟩

/-- The explicit correction W of (5.8), undoing the integral scaling in `fourW`. -/
def angleW (t : ℝ) : Shape ℝ := scaleShape (1 / 4) (fourW (angleCos t) (angleSin t))

/-- The first rotation shape D₁, undoing the integral scaling in `twoH`. -/
def angleD₁ (t : ℝ) : Shape ℝ := scaleShape (1 / 2) (twoH (angleCos t))

/-- The two normal components in each of the uu, uv, and vv angular columns. -/
def angleColumnValues (a : Shape ℝ) : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  ((a.xs.v, a.xt.v), (a.ys.v, a.yt.v), (a.zs.v, a.zt.v))

/-- The six angular coefficient functions appearing in (5.8). -/
theorem angleW_values (d : ℝ) :
    let c := Real.cos d
    let k := Real.sin d / 4
    angleColumnValues (angleW d) =
      ((k * (-4 + 5 * c), k * (4 + 4 * c)), (k * (4 - 4 * c), k * (-2 * c)), (k * (4 * c), 0)) := by
  dsimp only [angleColumnValues, angleW, scaleShape, fourW, angleCos, angleSin, jet_num,
    jet_neg, jet_add, jet_sub, jet_mul, constant]
  ext <;> ring

/-- The six angular coefficient functions of the first rotation shape D₁. -/
theorem angleD₁_values (d : ℝ) :
    let c := Real.cos d
    let x := 1 - 2 * c - 3 * c ^ 2
    let y := 3 * c + 2 * c ^ 2
    let z := c * (6 + 5 * c) / 2
    angleColumnValues (angleD₁ d) = ((x, y), (z, -z), (-y, -x)) := by
  dsimp only [angleColumnValues, angleD₁, scaleShape, twoH, angleCos, jet_num,
    jet_neg, jet_add, jet_sub, jet_mul, constant]
  ext <;> ring

theorem angleW_realizes : RealizesAngleShape angleW := by
  apply scale_realizes
  constructor <;> dsimp only [fourW]
  all_goals
    repeat' first
      | exact angleCos_realizes
      | exact angleSin_realizes
      | apply RealizesAngleJet.num
      | apply RealizesAngleJet.neg
      | apply RealizesAngleJet.sub
      | apply RealizesAngleJet.add
      | apply RealizesAngleJet.mul

theorem angleD₁_realizes : RealizesAngleShape angleD₁ := by
  apply scale_realizes
  constructor <;> dsimp only [twoH]
  all_goals
    repeat' first
      | exact angleCos_realizes
      | apply RealizesAngleJet.num
      | apply RealizesAngleJet.neg
      | apply RealizesAngleJet.sub
      | apply RealizesAngleJet.add
      | apply RealizesAngleJet.mul

private theorem lin_scaled (k x p y q : ℝ) (a : Shape ℝ) :
    lin x p y q (scaleShape k a) = k * lin x p y q a := by
  simp only [lin, scaleShape, jet_mul, constant]
  ring

private theorem flux_scaled (k x p y q : ℝ) (a : Shape ℝ) :
    flux x p y q (scaleShape k a) = k * flux x p y q a := by
  simp only [flux, scaleShape, jet_mul, constant]
  ring

private theorem vv_scaled (k x y : ℝ) (a : Shape ℝ) :
    vv x y (scaleShape k a) = k * vv x y a := by
  simp only [vv, scaleShape, jet_mul, constant]
  ring

/-- The two equations (5.9) in ordinary real partial derivatives for both rotations. -/
theorem angle_paired (i : AngleRotation) (u v : ℝ) :
    angleE i angleW u v = 2 * angleXi i angleD₁ u v ∧
    2 * angleXi i angleW u v = angleVV i angleD₁ u v := by
  obtain ⟨hy, hq⟩ := i.transport u v
  rw [(i.hasDerivAt_value u).deriv] at hy hq
  rw [(i.hasDerivAt_value v).deriv] at hq
  have h := tiltAndDensity (angles u v).c (angles u v).s (i.value u) (i.slope u)
    (angles u v).circle
  change lin _ _ _ _ (fourW (angleCos (v - u)) (angleSin (v - u))) =
    4 * flux _ _ _ _ (twoH (angleCos (v - u))) ∧
    flux _ _ _ _ (fourW (angleCos (v - u)) (angleSin (v - u))) =
      vv _ _ (twoH (angleCos (v - u))) at h
  rw [← hy, ← hq] at h
  obtain ⟨ht, hd⟩ := h
  rw [angleE_eq_lin i angleW_realizes, angleXi_eq_flux i angleD₁_realizes,
    angleXi_eq_flux i angleW_realizes]
  change _ ∧ _ = vv (i.value u) (i.value v) (angleD₁ (v - u))
  simp only [angleW, angleD₁, lin_scaled, flux_scaled, vv_scaled]
  rw [ht, hd]
  constructor <;> ring

/-- The transported phase jet is the value and two ordinary derivatives of the first rotation. -/
theorem angles_Y (u v : ℝ) :
    (angles u v).Y = ⟨-Real.cos v, Real.sin v, Real.cos v⟩ := by
  obtain ⟨hy, hq⟩ := AngleRotation.first.transport u v
  rw [(AngleRotation.first.hasDerivAt_value u).deriv] at hy hq
  rw [(AngleRotation.first.hasDerivAt_value v).deriv] at hq
  change -Real.cos v = (angles u v).c * (angles u v).x + (angles u v).s * (angles u v).p at hy
  change Real.sin v = -(angles u v).s * (angles u v).x + (angles u v).c * (angles u v).p at hq
  simp only [Phase.Y, ← hy, ← hq, neg_neg]

/-- The actual second derivative of the angular potential gives the constant cubic factor. -/
theorem angle_cubic (v : ℝ) :
    2 * Real.cos v ^ 2 + (1 / 2) * deriv (deriv (fun w ↦ Real.cos w ^ 2)) v = 1 := by
  have hh := angleCos_realizes.mul angleCos_realizes
  have h : deriv (fun w ↦ Real.cos w ^ 2) = fun w ↦ (angleCos w * angleCos w).d := by
    funext w
    simpa only [pow_two, angleCos, jet_mul] using (hh.first w).deriv
  rw [h, (hh.second v).deriv]
  simp only [angleCos, jet_mul]
  nlinarith [Real.cos_sq_add_sin_sq v]

/-- The cubic term in the normalization of I in (5.12). -/
theorem angle_cubic_term (τ v : ℝ) :
    (16 / 9) * τ ^ 3 * (2 * Real.cos v ^ 2 + (1 / 2) * deriv (deriv (fun w ↦ Real.cos w ^ 2)) v) =
      (16 / 9) * τ ^ 3 := by rw [angle_cubic, mul_one]

end
end Hopf
