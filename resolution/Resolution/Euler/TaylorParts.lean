module

public import Resolution.Analysis.Taylor
public import Resolution.Euler.Spectrum
import Resolution.Euler.Derivative
import Resolution.Euler.Polynomial
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# The normalized fields for equal weights

Let `X₁, …, Xₖ` be smooth vector fields near a point `(s₀, 0)` of the zero section, and let `E` be
the radial Euler field. In the code this field is called `euler`, and `E` is the space of the
parameters. Corollary 3.5 of the paper (`prescribed_euler_weights`) treats fields with
`[E, Xᵢ] = wᵢ Xᵢ + ∑ⱼ Cᵢⱼ Xⱼ`, where the `wᵢ` are natural numbers and the smooth functions `Cᵢⱼ`
vanish on the zero section: there is an invertible smooth matrix `G`, equal to the identity on the
zero section, such that the fields `Yᵢ = ∑ⱼ Gᵢⱼ Xⱼ` satisfy `[E, Yᵢ] = wᵢ Yᵢ`. This file proves the
paragraph after this corollary. If all the weights are equal to one number `w`, then the fields `Yᵢ`
are determined by the fields `Xᵢ`: they are the parts of weight `w` of the Taylor expansions of the
`Xᵢ` along the zero section. For different weights this is false, see
`Resolution.Examples.ResonanceGauge`.

* `normalTaylor k f` is the homogeneous part of degree `k` of the Taylor expansion of `f` in the
  normal variables. For a function with real values it is the sum of the terms of degree `k` of the
  Taylor series `taylorSeries` (`normalTaylor_eq_sum`).
* `taylorPart w Y` is the part of weight `w` of the vector field `Y`. Its tangential components are
  the homogeneous Taylor polynomials of degree `w` (`taylorPart_fst`), and its normal components are
  those of degree `w + 1` (`taylorPart_snd`). It is a homogeneous field of weight `w`
  (`homogeneousField_taylorPart`), and a homogeneous field of weight `w` is its own part of weight
  `w` (`HomogeneousField.taylorPart_eq`).
* `eventually_sum_smul_eq_taylorPart`: let `G` be any smooth matrix that is the identity on the zero
  section, and let the fields `Yᵢ = ∑ⱼ Gᵢⱼ Xⱼ` satisfy `[E, Yᵢ] = w Yᵢ`. Then `Yᵢ` is the part of
  weight `w` of `Xᵢ` near the point `(s₀, 0)`. In particular, it does not depend on `G`
  (`eventually_sum_smul_eq_sum_smul`). `sum_smul_eq_taylorPart` is the same statement on a whole
  tube `V × B`, where `B` is a ball around the origin.
* `prescribed_equal_euler_weights` is Corollary 3.5 for equal weights, with these explicit fields.

The reason is that the inverse of `G` is the identity plus terms of positive degree in the normal
variables. In `Xᵢ = ∑ⱼ (G⁻¹)ᵢⱼ Yⱼ` these terms only contribute to the parts of weight greater
than `w`.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial Topology TopologicalSpace VectorField
open scoped ContDiff Matrix

namespace Resolution

/-! ### Homogeneous parts of the Taylor expansion along the zero section -/

section Taylor

variable {E F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℕ}

/-- The homogeneous part of degree `k` of the Taylor expansion of a function along the zero section,
in the normal variables. At the point `(s, y)` its value is `(1 / k!) Dᵏ(f(s, ·))(0)(y, …, y)`. -/
def normalTaylor (k : ℕ) (f : E × Coord c → F) (x : E × Coord c) : F :=
  (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k (fun y ↦ f (x.1, y)) 0 fun _ ↦ x.2

/-- The homogeneous part of degree `k` of the Taylor expansion is homogeneous of degree `k` in the
normal variables. -/
theorem normalTaylor_smul (k : ℕ) (f : E × Coord c → F) (s : E) (y : Coord c) (t : ℝ) :
    normalTaylor k f (s, t • y) = t ^ k • normalTaylor k f (s, y) := by
  have scale := (iteratedFDeriv ℝ k (fun y ↦ f (s, y)) 0).map_smul_univ (fun _ ↦ t) fun _ ↦ y
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at scale
  rw [normalTaylor, normalTaylor, scale, smul_comm]

/-- Continuous linear maps commute with taking the homogeneous part of degree `k` of the Taylor
expansion. -/
theorem map_normalTaylor {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : F →L[ℝ] F')
    {f : E × Coord c → F} {s : E} (sf : SmoothNear (fun y ↦ f (s, y)) 0) (k : ℕ) (y : Coord c) :
    L (normalTaylor k f (s, y)) = normalTaylor k (fun x ↦ L (f x)) (s, y) := by
  have comp := L.iteratedFDeriv_comp_left sf.contDiffAt (i := k) (by exact_mod_cast le_top)
  rw [normalTaylor, map_smul]
  exact congrArg (fun M ↦ (k.factorial : ℝ)⁻¹ • M fun _ ↦ y) comp.symm

/-- Consider the sequences of `n` indices in which every index `a` occurs exactly `m a` times. Their
number, multiplied by the product of the factorials of the numbers `m a`, is `n!`. -/
private theorem card_mul_prod_factorial {n : ℕ} {m : Fin c →₀ ℕ} (hm : ∑ a, m a = n) :
    (Finset.univ.filter fun i : Fin n → Fin c ↦ ∑ j, Finsupp.single (i j) 1 = m).card *
      ∏ a, (m a).factorial = n.factorial := by
  have count : ((∑ a : Fin c, X a : MvPolynomial (Fin c) ℕ) ^ n).coeff m =
      (Finset.univ.filter fun i : Fin n → Fin c ↦ ∑ j, Finsupp.single (i j) 1 = m).card := by
    rw [Fintype.sum_pow, coeff_sum, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have product : ∏ j, (X (i j) : MvPolynomial (Fin c) ℕ) =
        monomial (∑ j, Finsupp.single (i j) 1) 1 := (monomial_sum_one _ _).symm
    rw [product, coeff_monomial]
    exact if_congr eq_comm rfl rfl
  have degree : (m.sum fun _ k ↦ k) = n := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, hm]
  rw [coeff_sum_X_pow_of_fintype, degree, ite_eq_left rfl,
    Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)] at count
  rw [← count, mul_comm]
  simpa [hm] using Nat.multinomial_spec Finset.univ m

/-- For a function with real values the homogeneous part of degree `k` of the Taylor expansion is
the sum of the terms of degree `k` of its Taylor series in the normal variables. -/
theorem normalTaylor_eq_sum {f : E × Coord c → ℝ} {s : E}
    (sf : SmoothNear (fun y ↦ f (s, y)) 0) (k : ℕ) (y : Coord c) :
    normalTaylor k f (s, y) = ∑ m ∈ Finset.univ.finsuppAntidiag k,
      MvPowerSeries.coeff m (taylorSeries fun y ↦ f (s, y)) * ∏ a, y a ^ m a := by
  have expand : (fun _ : Fin k ↦ y) = fun _ ↦ ∑ a, y a • (Pi.single a 1 : Coord c) := by
    funext j a
    simp [Pi.single_apply]
  have term (i : Fin k → Fin c) :
      iteratedFDeriv ℝ k (fun y ↦ f (s, y)) 0 (fun j ↦ y (i j) • (Pi.single (i j) 1 : Coord c)) =
        (∏ j, y (i j)) * iteratedFDeriv ℝ k (fun y ↦ f (s, y)) 0 fun j ↦ Pi.single (i j) 1 :=
    ContinuousMultilinearMap.map_smul_univ _ (fun j ↦ y (i j)) fun j ↦ Pi.single (i j) 1
  have maps (i : Fin k → Fin c) (_ : i ∈ Finset.univ) :
      ∑ j, Finsupp.single (i j) 1 ∈ (Finset.univ : Finset (Fin c)).finsuppAntidiag k := by
    refine Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩
    simp only [_root_.sum_apply]
    rw [Finset.sum_comm]
    simp [Finsupp.single_apply]
  rw [normalTaylor, expand, ContinuousMultilinearMap.map_sum,
    ← Finset.sum_fiberwise_of_maps_to maps, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have degree := (Finset.mem_finsuppAntidiag.mp hm).1
  have same (i : Fin k → Fin c)
      (hi : i ∈ Finset.univ.filter fun i : Fin k → Fin c ↦ ∑ j, Finsupp.single (i j) 1 = m) :
      iteratedFDeriv ℝ k (fun y ↦ f (s, y)) 0 (fun j ↦ y (i j) • (Pi.single (i j) 1 : Coord c)) =
        (∏ a, y a ^ m a) * (MvPowerSeries.coeff m (taylorSeries fun y ↦ f (s, y)) *
          ∏ a, ((m a).factorial : ℝ)) := by
    have hi := (Finset.mem_filter.mp hi).2
    rw [term, coeff_taylorSeries sf i hi, div_mul_cancel₀ _ (by positivity), ← hi]
    refine congrArg (· * _) ?_
    simp only [_root_.sum_apply, ← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_eq_single (i j) (fun a _ ne ↦ by simp [ne.symm]) (by simp)]
    simp
  rw [Finset.sum_congr rfl same, Finset.sum_const, nsmul_eq_mul, smul_eq_mul]
  have count := congrArg (Nat.cast (R := ℝ)) (card_mul_prod_factorial degree)
  rw [Nat.cast_mul, Nat.cast_prod] at count
  rw [inv_mul_eq_iff_eq_mul₀ (by positivity), ← count]
  ring

/-- The `k`-th derivative of `tᵏ φ(t)` at zero is `k! φ(0)`. -/
private theorem iteratedDeriv_pow_smul {φ : ℝ → F} (sφ : SmoothNear φ 0) (k : ℕ) :
    iteratedDeriv k (fun t ↦ t ^ k • φ t) 0 = (k.factorial : ℝ) • φ 0 := by
  induction k generalizing φ with
  | zero => simp
  | succ k ih =>
    have deriv_eq : deriv (fun t ↦ t ^ (k + 1) • φ t) =ᶠ[𝓝 0]
        fun t ↦ t ^ k • (((k + 1 : ℕ) : ℝ) • φ t + t • fderiv ℝ φ t 1) := by
      filter_upwards [sφ] with t ht
      have product := (hasDerivAt_pow (k + 1) t).fun_smul
        (ht.differentiableAt (by simp)).hasFDerivAt.hasDerivAt
      rw [product.deriv, Nat.add_sub_cancel, pow_succ]
      module
    have smooth : SmoothNear (fun t ↦ ((k + 1 : ℕ) : ℝ) • φ t + t • fderiv ℝ φ t 1) 0 :=
      ((SmoothNear.const _).smul sφ).add
        ((SmoothNear.of_contDiff contDiff_id).smul (sφ.fderiv_apply (.const 1)))
    rw [iteratedDeriv_succ', deriv_eq.iteratedDeriv_eq, ih smooth, zero_smul, add_zero, smul_smul,
      ← Nat.cast_mul, mul_comm, ← Nat.factorial_succ]

/-- If a function on the line through `(s, 0)` and `(s, y)` is the product of `tᵏ` and a smooth
function `φ(t)`, then the homogeneous part of degree `k` of its Taylor expansion has the value
`φ(0)` at the point `(s, y)`. -/
private theorem normalTaylor_eq_of_line {f : E × Coord c → F} {s : E} {y : Coord c}
    (sf : SmoothNear (fun y ↦ f (s, y)) 0) {φ : ℝ → F} (sφ : SmoothNear φ 0) {k : ℕ}
    (line : ∀ᶠ t in 𝓝 (0 : ℝ), f (s, t • y) = t ^ k • φ t) : normalTaylor k f (s, y) = φ 0 := by
  rw [normalTaylor, ← iteratedDeriv_line sf, EventuallyEq.iteratedDeriv_eq k line,
    iteratedDeriv_pow_smul sφ, inv_smul_smul₀ (by positivity)]

end Taylor

/-! ### The part of a given weight of a vector field -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c k w : ℕ}

/-- The part of weight `w` of the Taylor expansion of a vector field along the zero section. Its
tangential components are the homogeneous parts of degree `w` of the Taylor expansions of the
tangential components of the field, and its normal components are those of degree `w + 1` of the
normal components. -/
def taylorPart (w : ℕ) (Y : E × Coord c → E × Coord c) (x : E × Coord c) : E × Coord c :=
  (normalTaylor w (fun z ↦ (Y z).1) x, normalTaylor (w + 1) (fun z ↦ (Y z).2) x)

/-- The part of weight `w` is a homogeneous field of weight `w`. -/
theorem homogeneousField_taylorPart (w : ℕ) (Y : E × Coord c → E × Coord c) :
    HomogeneousField w (taylorPart w Y) := fun s y t ↦
  Prod.ext (normalTaylor_smul w (fun z ↦ (Y z).1) s y t)
    (normalTaylor_smul (w + 1) (fun z ↦ (Y z).2) s y t)

/-- The tangential components of the part of weight `w` are the homogeneous Taylor polynomials of
degree `w` of the tangential components of the field. The components are the compositions with the
continuous linear forms `φ` on the parameter space. -/
theorem taylorPart_fst (φ : E →L[ℝ] ℝ) {Y : E × Coord c → E × Coord c} {s : E}
    (sY : SmoothNear Y (s, 0)) (w : ℕ) (y : Coord c) :
    φ (taylorPart w Y (s, y)).1 = ∑ m ∈ Finset.univ.finsuppAntidiag w,
      MvPowerSeries.coeff m (taylorSeries fun y ↦ φ (Y (s, y)).1) * ∏ a, y a ^ m a := by
  have slice : SmoothNear (fun y ↦ (Y (s, y)).1) 0 :=
    SmoothNear.comp (f := Prod.fst) (.of_contDiff contDiff_fst) (smoothNear_slice sY)
  refine (map_normalTaylor φ (f := fun z ↦ (Y z).1) slice w y).trans ?_
  exact normalTaylor_eq_sum (f := fun z ↦ φ (Y z).1)
    (SmoothNear.comp (f := φ) (.of_contDiff φ.contDiff) slice) w y

/-- The normal components of the part of weight `w` are the homogeneous Taylor polynomials of
degree `w + 1` of the normal components of the field. -/
theorem taylorPart_snd {Y : E × Coord c → E × Coord c} {s : E} (sY : SmoothNear Y (s, 0)) (w : ℕ)
    (y : Coord c) (j : Fin c) :
    (taylorPart w Y (s, y)).2 j = ∑ m ∈ Finset.univ.finsuppAntidiag (w + 1),
      MvPowerSeries.coeff m (taylorSeries fun y ↦ (Y (s, y)).2 j) * ∏ a, y a ^ m a := by
  have slice : SmoothNear (fun y ↦ (Y (s, y)).2) 0 :=
    SmoothNear.comp (f := Prod.snd) (.of_contDiff contDiff_snd) (smoothNear_slice sY)
  let L : Coord c →L[ℝ] ℝ := ContinuousLinearMap.proj j
  refine (map_normalTaylor L (f := fun z ↦ (Y z).2) slice (w + 1) y).trans ?_
  exact normalTaylor_eq_sum (f := fun z ↦ (Y z).2 j)
    (SmoothNear.comp (f := L) (.of_contDiff L.contDiff) slice) (w + 1) y

/-- A homogeneous field of weight `w` that is smooth near the zero section is its own part of
weight `w`. -/
theorem HomogeneousField.taylorPart_eq {Y : E × Coord c → E × Coord c} (h : HomogeneousField w Y)
    {s : E} (sY : SmoothNear Y (s, 0)) (y : Coord c) : taylorPart w Y (s, y) = Y (s, y) := by
  have slice := smoothNear_slice sY
  refine Prod.ext ?_ ?_
  · exact normalTaylor_eq_of_line (f := fun z ↦ (Y z).1)
      (SmoothNear.comp (f := Prod.fst) (.of_contDiff contDiff_fst) slice) (.const _)
      (.of_forall fun t ↦ congrArg Prod.fst (h s y t))
  · exact normalTaylor_eq_of_line (f := fun z ↦ (Y z).2)
      (SmoothNear.comp (f := Prod.snd) (.of_contDiff contDiff_snd) slice) (.const _)
      (.of_forall fun t ↦ congrArg Prod.snd (h s y t))

/-! ### Normalized fields on a product tube -/

section Tube

variable {V : Opens E} {ε : ℝ}

/-- The values of a homogeneous polynomial at the points of a line through the zero section. -/
private theorem value_smul_of_isHomogeneous {P : Poly V c} {d : ℕ} (hP : P.IsHomogeneous d) {s : E}
    (hs : s ∈ V) (y : Coord c) (t : ℝ) : value P (s, t • y) = t ^ d * value P (s, y) := by
  rw [value_of_mem _ (x := (s, t • y)) hs, value_of_mem _ (x := (s, y)) hs]
  exact (hP.map _).eval_smul t y

/-- On a product tube a smooth field `Y` with `[E, Y] = w Y` is homogeneous of weight `w`. -/
private theorem apply_smul_of_lieBracket (pos : 0 < ε) {Y : E × Coord c → E × Coord c}
    (sY : ContDiffOn ℝ ∞ Y ((V : Set E) ×ˢ Metric.ball 0 ε))
    (bracket : ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, lieBracket ℝ euler Y x = (w : ℝ) • Y x)
    {s : E} {y : Coord c} (hx : (s, y) ∈ (V : Set E) ×ˢ Metric.ball (0 : Coord c) ε) {t : ℝ}
    (ht : (s, t • y) ∈ (V : Set E) ×ˢ Metric.ball (0 : Coord c) ε) :
    Y (s, t • y) = (t ^ w • (Y (s, y)).1, t ^ (w + 1) • (Y (s, y)).2) := by
  obtain ⟨tangential, normal⟩ := exists_polynomial_coefficients pos sY bracket
  refine Prod.ext ?_ (_root_.funext fun j ↦ ?_)
  · refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun φ ↦ ?_
    obtain ⟨P, hP, eq⟩ := tangential φ
    rw [eq _ ht, value_smul_of_isHomogeneous hP hx.1, ← eq _ hx, map_smul, smul_eq_mul]
  · obtain ⟨P, hP, eq⟩ := normal j
    rw [eq _ ht, value_smul_of_isHomogeneous hP hx.1, ← eq _ hx]
    rfl

/-- **Equal weights on a product tube** (the paragraph after Corollary 3.5). Let `X₁, …, Xₖ` be
smooth fields on a product tube `V × B` around the zero section, and let `G` be a smooth matrix on
the tube that is the identity on the zero section. If all fields `Yᵢ = ∑ⱼ Gᵢⱼ Xⱼ` satisfy
`[E, Yᵢ] = w Yᵢ` with the same natural number `w`, then `Yᵢ` is the part of weight `w` of the Taylor
expansion of `Xᵢ` along the zero section. -/
theorem sum_smul_eq_taylorPart (pos : 0 < ε) {X : Fin k → E × Coord c → E × Coord c}
    (sX : ∀ i, ContDiffOn ℝ ∞ (X i) ((V : Set E) ×ˢ Metric.ball 0 ε))
    {G : E × Coord c → Matrix (Fin k) (Fin k) ℝ}
    (sG : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) ((V : Set E) ×ˢ Metric.ball 0 ε))
    (one : ∀ s ∈ V, G (s, 0) = 1)
    (bracket : ∀ i, ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε,
      lieBracket ℝ euler (fun z ↦ ∑ j, G z i j • X j z) x = (w : ℝ) • ∑ j, G x i j • X j x)
    (i : Fin k) {x : E × Coord c} (hx : x ∈ (V : Set E) ×ˢ Metric.ball 0 ε) :
    ∑ j, G x i j • X j x = taylorPart w (X i) x := by
  obtain ⟨s, y⟩ := x
  have op : IsOpen ((V : Set E) ×ˢ Metric.ball (0 : Coord c) ε) := V.isOpen.prod Metric.isOpen_ball
  have origin : (s, (0 : Coord c)) ∈ (V : Set E) ×ˢ Metric.ball (0 : Coord c) ε :=
    ⟨hx.1, Metric.mem_ball_self pos⟩
  let Y (i : Fin k) (z : E × Coord c) : E × Coord c := ∑ j, G z i j • X j z
  have sY (i : Fin k) : ContDiffOn ℝ ∞ (Y i) ((V : Set E) ×ˢ Metric.ball 0 ε) :=
    .sum fun j _ ↦ (sG i j).smul (sX j)
  -- the inverse of `G` along the line through `(s, 0)` and `(s, y)`
  have sline : SmoothNear (fun t : ℝ ↦ (s, t • y)) 0 :=
    .of_contDiff (contDiff_const.prodMk (contDiff_id.smul contDiff_const))
  have sG' : SmoothMatrix (fun t : ℝ ↦ G (s, t • y)) 0 := fun i j ↦
    SmoothNear.comp (f := fun x ↦ G x i j) (q := fun t : ℝ ↦ (s, t • y))
      (by rw [zero_smul]; exact .of_contDiffOn (sG i j) op origin) sline
  have ne : (G (s, (0 : ℝ) • y)).det ≠ 0 := by
    rw [zero_smul, one s hx.1, Matrix.det_one]
    exact one_ne_zero
  let H (t : ℝ) : Matrix (Fin k) (Fin k) ℝ := (G (s, t • y))⁻¹
  have sH : SmoothMatrix H 0 := sG'.inv ne
  have H_zero : H 0 = 1 := by simp [H, one s hx.1]
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), (s, t • y) ∈ (V : Set E) ×ˢ Metric.ball (0 : Coord c) ε :=
    sline.continuousAt.eventually (op.mem_nhds
      (show (s, (0 : ℝ) • y) ∈ (V : Set E) ×ˢ Metric.ball (0 : Coord c) ε by rwa [zero_smul]))
  have split : ∀ᶠ t in 𝓝 (0 : ℝ), X i (s, t • y) =
      (t ^ w • ∑ j, H t i j • (Y j (s, y)).1, t ^ (w + 1) • ∑ j, H t i j • (Y j (s, y)).2) := by
    filter_upwards [near, sG'.det.continuousAt.eventually_ne ne] with t ht ut
    rw [eq_sum_inv_smul ut (fun j ↦ X j (s, t • y)) i]
    change ∑ j, H t i j • Y j (s, t • y) = _
    simp only [apply_smul_of_lieBracket pos (sY _) (bracket _) hx ht]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.smul_fst, Finset.smul_sum, smul_comm (t ^ w)]
    · simp only [Prod.snd_sum, Prod.smul_snd, Finset.smul_sum, smul_comm (t ^ (w + 1))]
  have slice := smoothNear_slice (.of_contDiffOn (sX i) op origin)
  have final {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Fin k → F) :
      ∑ j, H 0 i j • v j = v i := by
    rw [H_zero]
    simp [Matrix.one_apply]
  have tangential := normalTaylor_eq_of_line (f := fun z ↦ (X i z).1)
    (SmoothNear.comp (f := Prod.fst) (.of_contDiff contDiff_fst) slice)
    (φ := fun t ↦ ∑ j, H t i j • (Y j (s, y)).1) (.sum fun j _ ↦ (sH i j).smul (.const _))
    (split.mono fun t ht ↦ congrArg Prod.fst ht)
  have normal := normalTaylor_eq_of_line (f := fun z ↦ (X i z).2)
    (SmoothNear.comp (f := Prod.snd) (.of_contDiff contDiff_snd) slice)
    (φ := fun t ↦ ∑ j, H t i j • (Y j (s, y)).2) (.sum fun j _ ↦ (sH i j).smul (.const _))
    (split.mono fun t ht ↦ congrArg Prod.snd ht)
  exact (Prod.ext (tangential.trans (final _)) (normal.trans (final _))).symm

end Tube

/-! ### Normalized fields near a point of the zero section -/

section Point

variable {s₀ : E} {X : Fin k → E × Coord c → E × Coord c}

/-- **Equal weights** (the paragraph after Corollary 3.5). Near the point `(s₀, 0)` let
`X₁, …, Xₖ` be smooth fields, and let `G` be a smooth matrix that is the identity on the zero
section. If all fields `Yᵢ = ∑ⱼ Gᵢⱼ Xⱼ` satisfy `[E, Yᵢ] = w Yᵢ` with the same natural number `w`,
then near this point `Yᵢ` is the part of weight `w` of the Taylor expansion of `Xᵢ` along the zero
section. -/
theorem eventually_sum_smul_eq_taylorPart (sX : ∀ i, SmoothNear (X i) (s₀, 0))
    {G : E × Coord c → Matrix (Fin k) (Fin k) ℝ} (sG : SmoothMatrix G (s₀, 0))
    (one : ∀ᶠ s in 𝓝 s₀, G (s, 0) = 1)
    (bracket : ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), ∀ i,
      lieBracket ℝ euler (fun z ↦ ∑ j, G z i j • X j z) x = (w : ℝ) • ∑ j, G x i j • X j x) :
    ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), ∀ i, ∑ j, G x i j • X j x = taylorPart w (X i) x := by
  -- all conditions hold on one product tube
  obtain ⟨U, hU, W, hW, sub⟩ := mem_nhds_prod_iff.mp
    (((eventually_all.mpr sX).and sG.eventually).and bracket)
  obtain ⟨V, hV, op, hs⟩ := mem_nhds_iff.mp (Filter.inter_mem hU one)
  obtain ⟨ε, pos, hε⟩ := Metric.mem_nhds_iff.mp hW
  have tube : V ×ˢ Metric.ball (0 : Coord c) ε ⊆ U ×ˢ W :=
    Set.prod_mono (hV.trans Set.inter_subset_left) hε
  filter_upwards [(op.prod Metric.isOpen_ball).mem_nhds ⟨hs, Metric.mem_ball_self pos⟩] with x hx i
  exact sum_smul_eq_taylorPart (V := ⟨V, op⟩) pos
    (fun i x hx ↦ ((sub (tube hx)).1.1 i).contDiffWithinAt)
    (fun i j x hx ↦ ((sub (tube hx)).1.2 i j).contDiffAt.contDiffWithinAt)
    (fun s hs ↦ (hV hs).2) (fun i x hx ↦ (sub (tube hx)).2 i) i hx

/-- **The normalized fields do not depend on the gauge.** If two smooth matrices that are the
identity on the zero section take the fields `X₁, …, Xₖ` to fields with `[E, Yᵢ] = w Yᵢ`, where the
natural number `w` is the same for all `i`, then they give the same fields near the point
`(s₀, 0)`. -/
theorem eventually_sum_smul_eq_sum_smul (sX : ∀ i, SmoothNear (X i) (s₀, 0))
    {G G' : E × Coord c → Matrix (Fin k) (Fin k) ℝ} (sG : SmoothMatrix G (s₀, 0))
    (one : ∀ᶠ s in 𝓝 s₀, G (s, 0) = 1)
    (bracket : ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), ∀ i,
      lieBracket ℝ euler (fun z ↦ ∑ j, G z i j • X j z) x = (w : ℝ) • ∑ j, G x i j • X j x)
    (sG' : SmoothMatrix G' (s₀, 0)) (one' : ∀ᶠ s in 𝓝 s₀, G' (s, 0) = 1)
    (bracket' : ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), ∀ i,
      lieBracket ℝ euler (fun z ↦ ∑ j, G' z i j • X j z) x = (w : ℝ) • ∑ j, G' x i j • X j x) :
    ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), ∀ i, ∑ j, G x i j • X j x = ∑ j, G' x i j • X j x := by
  filter_upwards [eventually_sum_smul_eq_taylorPart sX sG one bracket,
    eventually_sum_smul_eq_taylorPart sX sG' one' bracket'] with x h h' i
  rw [h, h']

/-- Let `G` be a matrix of functions that is smooth near the point `p` and invertible at `p`. Then
the fields `Zᵢ = ∑ⱼ Gᵢⱼ Xⱼ` generate the same module as the fields `Xᵢ` at all points near `p`. -/
theorem eventually_generated_eq {Z : Fin k → E × Coord c → E × Coord c}
    {p : E × Coord c} {G : E × Coord c → Matrix (Fin k) (Fin k) ℝ} (sG : SmoothMatrix G p)
    (unit : IsUnit (G p)) (eq : ∀ᶠ x in 𝓝 p, ∀ i, ∑ j, G x i j • X j x = Z i x) :
    ∀ᶠ q in 𝓝 p, generated X q = generated Z q := by
  have ne : (G p).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
  have le : ∀ᶠ q in 𝓝 p, generated X q ≤ generated Z q := eventually_generated_le fun i ↦
    ⟨fun j x ↦ (G x)⁻¹ i j, sG.inv ne i, by
      filter_upwards [eq, sG.det.continuousAt.eventually_ne ne] with x hx ne
      simp only [← hx]
      exact eq_sum_inv_smul ne (fun j ↦ X j x) i⟩
  have ge : ∀ᶠ q in 𝓝 p, generated Z q ≤ generated X q := eventually_generated_le fun i ↦
    ⟨fun j x ↦ G x i j, sG i, eq.mono fun x hx ↦ (hx i).symm⟩
  filter_upwards [le, ge] with q h₁ h₂ using h₁.antisymm h₂

/-- **Prescribed equal weights** (Corollary 3.5 and the paragraph after it), with explicit
normalized fields. Near the point `(s₀, 0)` let `X₁, …, Xₖ` be smooth vector fields with
`[E, Xᵢ] = w Xᵢ + ∑ⱼ Cᵢⱼ Xⱼ`, where `w` is a natural number and the smooth functions `Cᵢⱼ` vanish on
the zero section. Let `Yᵢ` be the part of weight `w` of the Taylor expansion of `Xᵢ` along the zero
section. Then near this point

* there is an invertible smooth matrix `G`, equal to the identity on the zero section, such that
  `Yᵢ = ∑ⱼ Gᵢⱼ Xⱼ`;
* the fields `Yᵢ` are smooth and satisfy `[E, Yᵢ] = w Yᵢ`;
* the fields `Y₁, …, Yₖ` generate the same module as the fields `X₁, …, Xₖ`. -/
theorem prescribed_equal_euler_weights [FiniteDimensional ℝ E]
    (sX : ∀ i, SmoothNear (X i) (s₀, 0)) (w : ℕ)
    {C : E × Coord c → Matrix (Fin k) (Fin k) ℝ} (sC : SmoothMatrix C (s₀, 0))
    (zero : ∀ᶠ s in 𝓝 s₀, C (s, 0) = 0)
    (bracket : ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), ∀ i,
      lieBracket ℝ euler (X i) x = (w : ℝ) • X i x + ∑ j, C x i j • X j x) :
    (∃ G : E × Coord c → Matrix (Fin k) (Fin k) ℝ, SmoothMatrix G (s₀, 0) ∧
      (∀ᶠ s in 𝓝 s₀, G (s, 0) = 1) ∧ ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), IsUnit (G x) ∧
        ∀ i, taylorPart w (X i) x = ∑ j, G x i j • X j x) ∧
    (∀ i, SmoothNear (taylorPart w (X i)) (s₀, 0)) ∧
    (∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), ∀ i,
      lieBracket ℝ euler (taylorPart w (X i)) x = (w : ℝ) • taylorPart w (X i) x) ∧
    ∀ᶠ q in 𝓝 (s₀, (0 : Coord c)), generated X q = generated (fun i ↦ taylorPart w (X i)) q := by
  obtain ⟨G, sG, one, conclusion⟩ := prescribed_euler_weights sX (fun _ ↦ w) sC zero bracket
  have same := eventually_sum_smul_eq_taylorPart sX sG one (conclusion.mono fun x hx ↦ hx.2)
  have smooth (i : Fin k) : SmoothNear (taylorPart w (X i)) (s₀, 0) :=
    (SmoothNear.sum fun j _ ↦ (sG i j).smul (sX j)).congr
      (same.mono fun x hx ↦ (hx i).symm)
  refine ⟨⟨G, sG, one, ?_⟩, smooth, ?_,
    eventually_generated_eq sG conclusion.self_of_nhds.1 same⟩
  · filter_upwards [conclusion, same] with x h₁ h₂ using ⟨h₁.1, fun i ↦ (h₂ i).symm⟩
  · filter_upwards [eventually_all.mpr smooth] with x hx i
    exact (homogeneousField_taylorPart w (X i)).lieBracket_euler ((hx i).differentiableAt (by simp))

end Point

end Resolution
