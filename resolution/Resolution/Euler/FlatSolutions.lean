module

public import Resolution.Analysis.Annular
public import Resolution.Euler.Basic
import Resolution.Euler.Derivative
import Mathlib.Analysis.Calculus.Taylor
import Submersion.Interval.Slices
import all Resolution.Euler.Singular

/-!
# Flat solutions of regular-singular equations

Let `E = ∑ yⱼ ∂/∂yⱼ` be the Euler field in the normal variables `y` of a tube with the parameters
`s`, and let `L(s, y)` be a smooth family of linear maps of a Banach space. The equation
`E(u) = L u + f` is singular along the zero section `y = 0`. If `f` is smooth and normally flat,
this equation has exactly one normally flat smooth solution (`exists_flat_solution` and
`eq_zero_of_fderiv_euler_eq`). The domain is an open set whose fibres over the parameters are
star-shaped with respect to `0`, for example the product of an open set of parameters and a ball
for an arbitrary norm of the normal space. In the code `E` is the space of the parameters, and the
derivative `E(u)` at a point `x` is `fderiv ℝ u x (euler x)`. In one variable the equation without
`f` is `t u'(t) = L(t) u(t)`. Its only smooth solution on `[0, 1]` that is flat at `0` is zero
(`eq_zero_of_smul_derivWithin_eq`).

On the ray `t ↦ (s, t y)` the equation is `t k'(t) = L(s, t y) k(t) + f(s, t y)`. Let `n` be larger
than the norm of `L` on this ray. Then a solution with `k(t) = O(tⁿ⁺¹)` is unique. Because `f` is
flat, `f(s, t y) = tⁿ⁺¹ g(t)` with a continuous function `g`, and the solution is
`k(t) = tⁿ⁺¹ w(t)`, where `w` is the fixed point of the contraction that sends `w` to the mean
values `∫₀¹ rⁿ (L w + g)(r t) dr`. The fixed point depends smoothly on the point `(s, y)`. By the
uniqueness `u(s, y) = k(1)` does not depend on `n`, and `u(s, t y) = k(t)`. Therefore `u` is smooth
on the whole domain, and it is flat because `n` is arbitrary. The mean values of continuous
functions on `[0, 1]` and their norm are treated in `Resolution/Euler/Singular.lean`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff unitInterval

namespace Resolution

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {c : ℕ} {O : Set (E × Coord c)}

/-! ### Uniqueness in one variable -/

/-- Let `t k'(t) = A(t) k(t)` for `0 < t ≤ 1`, where the norm of `A(t)` is at most `C < n`. If
`k(t) = O(tⁿ⁺¹)`, then `k` vanishes. On the interval `[a, 1]` the norm of `k` is at most `S a tⁿ`
with a constant `S`, because this function grows faster; and `a` is arbitrarily small. -/
private theorem eq_zero_of_singular {k k' : ℝ → F} {A : ℝ → F →L[ℝ] F} {B C : ℝ} {n : ℕ}
    (der : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivWithinAt k (k' t) (Icc 0 1) t)
    (eq : ∀ t ∈ Ioc (0 : ℝ) 1, t • k' t = A t (k t)) (hA : ∀ t ∈ Ioc (0 : ℝ) 1, ‖A t‖ ≤ C)
    (lt : C < n) (bound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖k t‖ ≤ B * t ^ (n + 1)) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : k t = 0 := by
  let S := max B 1
  have pos : 0 < S := zero_lt_one.trans_le (le_max_right _ _)
  have barrier (a : ℝ) (ha : a ∈ Ioc 0 t) : ‖k t‖ ≤ S * a * t ^ n := by
    have sub : Icc a 1 ⊆ Ioc 0 1 := fun r hr ↦ ⟨ha.1.trans_le hr.1, hr.2⟩
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f' := k') (a := a) (b := 1)
      (B := fun r ↦ S * a * r ^ n) (B' := fun r ↦ S * a * (n * r ^ (n - 1)))
      (fun r hr ↦ (der r (sub hr)).continuousWithinAt.mono (Icc_subset_Icc_left ha.1.le))
      (fun r hr ↦ ?_) ?_ (fun r ↦ (hasDerivAt_pow n r).const_mul _) (fun r hr h ↦ ?_) ⟨ha.2, ht.2⟩
    · exact (der r (sub (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ha.1.le.trans hr.1, hr.2⟩)
    · have mem : a ∈ Ioc (0 : ℝ) 1 := ⟨ha.1, ha.2.trans ht.2⟩
      refine ((bound a mem).trans ?_).trans_eq (by ring : S * a ^ (n + 1) = S * a * a ^ n)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ha.1.le _)
    · have hr := sub (Ico_subset_Icc_self hr)
      have le : r * ‖k' r‖ ≤ C * (S * a * r ^ n) := by
        rw [← h, ← norm_smul_of_nonneg hr.1.le, eq r hr]
        exact (A r).le_of_opNorm_le (hA r hr) _
      have up : C * (S * a * r ^ n) < n * (S * a * r ^ n) :=
        mul_lt_mul_of_pos_right lt (mul_pos (mul_pos pos ha.1) (pow_pos hr.1 n))
      have power : (n : ℝ) * (S * a * r ^ n) = r * (S * a * (n * r ^ (n - 1))) := by
        cases n with
        | zero => simp
        | succ n => rw [Nat.add_sub_cancel, pow_succ]; ring
      exact lt_of_mul_lt_mul_left ((le.trans_lt up).trans_eq power) hr.1.le
  have lim : Tendsto (fun a : ℝ ↦ S * a * t ^ n) (𝓝[>] 0) (𝓝 0) := by
    have cont : Continuous fun a : ℝ ↦ S * a * t ^ n := by fun_prop
    simpa using (cont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact norm_le_zero_iff.mp
    (ge_of_tendsto lim (eventually_of_mem (Ioc_mem_nhdsGT ht.1) barrier))

/-- A smooth function on `[0, 1]` whose derivatives vanish at `0` is `O(tⁿ⁺¹)` for every `n`. -/
private theorem exists_norm_le_pow {k : ℝ → F} (hk : ContDiffOn ℝ ∞ k (Icc 0 1))
    (flat : ∀ j, iteratedDerivWithin j k (Icc 0 1) 0 = 0) (n : ℕ) :
    ∃ B, ∀ t ∈ Icc (0 : ℝ) 1, ‖k t‖ ≤ B * t ^ (n + 1) := by
  obtain ⟨B, hB⟩ := exists_taylor_mean_remainder_bound (n := n)
    (hk.of_le (by exact_mod_cast le_top))
  refine ⟨B, fun t ht ↦ ?_⟩
  simpa [taylor_within_apply, flat] using hB t ht

/-- **Uniqueness in one variable.** A smooth function on `[0, 1]` that is flat at `0` and satisfies
`t u'(t) = L(t) u(t)` with a continuous family `L` of linear maps vanishes. -/
theorem eq_zero_of_smul_derivWithin_eq {L : ℝ → F →L[ℝ] F} {u : ℝ → F}
    (hL : ContinuousOn L (Icc 0 1)) (hu : ContDiffOn ℝ ∞ u (Icc 0 1))
    (flat : ∀ n, iteratedDerivWithin n u (Icc 0 1) 0 = 0)
    (eq : ∀ t ∈ Icc (0 : ℝ) 1, t • derivWithin u (Icc 0 1) t = L t (u t)) :
    ∀ t ∈ Icc (0 : ℝ) 1, u t = 0 := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | pos
  · simpa using flat 0
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  obtain ⟨n, lt⟩ := exists_nat_gt C
  obtain ⟨B, hB⟩ := exists_norm_le_pow hu flat n
  have sub {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  exact eq_zero_of_singular
    (fun t ht ↦ (hu.differentiableOn (by simp) t (sub ht)).hasDerivWithinAt)
    (fun t ht ↦ eq t (sub ht)) (fun t ht ↦ hC t (sub ht)) lt (fun t ht ↦ hB t (sub ht))
    ⟨pos, ht.2⟩

/-! ### Flat functions on the rays -/

/-- All derivatives of a normally flat function on the rays `t ↦ (s, t y)` vanish at `t = 0`. -/
private theorem iteratedDeriv_ray {f : E × Coord c → F} {s : E} (hf : SmoothNear f (s, 0))
    (flat : NormallyFlatNear f (s, (0 : Coord c))) (y : Coord c) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ ↦ f (s, t • y)) 0 = 0 := by
  rw [iteratedDeriv_line (smoothNear_slice hf), flat.self_of_nhds rfl]
  rfl

/-- A smooth normally flat function is `O(tⁿ⁺¹)` on the rays `t ↦ (s, t y)`, for every `n`. -/
theorem exists_norm_ray_le (op : IsOpen O)
    (star : ∀ s, StarConvex ℝ (0 : Coord c) {y | (s, y) ∈ O}) {u : E × Coord c → F}
    (hu : ContDiffOn ℝ ∞ u O) (flat : ∀ s, (s, 0) ∈ O → NormallyFlatNear u (s, (0 : Coord c)))
    {x : E × Coord c} (hx : x ∈ O) (n : ℕ) :
    ∃ B, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (x.1, t • x.2)‖ ≤ B * t ^ (n + 1) := by
  have mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (x.1, t • x.2) ∈ O :=
    (star x.1).smul_mem hx ht.1 ht.2
  have left : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have zero : (x.1, (0 : Coord c)) ∈ O := by simpa using mem 0 left
  have smooth (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ ∞ (fun t : ℝ ↦ u (x.1, t • x.2)) t :=
    (hu.contDiffAt (op.mem_nhds (mem t ht))).comp t (by fun_prop)
  refine exists_norm_le_pow (fun t ht ↦ (smooth t ht).contDiffWithinAt) (fun j ↦ ?_) n
  rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
    ((smooth 0 left).of_le (by exact_mod_cast le_top)) left]
  exact iteratedDeriv_ray (.of_contDiffOn hu op zero) (flat x.1 zero) x.2 j

/-! ### Uniqueness on the tube -/

/-- A solution of `E(u) = L u` vanishes if for every `n` it is `O(tⁿ⁺¹)` on the rays
`t ↦ (s, t y)`. -/
theorem eq_zero_of_norm_ray_le (star : ∀ s, StarConvex ℝ (0 : Coord c) {y | (s, y) ∈ O})
    {L : E × Coord c → F →L[ℝ] F} {u : E × Coord c → F} (hL : ContinuousOn L O)
    (hu : ∀ x ∈ O, DifferentiableAt ℝ u x)
    (bound : ∀ x ∈ O, ∀ n : ℕ, ∃ B, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (x.1, t • x.2)‖ ≤ B * t ^ (n + 1))
    (eq : ∀ x ∈ O, fderiv ℝ u x (euler x) = L x (u x)) : ∀ x ∈ O, u x = 0 := by
  intro x hx
  have mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (x.1, t • x.2) ∈ O :=
    (star x.1).smul_mem hx ht.1 ht.2
  have cont : ContinuousOn (fun t : ℝ ↦ L (x.1, t • x.2)) (Icc 0 1) :=
    hL.comp (by fun_prop) mem
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  obtain ⟨n, lt⟩ := exists_nat_gt C
  obtain ⟨B, hB⟩ := bound x hx n
  have sub {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  have h := eq_zero_of_singular (k := fun t ↦ u (x.1, t • x.2))
    (k' := fun t ↦ fderiv ℝ u (x.1, t • x.2) (0, x.2)) (A := fun t ↦ L (x.1, t • x.2))
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ hC t (sub ht)) lt (fun t ht ↦ hB t (sub ht))
    (right_mem_Ioc.mpr zero_lt_one)
  · simpa using h
  · have line : HasDerivAt (fun t : ℝ ↦ (x.1, t • x.2)) (0, x.2) t :=
      (hasDerivAt_const t x.1).prodMk (by simpa using (hasDerivAt_id t).smul_const x.2)
    exact ((hu _ (mem t (sub ht))).hasFDerivAt.comp_hasDerivAt t line).hasDerivWithinAt
  · have point : euler (x.1, t • x.2) = t • ((0 : E), x.2) := by simp [euler]
    rw [← map_smul, ← point]
    exact eq _ (mem t (sub ht))

/-- **Uniqueness.** A normally flat smooth solution of `E(u) = L u`, where `L` is a continuous
family of linear maps, vanishes on every open set whose fibres over the parameters are star-shaped
with respect to `0`. -/
theorem eq_zero_of_fderiv_euler_eq (op : IsOpen O)
    (star : ∀ s, StarConvex ℝ (0 : Coord c) {y | (s, y) ∈ O}) {L : E × Coord c → F →L[ℝ] F}
    {u : E × Coord c → F} (hL : ContinuousOn L O) (hu : ContDiffOn ℝ ∞ u O)
    (flat : ∀ s, (s, 0) ∈ O → NormallyFlatNear u (s, (0 : Coord c)))
    (eq : ∀ x ∈ O, fderiv ℝ u x (euler x) = L x (u x)) : ∀ x ∈ O, u x = 0 :=
  eq_zero_of_norm_ray_le star hL
    (fun x hx ↦ (hu.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
    (fun _ hx ↦ exists_norm_ray_le op star hu flat hx) eq

/-! ### Solutions on `[0, 1]` -/

/-- `k` is a solution of `t k'(t) = A(t) k(t) + b(t)` on `[0, 1]` with `k(t) = O(tⁿ⁺¹)`, where `n`
is larger than the norm of `A`. -/
private structure IsSmallSolution (A : ℝ → F →L[ℝ] F) (b : ℝ → F) (n : ℕ) (k : ℝ → F) : Prop where
  /-- The norm of `A` has an upper bound less than `n`. -/
  small : ∃ C < (n : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ‖A t‖ ≤ C
  /-- The function `k` is `O(tⁿ⁺¹)`. -/
  bound : ∃ B, ∀ t ∈ Icc (0 : ℝ) 1, ‖k t‖ ≤ B * t ^ (n + 1)
  /-- The function `k` is differentiable and solves the equation. -/
  solves : ∃ k' : ℝ → F, ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt k (k' t) (Icc 0 1) t ∧ t • k' t = A t (k t) + b t

namespace IsSmallSolution

variable {A : ℝ → F →L[ℝ] F} {b k l : ℝ → F} {m n : ℕ} {t : ℝ}

/-- The solution is unique, also if the growth conditions have different orders. -/
private theorem unique (hk : IsSmallSolution A b n k) (hl : IsSmallSolution A b m l)
    (ht : t ∈ Icc (0 : ℝ) 1) : k t = l t := by
  wlog le : n ≤ m generalizing n m k l
  · exact (this hl hk (le_of_not_ge le)).symm
  obtain ⟨C, lt, hC⟩ := hk.small
  obtain ⟨B₁, h₁⟩ := hk.bound
  obtain ⟨B₂, h₂⟩ := hl.bound
  obtain ⟨k', hk'⟩ := hk.solves
  obtain ⟨l', hl'⟩ := hl.solves
  rcases ht.1.eq_or_lt with rfl | pos
  · have e₁ := h₁ 0 ht
    have e₂ := h₂ 0 ht
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
      mul_zero, norm_le_zero_iff] at e₁ e₂
    rw [e₁, e₂]
  have sub {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  refine sub_eq_zero.mp (eq_zero_of_singular (k := fun t ↦ k t - l t) (k' := fun t ↦ k' t - l' t)
    (A := A) (B := B₁ + |B₂|) (fun t ht ↦ (hk' t (sub ht)).1.sub (hl' t (sub ht)).1)
    (fun t ht ↦ ?_) (fun t ht ↦ hC t (sub ht)) lt (fun t ht ↦ ?_) ⟨pos, ht.2⟩)
  · rw [smul_sub, (hk' t (sub ht)).2, (hl' t (sub ht)).2, map_sub, add_sub_add_right_eq_sub]
  · rw [add_mul]
    refine (norm_sub_le _ _).trans (add_le_add (h₁ t (sub ht)) ((h₂ t (sub ht)).trans ?_))
    exact mul_le_mul (le_abs_self _) (pow_le_pow_of_le_one ht.1.le ht.2 (by lia))
      (pow_nonneg ht.1.le _) (abs_nonneg _)

/-- If `k(r)` is a solution, then so is `k(r t)` for the coefficients `A(r t)` and `b(r t)`. -/
private theorem comp_mul (hk : IsSmallSolution A b n k) (ht : t ∈ Icc (0 : ℝ) 1) :
    IsSmallSolution (fun r ↦ A (r * t)) (fun r ↦ b (r * t)) n fun r ↦ k (r * t) := by
  have mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : r * t ∈ Icc (0 : ℝ) 1 := unitInterval.mul_mem hr ht
  obtain ⟨C, lt, hC⟩ := hk.small
  obtain ⟨B, hB⟩ := hk.bound
  obtain ⟨k', hk'⟩ := hk.solves
  refine ⟨⟨C, lt, fun r hr ↦ hC _ (mem hr)⟩, ⟨B * t ^ (n + 1), fun r hr ↦ ?_⟩,
    fun r ↦ t • k' (r * t), fun r hr ↦ ⟨?_, ?_⟩⟩
  · exact (hB _ (mem hr)).trans_eq (by rw [mul_pow]; ring)
  · exact (hk' _ (mem hr)).1.scomp r
      (by simpa using ((hasDerivAt_id r).mul_const t).hasDerivWithinAt) fun r hr ↦ mem hr
  · rw [smul_smul]
    exact (hk' _ (mem hr)).2

end IsSmallSolution

/-- The integrand `τⁿ f(τ)` is continuous. -/
private theorem continuous_pow_smul (n : ℕ) (f : C(I, F)) :
    Continuous fun τ : ℝ ↦ τ ^ n • IccExtend zero_le_one f τ :=
  (continuous_pow n).smul (f.continuous.Icc_extend' (h := zero_le_one))

/-- The product of `tⁿ⁺¹` and the mean value of `f` at `t` is the integral of `τⁿ f(τ)` from `0` to
`t`. -/
private theorem pow_smul_average (n : ℕ) (f : C(I, F)) (t : I) :
    (t : ℝ) ^ (n + 1) • average n f t = ∫ τ in (0 : ℝ)..t, τ ^ n • IccExtend zero_le_one f τ := by
  have h := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
    (fun τ ↦ τ ^ n • IccExtend zero_le_one f τ) (t : ℝ)
  rw [zero_mul, one_mul] at h
  rw [← h, average_apply, pow_succ', mul_smul, ← intervalIntegral.integral_smul]
  refine congrArg ((t : ℝ) • ·) (intervalIntegral.integral_congr fun r _ ↦ ?_)
  simp only [mul_pow, mul_comm (r ^ n), mul_smul]

/-- Let `b(t) = tⁿ⁺¹ g(t)`. A fixed point `w` of the contraction `w ↦ average n (A w + g)` gives the
solution `tⁿ⁺¹ w(t)`. -/
private theorem isSmallSolution_of_fixed [CompleteSpace F] {A : ℝ → F →L[ℝ] F} {b : ℝ → F} {n : ℕ}
    {a : C(I, F →L[ℝ] F)} {g w : C(I, F)} (hA : ∀ t : I, a t = A t)
    (hb : ∀ t : I, b t = (t : ℝ) ^ (n + 1) • g t) (lt : ‖a‖ < n)
    (fixed : w = average n (multiply a w + g)) :
    IsSmallSolution A b n fun t ↦ t ^ (n + 1) • IccExtend zero_le_one w t := by
  let h := multiply a w + g
  have integral (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t ^ (n + 1) • IccExtend zero_le_one w t =
      ∫ τ in (0 : ℝ)..t, τ ^ n • IccExtend zero_le_one h τ := by
    rw [IccExtend_of_mem zero_le_one w ht, ← pow_smul_average n h ⟨t, ht⟩, ← fixed]
  refine ⟨⟨‖a‖, lt, fun t ht ↦ ?_⟩, ⟨‖w‖, fun t ht ↦ ?_⟩,
    fun t ↦ t ^ n • IccExtend zero_le_one h t, fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact (congrArg norm (hA ⟨t, ht⟩)).symm.trans_le (a.norm_coe_le_norm _)
  · rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht.1 _), mul_comm]
    exact mul_le_mul_of_nonneg_right (w.norm_coe_le_norm _) (pow_nonneg ht.1 _)
  · exact ((continuous_pow_smul n h).integral_hasStrictDerivAt 0
      t).hasDerivAt.hasDerivWithinAt.congr_of_mem integral ht
  · change t • t ^ n • IccExtend zero_le_one h t = _
    rw [IccExtend_of_mem zero_le_one w ht, IccExtend_of_mem zero_le_one h ht, hb ⟨t, ht⟩,
      ← hA ⟨t, ht⟩, map_smul, ← smul_add, smul_smul, ← pow_succ']
    rfl

/-! ### Smooth families of solutions -/

/-- The map `(t, (s, y)) ↦ (s, t y)` is smooth. -/
private theorem contDiff_ray :
    ContDiff ℝ ∞ fun z : ℝ × (E × Coord c) ↦ (z.2.1, z.1 • z.2.2) := by
  fun_prop

/-- Let `x₀` be a point of an open set `O` with star-shaped fibres. Then there are neighborhoods `T`
of `[0, 1]` and `Y` of `x₀` such that `(s, t y)` belongs to `O` for all `t ∈ T` and `(s, y) ∈ Y`. -/
private theorem exists_tube (op : IsOpen O)
    (star : ∀ s, StarConvex ℝ (0 : Coord c) {y | (s, y) ∈ O}) {x₀ : E × Coord c} (hx : x₀ ∈ O) :
    ∃ (T : Set ℝ) (Y : Set (E × Coord c)), IsOpen T ∧ IsOpen Y ∧ Icc 0 1 ⊆ T ∧ x₀ ∈ Y ∧
      MapsTo (fun z : ℝ × (E × Coord c) ↦ (z.2.1, z.1 • z.2.2)) (T ×ˢ Y) O := by
  have sub : Icc (0 : ℝ) 1 ×ˢ {x₀} ⊆
      (fun z : ℝ × (E × Coord c) ↦ (z.2.1, z.1 • z.2.2)) ⁻¹' O := by
    rintro ⟨t, x⟩ ⟨ht, rfl⟩
    exact (star x.1).smul_mem hx ht.1 ht.2
  obtain ⟨T, Y, oT, oY, sT, sY, h⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    (op.preimage contDiff_ray.continuous) sub
  exact ⟨T, Y, oT, oY, sT, sY rfl, h⟩

/-- **Division by powers of `t`.** Let all derivatives of `t ↦ b(t, x)` vanish at `t = 0`.
Then `b(t, x) = tⁿ g(x)(t)` with a smooth family `g` of continuous functions on `[0, 1]`. -/
private theorem exists_pow_smul_eq [CompleteSpace F] {T : Set ℝ} {Y : Set E} (oT : IsOpen T)
    (oY : IsOpen Y) (sub : Icc 0 1 ⊆ T) {b : ℝ × E → F} (hb : ContDiffOn ℝ ∞ b (T ×ˢ Y))
    (flat : ∀ x ∈ Y, ∀ j, iteratedDeriv j (fun t ↦ b (t, x)) 0 = 0) (n : ℕ) :
    ∃ g : E → C(I, F), ContDiffOn ℝ ∞ g Y ∧
      ∀ x ∈ Y, ∀ t : I, b (t, x) = (t : ℝ) ^ n • g x t := by
  induction n generalizing b with
  | zero =>
    obtain ⟨g, sg, eq⟩ := Submersion.Interval.smooth_slices oT oY hb continuous_subtypeVal
      fun t : I ↦ sub t.2
    exact ⟨g, sg, fun x hx t ↦ by rw [pow_zero, one_smul, eq x hx]⟩
  | succ n ih =>
    let b' (z : ℝ × E) : F := fderiv ℝ b z (1, 0)
    have sb' : ContDiffOn ℝ ∞ b' (T ×ˢ Y) :=
      (hb.fderiv_of_isOpen (oT.prod oY) (by simp)).clm_apply contDiffOn_const
    have der {x : E} (hx : x ∈ Y) {t : ℝ} (ht : t ∈ T) :
        HasDerivAt (fun t ↦ b (t, x)) (b' (t, x)) t :=
      ((hb.contDiffAt ((oT.prod oY).mem_nhds ⟨ht, hx⟩)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    obtain ⟨g, sg, eq⟩ := ih sb' fun x hx j ↦ by
      have same : deriv (fun t ↦ b (t, x)) =ᶠ[𝓝 0] fun t ↦ b' (t, x) :=
        eventually_of_mem (oT.mem_nhds (sub (left_mem_Icc.mpr zero_le_one))) fun t ht ↦
          (der hx ht).deriv
      rw [← same.iteratedDeriv_eq, ← iteratedDeriv_succ']
      exact flat x hx (j + 1)
    have mean : ContDiff ℝ ∞ (average n : C(I, F) →L[ℝ] C(I, F)) :=
      ContinuousLinearMap.contDiff _
    refine ⟨fun x ↦ average n (g x), mean.comp_contDiffOn sg, fun x hx t ↦ ?_⟩
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (f := fun t ↦ b (t, x)) (f' := fun τ ↦ τ ^ n • IccExtend zero_le_one (g x) τ)
      (fun τ hτ ↦ ?_) ((continuous_pow_smul n (g x)).intervalIntegrable _ _)
    · have zero : b (0, x) = 0 := flat x hx 0
      rw [pow_smul_average, ftc, zero, sub_zero]
    · rw [uIcc_of_le t.2.1] at hτ
      have mem : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans t.2.2⟩
      rw [IccExtend_of_mem zero_le_one _ mem, ← eq x hx ⟨τ, mem⟩]
      exact der hx (sub mem)

/-- The fixed point of the contraction `w ↦ average n (A w + g)` depends smoothly on `A` and `g`. -/
private theorem exists_smooth_fixed_point [CompleteSpace F] {A : E → C(I, F →L[ℝ] F)}
    {g : E → C(I, F)} {x₀ : E} {n : ℕ} (hA : ContDiffAt ℝ ∞ A x₀) (hg : ContDiffAt ℝ ∞ g x₀)
    (lt : ‖A x₀‖ < n + 1) :
    ∃ W : E → C(I, F), ContDiffAt ℝ ∞ W x₀ ∧
      ∀ᶠ x in 𝓝 x₀, W x = average n (multiply (A x) (W x) + g x) := by
  refine ⟨fun x ↦ Ring.inverse (1 - (average n).comp (multiply (A x))) (average n (g x)),
    (contDiffAt_inverse_average hA lt).clm_apply (contDiffAt_const.clm_apply hg), ?_⟩
  filter_upwards [hA.continuousAt.norm.eventually_lt_const lt] with x hx
  have unit : IsUnit (1 - (average n).comp (multiply (A x))) :=
    isUnit_one_sub_of_norm_lt_one (norm_average_comp_multiply_lt_one hx)
  have h := DFunLike.congr_fun (Ring.mul_inverse_cancel _ unit) (average n (g x))
  rw [map_add]
  exact sub_eq_iff_eq_add'.mp h

/-- **Solutions near a point.** For all large `n` the solutions on the rays through the points
`(s, y)` near `x₀` are `tⁿ⁺¹ W(s, y)(t)` with a smooth family `W` of continuous functions on
`[0, 1]`. -/
private theorem exists_smallSolution [CompleteSpace F] (op : IsOpen O)
    (star : ∀ s, StarConvex ℝ (0 : Coord c) {y | (s, y) ∈ O}) {L : E × Coord c → F →L[ℝ] F}
    {f : E × Coord c → F} (hL : ContDiffOn ℝ ∞ L O) (hf : ContDiffOn ℝ ∞ f O)
    (flat : ∀ s, (s, 0) ∈ O → NormallyFlatNear f (s, (0 : Coord c))) {x₀ : E × Coord c}
    (hx₀ : x₀ ∈ O) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ W : E × Coord c → C(I, F), ContDiffAt ℝ ∞ W x₀ ∧
      ∀ᶠ x in 𝓝 x₀, IsSmallSolution (fun t ↦ L (x.1, t • x.2)) (fun t ↦ f (x.1, t • x.2)) n
        fun t ↦ t ^ (n + 1) • IccExtend zero_le_one (W x) t := by
  obtain ⟨T, Y, oT, oY, sT, mem, maps⟩ := exists_tube op star hx₀
  have zero {x : E × Coord c} (hx : x ∈ Y) : (x.1, (0 : Coord c)) ∈ O := by
    simpa using maps (mk_mem_prod (sT (left_mem_Icc.mpr zero_le_one)) hx)
  obtain ⟨A, sA, hA⟩ := Submersion.Interval.smooth_slices oT oY
    (hL.comp contDiff_ray.contDiffOn maps) continuous_subtypeVal fun t : I ↦ sT t.2
  obtain ⟨n₀, lt⟩ := exists_nat_gt ‖A x₀‖
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨g, sg, hg⟩ := exists_pow_smul_eq oT oY sT (hf.comp contDiff_ray.contDiffOn maps)
    (fun x hx j ↦ iteratedDeriv_ray (.of_contDiffOn hf op (zero hx)) (flat x.1 (zero hx)) x.2 j)
    (n + 1)
  have small : ‖A x₀‖ < n := lt.trans_le (by exact_mod_cast hn)
  have cA : ContDiffAt ℝ ∞ A x₀ := sA.contDiffAt (oY.mem_nhds mem)
  obtain ⟨W, sW, fixed⟩ := exists_smooth_fixed_point (n := n) cA
    (sg.contDiffAt (oY.mem_nhds mem)) (small.trans (lt_add_one _))
  refine ⟨W, sW, ?_⟩
  filter_upwards [fixed, oY.mem_nhds mem, cA.continuousAt.norm.eventually_lt_const small]
    with x hx hY lt using isSmallSolution_of_fixed (hA x hY) (hg x hY) lt hx

/-! ### Existence on the tube -/

/-- **Flatness by scaling.** If `φ(t y) = tⁿ⁺¹ W(y)(t)` with a smooth family `W` of continuous
functions on `[0, 1]`, then the derivatives of `φ` at `0` up to the order `n` vanish: the derivative
of order `j` is multiplied by `tʲ` on the left side, and it is `O(tⁿ⁺¹)` on the right side. -/
private theorem iteratedFDeriv_eq_zero_of_scaling {φ : E → F} {W : E → C(I, F)} {j n : ℕ}
    (le : j ≤ n) (hW : ContDiffAt ℝ ∞ W 0)
    (eq : ∀ᶠ y in 𝓝 0, ∀ t : I, φ ((t : ℝ) • y) = (t : ℝ) ^ (n + 1) • W y t) :
    iteratedFDeriv ℝ j φ 0 = 0 := by
  ext v
  let w : C(I, F) := iteratedFDeriv ℝ j W 0 v
  have value (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      t ^ j • iteratedFDeriv ℝ j φ 0 v = t ^ (n + 1) • w ⟨t, ht.1.le, ht.2⟩ := by
    let τ : I := ⟨t, ht.1.le, ht.2⟩
    let g : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 t ht.1.ne')
    have left : iteratedFDeriv ℝ j (φ ∘ g) 0 =
        (iteratedFDeriv ℝ j φ (g 0)).compContinuousLinearMap fun _ ↦ g := by
      simpa only [preimage_univ, iteratedFDerivWithin_univ] using
        g.iteratedFDerivWithin_comp_right φ uniqueDiffOn_univ (mem_univ (g 0)) j
    let e : C(I, F) →L[ℝ] F := t ^ (n + 1) • ContinuousMap.evalCLM ℝ τ
    have right : iteratedFDeriv ℝ j (e ∘ W) 0 =
        e.compContinuousMultilinearMap (iteratedFDeriv ℝ j W 0) :=
      e.iteratedFDeriv_comp_left hW (by simp)
    have same : φ ∘ g =ᶠ[𝓝 0] e ∘ W := eq.mono fun y h ↦ h τ
    have h := DFunLike.congr_fun (left.symm.trans
      (((same.iteratedFDeriv ℝ j).eq_of_nhds).trans right)) v
    have scale : iteratedFDeriv ℝ j φ 0 (fun i ↦ t • v i) = t ^ j • iteratedFDeriv ℝ j φ 0 v := by
      rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [map_zero] at h
    exact scale.symm.trans h
  have bound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖iteratedFDeriv ℝ j φ 0 v‖ ≤ t * ‖w‖ := by
    intro t ht
    have power : 0 < t ^ j := pow_pos ht.1 j
    refine le_of_mul_le_mul_left ?_ power
    calc t ^ j * ‖iteratedFDeriv ℝ j φ 0 v‖ = ‖t ^ j • iteratedFDeriv ℝ j φ 0 v‖ :=
          (norm_smul_of_nonneg power.le _).symm
      _ = t ^ (n + 1) * ‖w ⟨t, ht.1.le, ht.2⟩‖ := by
          rw [value t ht, norm_smul_of_nonneg (pow_nonneg ht.1.le _)]
      _ ≤ t ^ (j + 1) * ‖w‖ := mul_le_mul (pow_le_pow_of_le_one ht.1.le ht.2 (by lia))
          (w.norm_coe_le_norm _) (norm_nonneg _) (pow_nonneg ht.1.le _)
      _ = t ^ j * (t * ‖w‖) := by ring
  have lim : Tendsto (fun t : ℝ ↦ t * ‖w‖) (𝓝[>] 0) (𝓝 0) := by
    have cont : Continuous fun t : ℝ ↦ t * ‖w‖ := by fun_prop
    simpa using (cont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact norm_le_zero_iff.mp
    (ge_of_tendsto lim (eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) bound))

/-- **Regular-singular equations with a flat right side.** Let `O` be an open set of points `(s, y)`
whose fibres over the parameters `s` are star-shaped with respect to `0`. For a smooth family `L` of
linear maps of a Banach space and a smooth normally flat function `f` on `O`, the equation
`E(u) = L u + f` with the Euler field `E` has a smooth normally flat solution on `O`. By
`eq_zero_of_fderiv_euler_eq` there is only one such solution. -/
theorem exists_flat_solution [CompleteSpace F] (op : IsOpen O)
    (star : ∀ s, StarConvex ℝ (0 : Coord c) {y | (s, y) ∈ O}) {L : E × Coord c → F →L[ℝ] F}
    {f : E × Coord c → F} (hL : ContDiffOn ℝ ∞ L O) (hf : ContDiffOn ℝ ∞ f O)
    (flat : ∀ s, (s, 0) ∈ O → NormallyFlatNear f (s, (0 : Coord c))) :
    ∃ u : E × Coord c → F, ContDiffOn ℝ ∞ u O ∧
      (∀ s, (s, 0) ∈ O → NormallyFlatNear u (s, (0 : Coord c))) ∧
        ∀ x ∈ O, fderiv ℝ u x (euler x) = L x (u x) + f x := by
  have loc (x : E × Coord c) (hx : x ∈ O) := exists_smallSolution op star hL hf flat hx
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  let A (x : E × Coord c) (t : ℝ) : F →L[ℝ] F := L (x.1, t • x.2)
  let b (x : E × Coord c) (t : ℝ) : F := f (x.1, t • x.2)
  -- `u(s, y)` is the value at `1` of the solution on the ray through `(s, y)`
  have ray (x : E × Coord c) : ∃ v : F, x ∈ O →
      ∃ (n : ℕ) (k : ℝ → F), IsSmallSolution (A x) (b x) n k ∧ k 1 = v := by
    by_cases hx : x ∈ O
    · obtain ⟨n₀, h⟩ := loc x hx
      obtain ⟨W, -, near⟩ := h n₀ le_rfl
      exact ⟨_, fun _ ↦ ⟨n₀, _, near.self_of_nhds, rfl⟩⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose u hu using ray
  -- the restriction of `u` to a ray is the solution on this ray
  have key {x : E × Coord c} (hx : x ∈ O) {n : ℕ} {k : ℝ → F}
      (hk : IsSmallSolution (A x) (b x) n k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      u (x.1, t • x.2) = k t := by
    obtain ⟨m, l, hl, eq⟩ := hu (x.1, t • x.2) ((star x.1).smul_mem hx ht.1 ht.2)
    have scaled : IsSmallSolution (A (x.1, t • x.2)) (b (x.1, t • x.2)) n fun r ↦ k (r * t) := by
      simpa only [A, b, smul_smul] using hk.comp_mul ht
    rw [← eq, hl.unique scaled one, one_mul]
  have key_one {x : E × Coord c} (hx : x ∈ O) {n : ℕ} {k : ℝ → F}
      (hk : IsSmallSolution (A x) (b x) n k) : u x = k 1 := by
    simpa using key hx hk one
  have smooth (x : E × Coord c) (hx : x ∈ O) : ContDiffAt ℝ ∞ u x := by
    obtain ⟨n₀, h⟩ := loc x hx
    obtain ⟨W, sW, near⟩ := h n₀ le_rfl
    have value : ContDiffAt ℝ ∞ (fun x ↦ ContinuousMap.evalCLM ℝ (1 : I) (W x)) x :=
      contDiffAt_const.clm_apply sW
    refine value.congr_of_eventuallyEq ?_
    filter_upwards [near, op.mem_nhds hx] with z hz memz
    rw [key_one memz hz, one_pow, one_smul, IccExtend_of_mem zero_le_one (W z) one]
    rfl
  refine ⟨u, fun x hx ↦ (smooth x hx).contDiffWithinAt, fun s hs ↦ ?_, fun x hx ↦ ?_⟩
  · filter_upwards [op.mem_nhds hs] with x hx zero j
    have mem : (x.1, (0 : Coord c)) ∈ O := by rwa [← zero]
    obtain ⟨n₀, h⟩ := loc _ mem
    obtain ⟨W, sW, near⟩ := h (max n₀ j) (le_max_left _ _)
    have line : ContDiffAt ℝ ∞ (fun y : Coord c ↦ (x.1, y)) 0 := by fun_prop
    refine iteratedFDeriv_eq_zero_of_scaling (W := fun y ↦ W (x.1, y)) (le_max_right n₀ j)
      (sW.comp (0 : Coord c) line) ?_
    filter_upwards [line.continuousAt.eventually (near.and (op.mem_nhds mem))] with y hy t
    exact (key hy.2 hy.1 t.2).trans (by rw [IccExtend_val])
  · obtain ⟨n₀, h⟩ := loc x hx
    obtain ⟨W, -, near⟩ := h n₀ le_rfl
    have hk := near.self_of_nhds
    obtain ⟨k', hk'⟩ := hk.solves
    have left := (hasDerivAt_dilation
      ((smooth x hx).differentiableAt (by simp))).hasDerivWithinAt (s := Icc 0 1)
    have right := (hk' 1 one).1.congr_of_mem (fun t ht ↦ key hx hk ht) one
    rw [(uniqueDiffOn_Icc_zero_one 1 one).eq_deriv _ left right, key_one hx hk]
    simpa using (hk' 1 one).2

end Resolution
