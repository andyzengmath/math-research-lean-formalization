module

public import Resolution.Monics.Continuous
public import Resolution.Analysis.Hadamard
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.RingTheory.Finiteness.Prod

/-!
# Separated smooth monics

For smooth functions `P` and `Q`, monic along two directions and each constant in the direction of
the other, every smooth relation `P α + Q β = 0` is a smooth multiple of `(-Q, P)`. For monic
polynomials in two separate variables whose coefficients depend smoothly on a common parameter in an
open subset of a vector space, this is Theorem A.1 of the paper over a chart. The theorem over a
manifold is `separated_smooth_monics` in `Resolution/Monics/Manifold.lean`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace Resolution

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {u v : X}
  {P Q α β : X → ℝ}

/-- A function whose difference quotients in every direction extend continuously to step zero is
differentiable. -/
private theorem differentiable_of_continuous_slope {W : X → ℝ} {D : X → X × ℝ → ℝ}
    (cont : ∀ e, Continuous (D e)) (slope : ∀ e x t, W (x + t • e) - W x = t * D e (x, t)) :
    Differentiable ℝ W := by
  intro x
  let b := Module.finBasis ℝ X
  let c := fun i ↦ (b.coord i).toContinuousLinearMap
  have key : ∀ s : Finset (Fin (Module.finrank ℝ X)),
      (fun h : X ↦ W (x + ∑ i ∈ s, c i h • b i) - W x - ∑ i ∈ s, c i h * D (b i) (x, 0))
        =o[𝓝 0] fun h ↦ h := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have small : (fun h : X ↦ D (b j) (x + ∑ i ∈ s, c i h • b i, c j h) - D (b j) (x, 0))
          =o[𝓝 0] fun _ ↦ (1 : ℝ) := by
        rw [Asymptotics.isLittleO_one_iff]
        have cts : Continuous fun h : X ↦
            D (b j) (x + ∑ i ∈ s, c i h • b i, c j h) - D (b j) (x, 0) := by
          have := cont (b j)
          fun_prop
        simpa using cts.tendsto 0
      have step := ((c j).isBigO_id (𝓝 0)).norm_right.mul_isLittleO small
      simp only [mul_one] at step
      refine (ih.add step.of_norm_right).congr_left fun h ↦ ?_
      have := slope (b j) (x + ∑ i ∈ s, c i h • b i) (c j h)
      rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (c j h • b j), ← add_assoc]
      linear_combination -this
  refine ⟨∑ i, D (b i) (x, 0) • c i, hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_⟩
  refine (key Finset.univ).congr_left fun h ↦ ?_
  have : ∑ i, c i h • b i = h := b.sum_repr h
  simp [this, mul_comm]

omit [FiniteDimensional ℝ X] in
/-- Continuous functions that agree after multiplication by a monic function are equal. -/
private theorem eq_of_monicAlong_mul_eq {d : ℕ} (h : MonicAlong u d P) {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (eq : ∀ x, P x * f x = P x * g x) : f = g :=
  hf.ext_on h.dense hg fun x hx ↦ mul_left_cancel₀ hx (eq x)

omit [FiniteDimensional ℝ X] in
/-- The coordinate of the second factor is monic. -/
private theorem monicAlong_snd : MonicAlong ((0 : X), (1 : ℝ)) 1 fun z : X × ℝ ↦ z.2 :=
  fun z ↦ ⟨Polynomial.X + Polynomial.C z.2, Polynomial.monic_X_add_C _,
    Polynomial.natDegree_X_add_C _, fun t ↦ by simp [add_comm]⟩

omit [FiniteDimensional ℝ X] in
/-- The products `P x * P (x + t • e)` and `Q x * Q (x + t • e)` are separated monics on `X × ℝ`. -/
private theorem SeparatedMonics.shift (h : SeparatedMonics u v P Q) (e : X) :
    SeparatedMonics (X := X × ℝ) (u, 0) (v, 0) (fun z ↦ P z.1 * P (z.1 + z.2 • e))
      fun z ↦ Q z.1 * Q (z.1 + z.2 • e) := by
  obtain ⟨d, hd⟩ := h.monic_left
  obtain ⟨d', hd'⟩ := h.monic_right
  have sP := h.smooth_left
  have sQ := h.smooth_right
  have move : ∀ (w : X) (z : X × ℝ) (t : ℝ),
      (z + t • (w, (0 : ℝ))).1 + (z + t • (w, (0 : ℝ))).2 • e = z.1 + z.2 • e + t • w := by
    intro w z t
    simp [add_right_comm]
  refine ⟨by fun_prop, by fun_prop, ⟨d + d, ?_⟩, ⟨d' + d', ?_⟩, fun z t ↦ ?_, fun z t ↦ ?_⟩
  · refine MonicAlong.mul (fun z ↦ hd z.1) fun z ↦ ?_
    simpa only [move] using hd (z.1 + z.2 • e)
  · refine MonicAlong.mul (fun z ↦ hd' z.1) fun z ↦ ?_
    simpa only [move] using hd' (z.1 + z.2 • e)
  · simp only [move, h.constant_left _ t]
    exact congrArg (· * _) (h.constant_left z.1 t)
  · simp only [move, h.constant_right _ t]
    exact congrArg (· * _) (h.constant_right z.1 t)

/-- The difference quotients in the direction `e` of a continuous quotient of smooth functions
extend continuously to step zero, and their values at step zero are again a continuous quotient of
smooth functions, for the squares of the monics. -/
private theorem exists_continuous_slope (h : SeparatedMonics u v P Q) (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) {W : X → ℝ} (hW : Continuous W)
    (eq : ∀ x, β x = P x * W x ∧ α x = -(Q x * W x)) (e : X) :
    ∃ (D : X × ℝ → ℝ) (α' β' : X → ℝ), Continuous D ∧
      (∀ x t, W (x + t • e) - W x = t * D (x, t)) ∧ ContDiff ℝ ∞ α' ∧ ContDiff ℝ ∞ β' ∧
        ∀ x, β' x = P x * P x * D (x, 0) ∧ α' x = -(Q x * Q x * D (x, 0)) := by
  have h' := h.shift e
  obtain ⟨d, hd⟩ := h'.monic_left
  have sP := h.smooth_left
  have sQ := h.smooth_right
  obtain ⟨A, sA, hA⟩ := exists_smooth_div
    (N := fun z : X × ℝ ↦ α (z.1 + z.2 • e) * Q z.1 - α z.1 * Q (z.1 + z.2 • e))
    (by fun_prop) (by simp)
  obtain ⟨B, sB, hB⟩ := exists_smooth_div
    (N := fun z : X × ℝ ↦ β (z.1 + z.2 • e) * P z.1 - β z.1 * P (z.1 + z.2 • e))
    (by fun_prop) (by simp)
  simp only [smul_eq_mul] at hA hB
  have rel : (fun z : X × ℝ ↦
      P z.1 * P (z.1 + z.2 • e) * A z + Q z.1 * Q (z.1 + z.2 • e) * B z) = fun _ ↦ 0 := by
    refine eq_of_monicAlong_mul_eq monicAlong_snd (by fun_prop) (by fun_prop) fun z ↦ ?_
    have a := hA z.1 z.2
    have b := hB z.1 z.2
    simp only [(eq _).1, (eq _).2, Prod.mk.eta] at a b
    linear_combination -(P z.1 * P (z.1 + z.2 • e)) * a - Q z.1 * Q (z.1 + z.2 • e) * b
  obtain ⟨D, cD, hD⟩ := exists_continuous_quotient h' sA sB (congrFun rel)
  have slope : (fun z : X × ℝ ↦ W (z.1 + z.2 • e) - W z.1) = fun z ↦ z.2 * D z := by
    refine eq_of_monicAlong_mul_eq hd (by fun_prop) (by fun_prop) fun z ↦ ?_
    have b := hB z.1 z.2
    simp only [(eq _).1, Prod.mk.eta, (hD z).1] at b
    linear_combination b
  refine ⟨D, fun x ↦ A (x, 0), fun x ↦ B (x, 0), cD, fun x t ↦ congrFun slope (x, t),
    by fun_prop, by fun_prop, fun x ↦ ?_⟩
  simpa using hD (x, 0)

/-- A continuous quotient of smooth functions by separated monics has continuous derivatives of
every finite order. -/
private theorem contDiff_nat_of_quotient (n : ℕ) : ∀ {P Q α β W : X → ℝ},
    SeparatedMonics u v P Q → ContDiff ℝ ∞ α → ContDiff ℝ ∞ β → Continuous W →
      (∀ x, β x = P x * W x ∧ α x = -(Q x * W x)) → ContDiff ℝ n W := by
  induction n with
  | zero => exact fun _ _ _ hW _ ↦ contDiff_zero.mpr hW
  | succ n ih =>
    intro P Q α β W h hα hβ hW eq
    choose D α' β' cD slope sα sβ eq' using exists_continuous_slope h hα hβ hW eq
    have diff := differentiable_of_continuous_slope cD slope
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_fderiv_apply.mpr ⟨diff, by simp, fun e ↦ ?_⟩
    have der : (fun x ↦ fderiv ℝ W x e) = fun x ↦ D e (x, 0) := by
      funext x
      refine ((diff x).hasFDerivAt.hasLineDerivAt e).unique ?_
      rw [hasLineDerivAt_iff_tendsto_slope_zero]
      have lim : Tendsto (fun t : ℝ ↦ D e (x, t)) (𝓝[≠] 0) (𝓝 (D e (x, 0))) :=
        ((cD e).comp (Continuous.prodMk_right x)).continuousWithinAt
      refine lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [slope e x t, smul_eq_mul, inv_mul_cancel_left₀ ht]
    rw [der]
    exact ih h.sq_left.sq_right (sα e) (sβ e) ((cD e).comp (by fun_prop)) (eq' e)

theorem exists_smooth_quotient (h : SeparatedMonics u v P Q) (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) (rel : ∀ x, P x * α x + Q x * β x = 0) :
    ∃ W : X → ℝ, ContDiff ℝ ∞ W ∧ ∀ x, β x = P x * W x ∧ α x = -(Q x * W x) := by
  obtain ⟨W, hW, eq⟩ := exists_continuous_quotient h hα hβ rel
  exact ⟨W, contDiff_infty.mpr fun n ↦ contDiff_nat_of_quotient n h hα hβ hW eq, eq⟩

/-- The quotient theorem for germs. -/
theorem exists_smoothNear_quotient (h : SeparatedMonics u v P Q) {p : X} (hα : SmoothNear α p)
    (hβ : SmoothNear β p) (rel : ∀ᶠ x in 𝓝 p, P x * α x + Q x * β x = 0) :
    ∃ W : X → ℝ, SmoothNear W p ∧ ∀ᶠ x in 𝓝 p, β x = P x * W x ∧ α x = -(Q x * W x) := by
  obtain ⟨U, sub, op, hp⟩ := mem_nhds_iff.mp (hα.and (hβ.and rel))
  obtain ⟨χ, sχ, one, supp⟩ := exists_cutoff (op.mem_nhds hp)
  have sα : ContDiff ℝ ∞ fun x ↦ χ x • α x :=
    contDiff_cutoff_smul op sχ supp fun x hx ↦ (sub hx).1.contDiffWithinAt
  have sβ : ContDiff ℝ ∞ fun x ↦ χ x • β x :=
    contDiff_cutoff_smul op sχ supp fun x hx ↦ (sub hx).2.1.contDiffWithinAt
  obtain ⟨W, sW, hW⟩ := exists_smooth_quotient h sα sβ fun x ↦ by
    by_cases hx : x ∈ U
    · have relx := (sub hx).2.2
      simp only [smul_eq_mul]
      linear_combination χ x * relx
    · simp [image_eq_zero_of_notMem_tsupport fun hs ↦ hx (supp hs)]
  exact ⟨W, .of_contDiff sW, one.mono fun x hx ↦ by simpa [hx] using hW x⟩

/-- The quotient theorem on an arbitrary open set. -/
theorem exists_quotient_on (h : SeparatedMonics u v P Q) {U : Set X} (op : IsOpen U)
    (hα : ContDiffOn ℝ ∞ α U) (hβ : ContDiffOn ℝ ∞ β U)
    (rel : ∀ x ∈ U, P x * α x + Q x * β x = 0) :
    ∃ W : X → ℝ, ContDiffOn ℝ ∞ W U ∧ ∀ x ∈ U, β x = P x * W x ∧ α x = -(Q x * W x) := by
  choose! W sW hW using fun p (hp : p ∈ U) ↦ exists_smoothNear_quotient h
    (.of_contDiffOn hα op hp) (.of_contDiffOn hβ op hp) ((op.eventually_mem hp).mono rel)
  obtain ⟨d, hd⟩ := h.monic_left
  -- The local quotients at two points agree wherever both are defined.
  have glue : ∀ p ∈ U, (fun x ↦ W x x) =ᶠ[𝓝 p] W p := by
    intro p hp
    filter_upwards [op.eventually_mem hp, sW p hp, (hW p hp).eventually_nhds] with y hy sy ey
    refine tendsto_nhds_unique_of_frequently_eq (sW y hy).contDiffAt.continuousAt
      sy.continuousAt (((hd.frequently y).and_eventually (ey.and (hW y hy))).mono ?_)
    rintro z ⟨hz, e₁, e₂⟩
    exact mul_left_cancel₀ hz (e₂.1.symm.trans e₁.1)
  exact ⟨fun x ↦ W x x, fun p hp ↦ ((sW p hp).congr (glue p hp)).contDiffAt.contDiffWithinAt,
    fun p hp ↦ (hW p hp).self_of_nhds⟩

/-! ### Monic families with explicit coefficients -/

section Families

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {d e : ℕ}

/-- The value at `t` of the monic polynomial of degree `d` whose lower coefficients are the values
at `b` of the functions `p j`. -/
def monicFamily (p : Fin d → E → ℝ) (b : E) (t : ℝ) : ℝ := t ^ d + ∑ j, p j b * t ^ (j : ℕ)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A monic family is monic along a direction that moves the distinguished variable with unit speed
and fixes the parameter. -/
theorem monicAlong_monicFamily {π : X → E} {l : X → ℝ} {u : X}
    (hπ : ∀ (x : X) (t : ℝ), π (x + t • u) = π x) (hl : ∀ (x : X) (t : ℝ), l (x + t • u) = l x + t)
    (p : Fin d → E → ℝ) : MonicAlong u d fun x ↦ monicFamily p (π x) (l x) := by
  intro x
  let r : Polynomial ℝ := .X ^ d + ∑ j : Fin d, .C (p j (π x)) * .X ^ (j : ℕ)
  have small := Polynomial.degree_sum_fin_lt fun j ↦ p j (π x)
  have monic : r.Monic := Polynomial.monic_X_pow_add small
  refine ⟨r.comp (.X + .C (l x)), monic.comp_X_add_C _, ?_, fun t ↦ ?_⟩
  · rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one,
      Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.natDegree_X_pow]
  · simp only [hπ, hl, monicFamily, r, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, add_comm t]

theorem contDiffOn_monicFamily {B : Set E} {p : Fin d → E → ℝ} (hp : ∀ j, ContDiffOn ℝ ∞ (p j) B)
    {W : Set X} {π : X → E} {l : X → ℝ} (hπ : ContDiffOn ℝ ∞ π W) (hl : ContDiffOn ℝ ∞ l W)
    (sub : MapsTo π W B) : ContDiffOn ℝ ∞ (fun x ↦ monicFamily p (π x) (l x)) W :=
  (hl.pow d).add (ContDiffOn.sum fun j _ ↦ ((hp j).comp hπ sub).mul (hl.pow j))

/-- Monic families in two separate variables with a common parameter are separated monics. -/
theorem separatedMonics_monicFamily {p : Fin d → E → ℝ} {q : Fin e → E → ℝ}
    (hp : ∀ j, ContDiff ℝ ∞ (p j)) (hq : ∀ j, ContDiff ℝ ∞ (q j)) :
    SeparatedMonics (X := E × ℝ × ℝ) (0, 1, 0) (0, 0, 1) (fun x ↦ monicFamily p x.1 x.2.1)
      fun x ↦ monicFamily q x.1 x.2.2 where
  smooth_left := contDiffOn_univ.mp <| contDiffOn_monicFamily (B := univ)
    (fun j ↦ (hp j).contDiffOn) contDiff_fst.contDiffOn
    (contDiff_fst.comp contDiff_snd).contDiffOn (mapsTo_univ _ _)
  smooth_right := contDiffOn_univ.mp <| contDiffOn_monicFamily (B := univ)
    (fun j ↦ (hq j).contDiffOn) contDiff_fst.contDiffOn
    (contDiff_snd.comp contDiff_snd).contDiffOn (mapsTo_univ _ _)
  monic_left := ⟨d, monicAlong_monicFamily (by simp) (by simp) p⟩
  monic_right := ⟨e, monicAlong_monicFamily (by simp) (by simp) q⟩
  constant_left x t := by simp
  constant_right x t := by simp

/-- Multiplication by a family of monic polynomials in the first of two variables is injective on
the continuous functions on an open subset of `E × ℝ × ℝ`. The parameter space `E` is an arbitrary
topological space, and the coefficients of the family need not be continuous. -/
theorem eq_zero_of_monicFamily_mul {E : Type} [TopologicalSpace E] {p : Fin d → E → ℝ}
    {W : Set (E × ℝ × ℝ)} (op : IsOpen W) {w : E × ℝ × ℝ → ℝ} (hw : ContinuousOn w W)
    (h : ∀ x ∈ W, monicFamily p x.1 x.2.1 * w x = 0) : ∀ x ∈ W, w x = 0 := by
  rintro ⟨b, y⟩ hx
  -- over a fixed parameter `b` the polynomial is monic along the lines in the first variable
  have plane : Continuous (Prod.mk b : ℝ × ℝ → E × ℝ × ℝ) := Continuous.prodMk_right b
  have monic : MonicAlong ((1, 0) : ℝ × ℝ) d fun y ↦ monicFamily p b y.1 :=
    monicAlong_monicFamily (π := fun _ ↦ b) (by simp) (by simp) p
  refine tendsto_nhds_unique_of_frequently_eq
    ((hw.continuousAt (op.mem_nhds hx)).tendsto.comp plane.continuousAt) tendsto_const_nhds
    (((monic.frequently y).and_eventually ((op.preimage plane).eventually_mem hx)).mono ?_)
  exact fun z hz ↦ (mul_eq_zero.mp (h (b, z) hz.2)).resolve_left hz.1

variable [FiniteDimensional ℝ E]

/-- **Separated smooth monics** (Theorem A.1). Let `P` and `Q` be monic polynomials in two separate
variables whose coefficients are smooth functions of a common parameter in the open set `B`. On
every open subset of `B × ℝ × ℝ`, every smooth relation `P α + Q β = 0` is a smooth multiple of
`(-Q, P)`. -/
theorem exists_quotient_of_monicFamily {B : Set E} (opB : IsOpen B) {p : Fin d → E → ℝ}
    {q : Fin e → E → ℝ} (hp : ∀ j, ContDiffOn ℝ ∞ (p j) B) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) B)
    {W : Set (E × ℝ × ℝ)} (op : IsOpen W) (sub : ∀ x ∈ W, x.1 ∈ B) {α β : E × ℝ × ℝ → ℝ}
    (hα : ContDiffOn ℝ ∞ α W) (hβ : ContDiffOn ℝ ∞ β W)
    (rel : ∀ x ∈ W, monicFamily p x.1 x.2.1 * α x + monicFamily q x.1 x.2.2 * β x = 0) :
    ∃ w : E × ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ w W ∧ ∀ x ∈ W,
      α x = -(monicFamily q x.1 x.2.2 * w x) ∧ β x = monicFamily p x.1 x.2.1 * w x := by
  have loc : ∀ x ∈ W, ∃ w : E × ℝ × ℝ → ℝ, SmoothNear w x ∧ ∀ᶠ z in 𝓝 x,
      α z = -(monicFamily q z.1 z.2.2 * w z) ∧ β z = monicFamily p z.1 z.2.1 * w z := by
    intro x hx
    obtain ⟨χ, sχ, one, supp⟩ := exists_cutoff (opB.mem_nhds (sub x hx))
    have near : ∀ᶠ z : E × ℝ × ℝ in 𝓝 x, χ z.1 = 1 := continuous_fst.continuousAt.eventually one
    have same {k : ℕ} (r : Fin k → E → ℝ) {z : E × ℝ × ℝ} (hz : χ z.1 = 1) (t : ℝ) :
        monicFamily (fun j b ↦ χ b • r j b) z.1 t = monicFamily r z.1 t := by
      simp only [monicFamily, hz, one_smul]
    obtain ⟨w, sw, hw⟩ := exists_smoothNear_quotient
      (separatedMonics_monicFamily (fun j ↦ contDiff_cutoff_smul opB sχ supp (hp j))
        fun j ↦ contDiff_cutoff_smul opB sχ supp (hq j))
      (.of_contDiffOn hα op hx) (.of_contDiffOn hβ op hx) <| by
        filter_upwards [near, op.eventually_mem hx] with z hz mem
        rw [same p hz, same q hz, rel z mem]
    refine ⟨w, sw, ?_⟩
    filter_upwards [near, hw] with z hz eq
    rw [same p hz, same q hz] at eq
    exact eq.symm
  choose! w sw hw using loc
  have monic : MonicAlong ((0, 1, 0) : E × ℝ × ℝ) d fun x ↦ monicFamily p x.1 x.2.1 :=
    monicAlong_monicFamily (by simp) (by simp) p
  -- The local quotients at two points agree wherever both are defined.
  have glue : ∀ x ∈ W, (fun z ↦ w z z) =ᶠ[𝓝 x] w x := by
    intro x hx
    filter_upwards [op.eventually_mem hx, sw x hx, (hw x hx).eventually_nhds] with y hy sy ey
    refine tendsto_nhds_unique_of_frequently_eq (sw y hy).contDiffAt.continuousAt
      sy.continuousAt (((monic.frequently y).and_eventually (ey.and (hw y hy))).mono ?_)
    rintro z ⟨hz, e₁, e₂⟩
    exact mul_left_cancel₀ hz (e₂.2.symm.trans e₁.2)
  exact ⟨fun x ↦ w x x, fun x hx ↦ ((sw x hx).congr (glue x hx)).contDiffAt.contDiffWithinAt,
    fun x hx ↦ (hw x hx).self_of_nhds⟩

/-- A smooth function divisible by both monics of Theorem A.1 is divisible by their product. -/
theorem exists_quotient_mul_of_monicFamily {B : Set E} (opB : IsOpen B) {p : Fin d → E → ℝ}
    {q : Fin e → E → ℝ} (hp : ∀ j, ContDiffOn ℝ ∞ (p j) B) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) B)
    {W : Set (E × ℝ × ℝ)} (op : IsOpen W) (sub : ∀ x ∈ W, x.1 ∈ B) {α β : E × ℝ × ℝ → ℝ}
    (hα : ContDiffOn ℝ ∞ α W) (hβ : ContDiffOn ℝ ∞ β W)
    (eq : ∀ x ∈ W, monicFamily p x.1 x.2.1 * α x = monicFamily q x.1 x.2.2 * β x) :
    ∃ w : E × ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ w W ∧ ∀ x ∈ W,
      monicFamily p x.1 x.2.1 * α x =
        monicFamily p x.1 x.2.1 * monicFamily q x.1 x.2.2 * w x := by
  obtain ⟨w, sw, hw⟩ := exists_quotient_of_monicFamily opB hp hq op sub hα hβ.neg fun x hx ↦ by
    linear_combination eq x hx
  refine ⟨fun x ↦ -w x, sw.neg, fun x hx ↦ ?_⟩
  linear_combination monicFamily p x.1 x.2.1 * (hw x hx).1

end Families

end Resolution
