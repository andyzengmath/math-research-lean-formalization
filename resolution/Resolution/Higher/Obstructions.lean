module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Resolution.Higher.Slots

/-!
# The obstructions in the construction of the brackets

Let `q` be the sum of the brackets of a structure on a graded module, a map of degree one on the
words in the sections. In Section 8 of the paper an operation with `n + 1` inputs has the arity `n`.
Let `q⁽ⁿ⁾` be the component of `q` of arity `n` (`arityPart`), and let `Q⁽ⁿ⁾` be its coderivation,
an operator on the words. The component `Q⁽⁰⁾` is given by the differential. The functions on the
graded bundle are maps on the words. The homological vector field of the paper acts on them, up to a
sign, by the composition with these operators and, in the part of arity one, also by the anchor.

The obstruction of arity `n` is `𝒪ₙ = -½ ∑ [Q⁽ⁱ⁾, Q⁽ʲ⁾]`, where the sum is over the pairs of
positive integers with `i + j = n` (`obstruction`). It is the coderivation of an operation
(`coder_obstructionOperation`). This file proves the following statements on the obstructions from
the proof of Proposition 8.1 of the paper. The existence of a solution of the equation
`[Q⁽⁰⁾, W] = 𝒪ₙ` and the vanishing of the root of `𝒪₂`, for which the paper cites the literature,
are not treated here. The existence of structures of weight zero is proved in another way, by the
transfer of structures (`FreeComplex.exists_isAlgebroid`).

* `jacobi_iff_commutator_eq_obstruction`: the higher Jacobi identities, the equation `[Q, Q] = 0`,
  hold if and only if `Q⁽⁰⁾ ∘ Q⁽⁰⁾ = 0` and `[Q⁽⁰⁾, Q⁽ⁿ⁾] = 𝒪ₙ` for all `n ≥ 1`. For the structures
  on a complex of free modules see `FreeComplex.IsAlgebroid.commutator_eq_obstruction`.
* `obstruction_closed`: if the equations of all arities below `n` hold, then `[Q⁽⁰⁾, 𝒪ₙ] = 0`.
* `hasWeight_obstructionOperation`: if the operations of positive arity below `n` have degree one
  and weight zero, then `𝒪ₙ` has weight zero.
* `FreeComplex.commutator_weightProj_eq_obstruction`: in this case, if an operation `W` of degree
  one solves the equation `[Q⁽⁰⁾, W] = 𝒪ₙ`, then so does its projection `π₀ W` to the weight zero.

The brackets with more than `m + 1` inputs vanish for a complex with `m` terms after `F₀`
(`FreeComplex.q_eq_zero_of_length_lt`), so the operations of arity larger than `m` are zero.
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym

namespace Resolution

/-! ### Odd elements of an associative algebra -/

section Algebra

variable {k R : Type*} [Field k] [CharZero k] [Ring R] [Algebra k R]

/-- Over a symmetric set of pairs the sum of `P i j + P j i` is twice the sum of `P i j`. -/
private theorem half_smul_sum_swap {M : Type*} [AddCommGroup M] [Module k M]
    {s : Finset (ℕ × ℕ)} (hs : ∀ p ∈ s, p.swap ∈ s) (P : ℕ → ℕ → M) :
    (1 / 2 : k) • ∑ p ∈ s, (P p.1 p.2 + P p.2 p.1) = ∑ p ∈ s, P p.1 p.2 := by
  have h : ∑ p ∈ s, P p.2 p.1 = ∑ p ∈ s, P p.1 p.2 :=
    Finset.sum_nbij' Prod.swap Prod.swap hs hs (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  rw [Finset.sum_add_distrib, h, ← two_smul k, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero,
    one_smul]

private theorem swap_mem {n : ℕ} (p : ℕ × ℕ) (hp : p ∈ Finset.antidiagonal n) :
    p.swap ∈ Finset.antidiagonal n := by
  simp only [Finset.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hp ⊢
  omega

private theorem swap_mem_filter {n : ℕ} (p : ℕ × ℕ)
    (hp : p ∈ (Finset.antidiagonal n).filter fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2) :
    p.swap ∈ (Finset.antidiagonal n).filter fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2 := by
  simp only [Finset.mem_filter, Finset.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hp ⊢
  omega

variable (k) in
/-- **The obstruction of arity `n`** in the proof of Proposition 8.1 of the paper,
`𝒪ₙ = -½ ∑ [Q⁽ⁱ⁾, Q⁽ʲ⁾]`, where the sum is over the pairs of positive integers with `i + j = n`. The
elements `Q⁽ⁱ⁾` of an associative algebra are odd, so their graded commutator is
`[Q⁽ⁱ⁾, Q⁽ʲ⁾] = Q⁽ⁱ⁾ Q⁽ʲ⁾ + Q⁽ʲ⁾ Q⁽ⁱ⁾`. -/
def obstruction (Q : ℕ → R) (n : ℕ) : R :=
  -((1 / 2 : k) • ∑ p ∈ Finset.antidiagonal n with 1 ≤ p.1 ∧ 1 ≤ p.2,
    (Q p.1 * Q p.2 + Q p.2 * Q p.1))

theorem obstruction_eq (Q : ℕ → R) (n : ℕ) :
    obstruction k Q n = -∑ p ∈ Finset.antidiagonal n with 1 ≤ p.1 ∧ 1 ≤ p.2, Q p.1 * Q p.2 :=
  congrArg Neg.neg (half_smul_sum_swap swap_mem_filter fun i j ↦ Q i * Q j)

/-- The component of arity `n ≥ 1` of the square of `Q⁽⁰⁾ + Q⁽¹⁾ + Q⁽²⁾ + ⋯` vanishes if and only if
`[Q⁽⁰⁾, Q⁽ⁿ⁾] = 𝒪ₙ`. -/
theorem commutator_eq_obstruction_iff (Q : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    Q 0 * Q n + Q n * Q 0 = obstruction k Q n ↔
      ∑ p ∈ Finset.antidiagonal n, Q p.1 * Q p.2 = 0 := by
  have h : (Finset.antidiagonal n).filter (fun p ↦ ¬(1 ≤ p.1 ∧ 1 ≤ p.2)) = {(0, n), (n, 0)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [← Finset.sum_filter_not_add_sum_filter _ (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2), h, Finset.sum_pair,
    obstruction_eq, eq_neg_iff_add_eq_zero]
  rw [Ne, Prod.mk.injEq]
  omega

/-- **The obstruction is closed.** Let the equations of all arities below `n` hold:
`[Q⁽⁰⁾, Q⁽⁰⁾] = 0` and `[Q⁽⁰⁾, Q⁽ᵐ⁾] = 𝒪ₘ` for `1 ≤ m < n`. Then `[Q⁽⁰⁾, 𝒪ₙ] = 0`. -/
theorem obstruction_closed {Q : ℕ → R} {n : ℕ} (h₀ : Q 0 * Q 0 = 0)
    (h : ∀ m, 1 ≤ m → m < n → Q 0 * Q m + Q m * Q 0 = obstruction k Q m) :
    Q 0 * obstruction k Q n - obstruction k Q n * Q 0 = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [obstruction, Finset.filter_singleton]
  have eq (m : ℕ) (hm : m < n) : ∑ p ∈ Finset.antidiagonal m, Q p.1 * Q p.2 = 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · rwa [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    · exact (commutator_eq_obstruction_iff Q hm').1 (h m hm' hm)
  -- the generating function of the elements of the arities below `n` commutes with its square
  let A : PowerSeries R := PowerSeries.mk fun i ↦ if i < n then Q i else 0
  have hA (i : ℕ) : PowerSeries.coeff i A = if i < n then Q i else 0 := PowerSeries.coeff_mk _ _
  have low (m : ℕ) (hm : m < n) : PowerSeries.coeff m (A * A) = 0 := by
    rw [PowerSeries.coeff_mul, ← eq m hm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [hA, hA, ite_eq_left (by omega), ite_eq_left (by omega)]
  have top : PowerSeries.coeff n (A * A) = -obstruction k Q n := by
    rw [PowerSeries.coeff_mul, obstruction_eq, neg_neg, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [hA, hA]
    split_ifs <;> first | rfl | omega | simp
  have left : PowerSeries.coeff n (A * (A * A)) = Q 0 * -obstruction k Q n := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, n)]
    · rw [hA, ite_eq_left (by omega), top]
    · rintro ⟨i, j⟩ hp ne
      rw [Finset.mem_antidiagonal] at hp
      have : j < n := by
        by_contra hj
        exact ne (Prod.ext_iff.2 (by dsimp only at hp ⊢; omega))
      rw [low j this, mul_zero]
    · exact fun h' ↦ absurd (Finset.mem_antidiagonal.2 (zero_add n)) h'
  have right : PowerSeries.coeff n (A * A * A) = -obstruction k Q n * Q 0 := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (n, 0)]
    · rw [hA, ite_eq_left (by omega), top]
    · rintro ⟨i, j⟩ hp ne
      rw [Finset.mem_antidiagonal] at hp
      have : i < n := by
        by_contra hi
        exact ne (Prod.ext_iff.2 (by dsimp only at hp ⊢; omega))
      rw [low i this, zero_mul]
    · exact fun h' ↦ absurd (Finset.mem_antidiagonal.2 (add_zero n)) h'
  rw [← mul_assoc, right, neg_mul, mul_neg, neg_inj] at left
  rw [left, sub_self]

end Algebra

/-! ### The components with a given number of inputs -/

section Arity

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W]
  {𝒲 𝒰 : ℤ → Submodule k W} [Decomposition 𝒲] {N : Type*} [AddCommGroup N] [Module k N]

/-- The component `q⁽ⁿ⁾` of arity `n` of a linear map `q` on words: it is equal to `q` on the words
with `n + 1` letters, and it vanishes on all other words. -/
def arityPart (q : GSym 𝒲 →ₗ[k] N) (n : ℕ) : GSym 𝒲 →ₗ[k] N :=
  GSym.glue fun r ↦ if r = n + 1 then q else 0

section Values

variable (q : GSym 𝒲 →ₗ[k] N)

theorem arityPart_apply {n : ℕ} {c : GSym 𝒲} (hc : c ∈ ar 𝒲 (n + 1)) : arityPart q n c = q c := by
  rw [arityPart, glue_apply _ hc, ite_eq_left rfl]

theorem arityPart_apply_of_ne {n r : ℕ} (h : r ≠ n + 1) {c : GSym 𝒲} (hc : c ∈ ar 𝒲 r) :
    arityPart q n c = 0 := by
  rw [arityPart, glue_apply _ hc, ite_eq_right h, LinearMap.zero_apply]

theorem vanishLE_arityPart (n : ℕ) : VanishLE n (arityPart q n) := fun _ hr _ hc ↦
  arityPart_apply_of_ne q (by omega) hc

/-- The component of arity zero is the unary part. -/
theorem arityPart_zero : arityPart q 0 = (q ∘ₗ ι 𝒲) ∘ₗ letter 𝒲 := hom_ext_ar fun r c hc ↦ by
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases h : r = 1
  · subst h
    rw [arityPart_apply q hc, ← eq_ι_letter_of_mem_ar_one hc]
  · rw [arityPart_apply_of_ne q h hc, letter_eq_zero h hc, map_zero, map_zero]

end Values

variable {q : GSym 𝒲 →ₗ[k] N}

/-- The components of a homogeneous map are homogeneous of the same degree. -/
theorem isHomog_arityPart {ℳ : ℤ → Submodule k N} {m : ℤ} (hq : IsHomog (gr 𝒲) ℳ m q) (n : ℕ) :
    IsHomog (gr 𝒲) ℳ m (arityPart q n) := fun i c hc ↦ by
  induction hc using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem c h =>
    obtain ⟨l, hl, rfl⟩ := h
    rw [arityPart, glue_apply _ (hl.mem_wt fun _ ↦ (1 : ℕ))]
    split_ifs
    exacts [hq _ _ (hl.mem_wt _), zero_mem _]

/-- The projections to the weights commute with the passage to the components of given arity. -/
theorem weightProj_arityPart [Decomposition 𝒰] (h : Compatible 𝒲 𝒰) (𝒩 : ℤ → Submodule k N)
    [Decomposition 𝒩] (v : ℤ) (q : GSym 𝒲 →ₗ[k] N) (n : ℕ) :
    weightProj h 𝒩 v (arityPart q n) = arityPart (weightProj h 𝒩 v q) n :=
  hom_ext_ar fun r c hc ↦ by
    by_cases hr : r = n + 1
    · subst hr
      rw [arityPart_apply _ hc, ← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
      refine weightProj_eq_zero_of_mem_ar h (fun c hc ↦ ?_) hc
      rw [LinearMap.sub_apply, arityPart_apply q hc, sub_self]
    · rw [arityPart_apply_of_ne _ hr hc]
      exact weightProj_eq_zero_of_mem_ar h (fun c hc ↦ arityPart_apply_of_ne q hr hc) hc

/-- The components of a map of weight `v` have the weight `v`. -/
theorem HasWeight.arityPart [Decomposition 𝒰] (h : Compatible 𝒲 𝒰) {𝒩 : ℤ → Submodule k N}
    [Decomposition 𝒩] {v : ℤ} (hq : HasWeight 𝒲 𝒰 𝒩 v q) (n : ℕ) :
    HasWeight 𝒲 𝒰 𝒩 v (arityPart q n) := by
  rw [hasWeight_iff_weightProj_eq h, weightProj_arityPart, weightProj_eq_self h hq]

/-- On the words with at most `n` letters a map that vanishes at `1` is the sum of its components
of the arities `0, …, n - 1`. -/
theorem vanishLE_sub_sum_arityPart (hq : q 1 = 0) (n : ℕ) :
    VanishLE n (q - ∑ j ∈ Finset.range n, Resolution.arityPart q j) := fun r hr c hc ↦ by
  rw [LinearMap.sub_apply, LinearMap.sum_apply, sub_eq_zero]
  rcases r with - | r
  · rw [vanishLE_zero_of_map_one hq 0 le_rfl c hc]
    exact (Finset.sum_eq_zero fun j _ ↦ arityPart_apply_of_ne q (by omega) hc).symm
  · rw [Finset.sum_eq_single r, arityPart_apply q hc]
    · exact fun j _ hj ↦ arityPart_apply_of_ne q (by omega) hc
    · exact fun h ↦ absurd (Finset.mem_range.2 (by omega)) h

end Arity

/-! ### The higher Jacobi identities -/

section Jacobi

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W]
  {𝒲 𝒰 : ℤ → Submodule k W} [Decomposition 𝒲] {q : GSym 𝒲 →ₗ[k] W}

/-- The passage to the coderivation as a linear map. -/
private def coderHom : (GSym 𝒲 →ₗ[k] W) →ₗ[k] Module.End k (GSym 𝒲) where
  toFun := GSym.coder
  map_add' := coder_add
  map_smul' := coder_smul

private theorem coder_eq_zero_iff : GSym.coder q = 0 ↔ q = 0 :=
  ⟨fun h ↦ LinearMap.ext fun c ↦ by
    rw [← letter_coder, h, LinearMap.zero_apply, map_zero, LinearMap.zero_apply],
    fun h ↦ by rw [h, coder_zero]⟩

/-- The coderivation of the component of arity `n` lowers the number of letters by `n`. -/
theorem coder_arityPart_mem (q : GSym 𝒲 →ₗ[k] W) {n r : ℕ} {c : GSym 𝒲} (hc : c ∈ ar 𝒲 (r + n)) :
    GSym.coder (arityPart q n) c ∈ ar 𝒲 r := by
  refine lift_comul_mem hc _ _ fun i j hij a ha b hb ↦ ?_
  rw [LinearMap.comp_apply, mulι_apply]
  by_cases hi : i = n + 1
  · rw [show r = j + 1 by omega]
    exact ι_mul_mem_ar_succ _ hb
  · rw [arityPart_apply_of_ne q hi ha, map_zero, zero_mul]
    exact zero_mem _

/-- On the words with `n + 1` letters the map `q ∘ Q` is the sum over the pairs of components whose
arities have the sum `n`. -/
private theorem apply_coder_eq_sum (hq : q 1 = 0) {n : ℕ} {c : GSym 𝒲} (hc : c ∈ ar 𝒲 (n + 1)) :
    q (GSym.coder q c) =
      ∑ p ∈ Finset.antidiagonal n, arityPart q p.1 (GSym.coder (arityPart q p.2) c) := by
  have h := (vanishLE_sub_sum_arityPart hq (n + 1)).coder (n + 1) le_rfl c hc
  have e : GSym.coder (q - ∑ j ∈ Finset.range (n + 1), arityPart q j) =
      GSym.coder q - ∑ j ∈ Finset.range (n + 1), GSym.coder (arityPart q j) :=
    (map_sub coderHom _ _).trans (congrArg _ (map_sum coderHom _ _))
  rw [e, LinearMap.sub_apply, LinearMap.sum_apply, sub_eq_zero] at h
  rw [h, map_sum, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  refine (arityPart_apply q (coder_arityPart_mem q ?_)).symm
  rwa [Prod.fst_swap, show n - j + 1 + j = n + 1 by omega]

/-- The pairs of components whose arities have the sum `n` contribute only to the values on the
words with `n + 1` letters. -/
private theorem sum_arityPart_coder_eq_zero {n r : ℕ} (hr : r ≠ n + 1) {c : GSym 𝒲}
    (hc : c ∈ ar 𝒲 r) :
    ∑ p ∈ Finset.antidiagonal n, arityPart q p.1 (GSym.coder (arityPart q p.2) c) = 0 :=
  Finset.sum_eq_zero fun p hp ↦ by
    rw [Finset.mem_antidiagonal] at hp
    rcases le_or_gt r p.2 with h | h
    · rw [(vanishLE_arityPart q p.2).coder r h c hc, map_zero]
    · refine arityPart_apply_of_ne q (r := r - p.2) (by omega) (coder_arityPart_mem q ?_)
      rwa [Nat.sub_add_cancel h.le]

/-- The higher Jacobi identities, sorted by the number of inputs. -/
private theorem forall_apply_coder_eq_zero_iff (hq : q 1 = 0) : (∀ c, q (GSym.coder q c) = 0) ↔
    ∀ n, ∑ p ∈ Finset.antidiagonal n, arityPart q p.1 ∘ₗ GSym.coder (arityPart q p.2) = 0 := by
  refine ⟨fun h n ↦ hom_ext_ar fun r c hc ↦ ?_, fun h c ↦ ?_⟩
  · rw [LinearMap.sum_apply, LinearMap.zero_apply]
    by_cases hr : r = n + 1
    · subst hr
      exact (apply_coder_eq_sum hq hc).symm.trans (h c)
    · exact sum_arityPart_coder_eq_zero hr hc
  · refine LinearMap.congr_fun (f := q ∘ₗ GSym.coder q) (g := 0) (hom_ext_ar fun r c hc ↦ ?_) c
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    rcases r with - | n
    · rw [(vanishLE_zero_of_map_one hq).coder 0 le_rfl c hc, map_zero]
    · refine (apply_coder_eq_sum hq hc).trans ?_
      have := LinearMap.congr_fun (h n) c
      rwa [LinearMap.sum_apply, LinearMap.zero_apply] at this

end Jacobi

/-! ### The equations for the components -/

section Equations

variable {k : Type*} [Field k] {W : Type*} [AddCommGroup W] [Module k W]
  {𝒲 𝒰 : ℤ → Submodule k W} [Decomposition 𝒲]

/-- Over a symmetric set of pairs the products of coderivations of degree one add up to a
coderivation. -/
private theorem sum_coder_mul_coder [CharZero k] {q : ℕ → GSym 𝒲 →ₗ[k] W} {s : Finset (ℕ × ℕ)}
    (hs : ∀ p ∈ s, p.swap ∈ s) (hq : ∀ p ∈ s, IsHomog (gr 𝒲) 𝒲 1 (q p.1)) :
    ∑ p ∈ s, (GSym.coder (q p.1) * GSym.coder (q p.2) : Module.End k (GSym 𝒲)) =
      GSym.coder (∑ p ∈ s, q p.1 ∘ₗ GSym.coder (q p.2)) := by
  refine (half_smul_sum_swap (k := k) hs fun i j ↦
    (GSym.coder (q i) * GSym.coder (q j) : Module.End k (GSym 𝒲))).symm.trans ?_
  have h := half_smul_sum_swap (k := k) hs fun i j ↦ q i ∘ₗ GSym.coder (q j)
  rw [← h]
  refine Eq.trans ?_ ((map_smul coderHom (1 / 2 : k) _).trans
    (congrArg _ (map_sum coderHom _ s))).symm
  refine congrArg _ (Finset.sum_congr rfl fun p hp ↦ ?_)
  have e := coder_bracket (hq p hp) (hq p.swap (hs p hp))
  rw [Prod.fst_swap, one_mul, Int.negOnePow_one, Units.neg_smul, one_smul, sub_neg_eq_add,
    Units.neg_smul, one_smul, sub_neg_eq_add] at e
  exact e

/-- **The equations for the operations of given arity** in the proof of Proposition 8.1 of the
paper. Let `q` be a map of degree one on words with `q 1 = 0`, the sum of the brackets, and let
`Q⁽ⁿ⁾` be the coderivation of its component of arity `n`. The higher Jacobi identities hold for `q`
if and only if `Q⁽⁰⁾ ∘ Q⁽⁰⁾ = 0` and `[Q⁽⁰⁾, Q⁽ⁿ⁾] = 𝒪ₙ` for all `n ≥ 1`. -/
theorem jacobi_iff_commutator_eq_obstruction [CharZero k] {q : GSym 𝒲 →ₗ[k] W}
    (hq : IsHomog (gr 𝒲) 𝒲 1 q) (hq1 : q 1 = 0) :
    (∀ c, q (GSym.coder q c) = 0) ↔
      GSym.coder (arityPart q 0) ∘ₗ GSym.coder (arityPart q 0) = 0 ∧
        ∀ n, 1 ≤ n →
          GSym.coder (arityPart q 0) ∘ₗ GSym.coder (arityPart q n) +
              GSym.coder (arityPart q n) ∘ₗ GSym.coder (arityPart q 0) =
            obstruction k (R := Module.End k (GSym 𝒲)) (fun i ↦ GSym.coder (arityPart q i)) n := by
  let Q : ℕ → Module.End k (GSym 𝒲) := fun i ↦ GSym.coder (arityPart q i)
  have key (n : ℕ) : ∑ p ∈ Finset.antidiagonal n,
      arityPart q p.1 ∘ₗ GSym.coder (arityPart q p.2) = 0 ↔
      ∑ p ∈ Finset.antidiagonal n, Q p.1 * Q p.2 = 0 := by
    rw [← coder_eq_zero_iff, ← sum_coder_mul_coder (q := arityPart q) swap_mem
      fun p _ ↦ isHomog_arityPart hq p.1]
  rw [forall_apply_coder_eq_zero_iff hq1]
  simp only [key]
  refine ⟨fun h ↦ ⟨?_, fun n hn ↦ (commutator_eq_obstruction_iff Q hn).2 (h n)⟩,
    fun ⟨h₀, h⟩ n ↦ ?_⟩
  · have := h 0
    rwa [Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at this
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      exact h₀
    · exact (commutator_eq_obstruction_iff Q hn).1 (h n hn)

/-- The operation `𝒪ₙ` of degree two that is given by operations `q⁽ⁱ⁾` of degree one. Its
coderivation is the obstruction of arity `n` (`coder_obstructionOperation`). It depends only on the
operations of positive arity below `n`. -/
def obstructionOperation (q : ℕ → GSym 𝒲 →ₗ[k] W) (n : ℕ) : GSym 𝒲 →ₗ[k] W :=
  -∑ p ∈ Finset.antidiagonal n with 1 ≤ p.1 ∧ 1 ≤ p.2, q p.1 ∘ₗ GSym.coder (q p.2)

private theorem mem_filter_iff {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ (Finset.antidiagonal n).filter fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2) :
    (1 ≤ p.1 ∧ p.1 < n) ∧ 1 ≤ p.2 ∧ p.2 < n := by
  simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
  omega

/-- The obstruction of arity `n` is the coderivation of the operation `𝒪ₙ`. -/
theorem coder_obstructionOperation [CharZero k] {q : ℕ → GSym 𝒲 →ₗ[k] W} {n : ℕ}
    (hq : ∀ i, 1 ≤ i → i < n → IsHomog (gr 𝒲) 𝒲 1 (q i)) :
    GSym.coder (obstructionOperation q n) =
      obstruction k (R := Module.End k (GSym 𝒲)) (fun i ↦ GSym.coder (q i)) n := by
  rw [obstructionOperation, coder_neg, obstruction_eq]
  exact congrArg Neg.neg (sum_coder_mul_coder swap_mem_filter fun p hp ↦
    hq _ (mem_filter_iff hp).1.1 (mem_filter_iff hp).1.2).symm

/-- The operation `𝒪ₙ` has degree two. -/
theorem isHomog_obstructionOperation {q : ℕ → GSym 𝒲 →ₗ[k] W} {n : ℕ}
    (hq : ∀ i, 1 ≤ i → i < n → IsHomog (gr 𝒲) 𝒲 1 (q i)) :
    IsHomog (gr 𝒲) 𝒲 2 (obstructionOperation q n) := fun i c hc ↦ by
  rw [obstructionOperation, LinearMap.neg_apply, LinearMap.sum_apply]
  refine neg_mem (sum_mem fun p hp ↦ ?_)
  obtain ⟨⟨h₁, h₁'⟩, h₂, h₂'⟩ := mem_filter_iff hp
  have := hq p.1 h₁ h₁' _ _ (isHomog_coder (hq p.2 h₂ h₂') i c hc)
  rwa [add_assoc] at this

variable [Decomposition 𝒰]

/-- **The obstruction has weight zero.** If the operations of positive arity below `n` have degree
one and weight zero, then the operation `𝒪ₙ` has weight zero. -/
theorem hasWeight_obstructionOperation (h : Compatible 𝒲 𝒰) {q : ℕ → GSym 𝒲 →ₗ[k] W} {n : ℕ}
    (hq : ∀ i, 1 ≤ i → i < n → IsHomog (gr 𝒲) 𝒲 1 (q i))
    (hw : ∀ i, 1 ≤ i → i < n → HasWeight 𝒲 𝒰 𝒰 0 (q i)) :
    HasWeight 𝒲 𝒰 𝒰 0 (obstructionOperation q n) := fun D c hc ↦ by
  rw [obstructionOperation, LinearMap.neg_apply, LinearMap.sum_apply]
  refine neg_mem (sum_mem fun p hp ↦ ?_)
  obtain ⟨⟨h₁, h₁'⟩, h₂, h₂'⟩ := mem_filter_iff hp
  have := hw p.1 h₁ h₁' _ _ ((hw p.2 h₂ h₂').coder h (hq p.2 h₂ h₂') D c hc)
  rwa [add_zero] at this

/-- Let `Q⁽⁰⁾` be given by an operator `δ` of degree one on the sections that preserves the weights,
and let the operations of positive arity below `n` have degree one and weight zero. If an operation
`f` of degree one solves the equation `[Q⁽⁰⁾, f] = 𝒪ₙ`, then its projection `π₀ f` to the weight
zero solves the same equation. -/
theorem commutator_weightProj_eq_obstruction [CharZero k] (h : Compatible 𝒲 𝒰) {δ : W →ₗ[k] W}
    (hδ : IsHomog 𝒲 𝒲 1 δ) (hδ' : ∀ d, ∀ x ∈ 𝒰 d, δ x ∈ 𝒰 d) {q : ℕ → GSym 𝒲 →ₗ[k] W} {n : ℕ}
    (hq : ∀ i, 1 ≤ i → i < n → IsHomog (gr 𝒲) 𝒲 1 (q i))
    (hw : ∀ i, 1 ≤ i → i < n → HasWeight 𝒲 𝒰 𝒰 0 (q i)) {f : GSym 𝒲 →ₗ[k] W}
    (hf : IsHomog (gr 𝒲) 𝒲 1 f)
    (e : der δ ∘ₗ GSym.coder f + GSym.coder f ∘ₗ der δ =
      obstruction k (R := Module.End k (GSym 𝒲)) (fun i ↦ GSym.coder (q i)) n) :
    der δ ∘ₗ GSym.coder (weightProj h 𝒰 0 f) + GSym.coder (weightProj h 𝒰 0 f) ∘ₗ der δ =
      obstruction k (R := Module.End k (GSym 𝒲)) (fun i ↦ GSym.coder (q i)) n := by
  have bracket {g : GSym 𝒲 →ₗ[k] W} (hg : IsHomog (gr 𝒲) 𝒲 1 g) :
      der δ ∘ₗ GSym.coder g + GSym.coder g ∘ₗ der δ =
        GSym.coder (δ ∘ₗ g - (1 : ℤ).negOnePow • (g ∘ₗ der δ)) := by
    rw [← der_comp_coder_sub hδ hg, Int.negOnePow_one, Units.neg_smul, one_smul, sub_neg_eq_add]
  have e' : δ ∘ₗ f - (1 : ℤ).negOnePow • (f ∘ₗ der δ) = obstructionOperation q n := by
    rwa [bracket hf, ← coder_obstructionOperation hq, ← sub_eq_zero, ← coder_sub,
      coder_eq_zero_iff, sub_eq_zero] at e
  rw [bracket (isHomog_weightProj h h hf), ← weightProj_differential h hδ hδ', e',
    weightProj_eq_self h (hasWeight_obstructionOperation h hq hw), coder_obstructionOperation hq]

end Equations

/-! ### Structures on complexes of free modules -/

namespace FreeComplex

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] {F : FreeComplex R}
  {D : Fin (F.rank 0) → Derivation k R R} {s : LInfAlgebroid (F.gradedModule k)}

/-- For a structure on a complex `Q⁽⁰⁾` is given by the differential. -/
theorem IsAlgebroid.coder_arityPart_zero (hs : F.IsAlgebroid D s) :
    GSym.coder (arityPart s.q 0) = der (F.differential.restrictScalars k) := by
  rw [arityPart_zero]
  exact congrArg (fun δ : F.Total →ₗ[k] F.Total ↦ GSym.coder (δ ∘ₗ letter _))
    (LinearMap.ext hs.differential)

/-- **The equations for the brackets of a structure.** Let `s` be a structure of an `L∞`-algebroid
on a complex of free modules with the given differential, and let `Q⁽ⁿ⁾` be the coderivation of its
bracket with `n + 1` inputs. Then `[Q⁽⁰⁾, Q⁽ⁿ⁾] = 𝒪ₙ` for all `n ≥ 1`. -/
theorem IsAlgebroid.commutator_eq_obstruction [CharZero k] (hs : F.IsAlgebroid D s) {n : ℕ}
    (hn : 1 ≤ n) :
    der (F.differential.restrictScalars k) ∘ₗ GSym.coder (arityPart s.q n) +
        GSym.coder (arityPart s.q n) ∘ₗ der (F.differential.restrictScalars k) =
      obstruction k (R := Module.End k (GSym (F.gradedModule k).gr))
        (fun i ↦ GSym.coder (arityPart s.q i)) n := by
  rw [← hs.coder_arityPart_zero]
  exact ((jacobi_iff_commutator_eq_obstruction s.isHomog_q s.q_one).1 s.jacobi).2 n hn

/-- **The projection in the step of the induction** in the proof of Proposition 8.1 of the paper.
Let the matrices of the complex be homogeneous, and let the operations of positive arity below `n`
have degree one and weight zero. If an operation `f` of degree one solves the equation
`[Q⁽⁰⁾, f] = 𝒪ₙ`, where `Q⁽⁰⁾` is given by the differential, then its projection `π₀ f` to the
weight zero solves the same equation. If `f` is multilinear, then so is `π₀ f`
(`FreeComplex.isLin_weightProj`). The existence of a solution is not part of this statement, and the
Leibniz rule of the binary bracket is not treated here. -/
theorem commutator_weightProj_eq_obstruction [CharZero k] {S : Type} [CommRing S] [Algebra k S]
    {c : ℕ} {F : FreeComplex (MvPolynomial (Fin c) S)} {w : ∀ i, Fin (F.rank i) → ℤ}
    (hF : ∀ i, Homogeneous (w i) (w (i + 1)) (F.d i))
    {q : ℕ → GSym (F.gradedModule k).gr →ₗ[k] F.Total} {n : ℕ}
    (hq : ∀ i, 1 ≤ i → i < n → IsHomog (gr (F.gradedModule k).gr) (F.gradedModule k).gr 1 (q i))
    (hw : ∀ i, 1 ≤ i → i < n →
      HasWeight (F.gradedModule k).gr (F.weightPart w k) (F.weightPart w k) 0 (q i))
    {f : GSym (F.gradedModule k).gr →ₗ[k] F.Total}
    (hf : IsHomog (gr (F.gradedModule k).gr) (F.gradedModule k).gr 1 f)
    (e : der (F.differential.restrictScalars k) ∘ₗ GSym.coder f +
        GSym.coder f ∘ₗ der (F.differential.restrictScalars k) =
      obstruction k (R := Module.End k (GSym (F.gradedModule k).gr)) (fun i ↦ GSym.coder (q i)) n) :
    der (F.differential.restrictScalars k) ∘ₗ
          GSym.coder (weightProj (F.compatible_weightPart w) (F.weightPart w k) 0 f) +
        GSym.coder (weightProj (F.compatible_weightPart w) (F.weightPart w k) 0 f) ∘ₗ
          der (F.differential.restrictScalars k) =
      obstruction k (R := Module.End k (GSym (F.gradedModule k).gr)) (fun i ↦ GSym.coder (q i)) n :=
  Resolution.commutator_weightProj_eq_obstruction (F.compatible_weightPart w)
    F.isHomog_differential (fun _ _ hx ↦ differential_mem_weightPart hF hx) hq hw hf e

end FreeComplex

end Resolution
