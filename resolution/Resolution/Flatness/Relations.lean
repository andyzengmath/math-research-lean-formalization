module

public import Resolution.Algebra.Generic
public import Resolution.Flatness.Koszul
public import Resolution.Flatness.Primes
public import Mathlib.Analysis.Analytic.Polynomial

/-!
# Relations between the generators of a real prime ideal

Let the polynomials `g j` generate a prime ideal of `ℝ[y₁, …, y_c]`. For a suitable polynomial `f`
outside the ideal, every relation between the `g j` whose coefficients are smooth functions with
compact support, divisible by all powers of `f`, is a combination of polynomial relations with
smooth coefficients. The smooth functions may depend on further parameters.
-/

@[expose] public section

noncomputable section

open Filter Topology MvPolynomial
open scoped ContDiff Polynomial

namespace Resolution

/-! ### The equations at a generic point as equations of a graph -/

section Graph

variable {c : ℕ} {Z : Finset (Fin c)}

/-- A polynomial in the variables in `Z` does not change when the other variables change. -/
private theorem eval_add_extend {r : MvPolynomial (Fin c) ℝ}
    (hr : r ∈ supported ℝ (Z : Set (Fin c))) (y : Coord c) (a : {i // i ∉ Z} → ℝ) :
    eval (y + Function.ExtendByZero.linearMap ℝ ℝ Subtype.val a) r = eval y r := by
  refine eval₂Hom_congr' rfl (fun i hi _ ↦ ?_) rfl
  have off : ¬∃ j : {i // i ∉ Z}, j.1 = i := fun ⟨j, e⟩ ↦ j.2 (e ▸ mem_supported.mp hr hi)
  simp [Function.extend_apply' _ _ _ off]

/-- A polynomial in `t` and the variables in `Z` does not change when the other variables change. -/
private theorem eval₂_add_extend {q : (MvPolynomial (Fin c) ℝ)[X]}
    (hq : ∀ k, q.coeff k ∈ supported ℝ (Z : Set (Fin c))) (y : Coord c) (a : {i // i ∉ Z} → ℝ)
    (t : ℝ) : q.eval₂ (eval (y + Function.ExtendByZero.linearMap ℝ ℝ Subtype.val a)) t =
      q.eval₂ (eval y) t := by
  simp only [Polynomial.eval₂_eq_sum_range, eval_add_extend (hq _)]

/-- A polynomial in `t` and `y₁, …, y_c` is a polynomial in `c + 1` variables. -/
private theorem eval₂_eval (q : (MvPolynomial (Fin c) ℝ)[X]) (y : Coord c) (t : ℝ) :
    q.eval₂ (eval y) t =
      eval (Fin.consEquivL ℝ (fun _ ↦ ℝ) (t, y)) ((finSuccEquiv ℝ c).symm q) := by
  refine .trans ?_ (eval_eq_eval_mv_eval' y t _).symm
  rw [AlgEquiv.apply_symm_apply, Polynomial.eval₂_eq_eval_map]

/-- A nonzero polynomial in `t` and `y₁, …, y_c` is nonzero on a dense set. -/
private theorem dense_eval₂_ne_zero {E : Type} [TopologicalSpace E]
    {q : (MvPolynomial (Fin c) ℝ)[X]} (hq : q ≠ 0) :
    Dense {p : (E × Coord c) × ℝ | q.eval₂ (eval p.1.2) p.2 ≠ 0} := by
  simp only [eval₂_eval]
  have op : IsOpenMap fun p : (E × Coord c) × ℝ ↦ (p.2, p.1.2) :=
    (Homeomorph.prodComm _ _).isOpenMap.comp (isOpenMap_snd.prodMap .id)
  exact (dense_eval_ne_zero (by simpa using hq)).preimage
    ((Fin.consEquivL ℝ fun _ ↦ ℝ).toHomeomorph.isOpenMap.comp op)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A polynomial in `t` and `y₁, …, y_c` is a smooth function. -/
private theorem contDiff_eval₂ (q : (MvPolynomial (Fin c) ℝ)[X]) :
    ContDiff ℝ ∞ fun p : (E × Coord c) × ℝ ↦ q.eval₂ (eval p.1.2) p.2 := by
  simp only [eval₂_eval]
  exact (AnalyticOnNhd.eval_mvPolynomial _).contDiff.comp
    ((Fin.consEquivL ℝ fun _ ↦ ℝ).contDiff.comp (by fun_prop))

/-- The equations `f yᵢ = xᵢ (y, t)` for the variables `yᵢ` outside `Z`, where `f` and the `xᵢ`
depend only on `t` and the variables in `Z`. -/
private def graphEquations {f : MvPolynomial (Fin c) ℝ} {x : Fin c → (MvPolynomial (Fin c) ℝ)[X]}
    (hf : f ∈ supported ℝ (Z : Set (Fin c)))
    (hx : ∀ i k, (x i).coeff k ∈ supported ℝ (Z : Set (Fin c))) :
    AffineEquations ((E × Coord c) × ℝ) {i // i ∉ Z} where
  slope p := eval p.1.2 f
  eqs p i := (.C (f * X i.1) - x i).eval₂ (eval p.1.2) p.2
  dir := (ContinuousLinearMap.prod 0
    (Function.ExtendByZero.linearMap ℝ ℝ Subtype.val).toContinuousLinearMap).prod 0
  contDiff_slope := by simpa using contDiff_eval₂ (E := E) (.C f)
  contDiff_eqs := contDiff_pi.mpr fun i ↦ contDiff_eval₂ _
  slope_add p a := eval_add_extend hf _ _
  eqs_add p a := funext fun i ↦ by
    simp [Polynomial.eval₂_sub, eval₂_add_extend (hx i), eval_add_extend hf, mul_add,
      sub_add_eq_add_sub]

end Graph

/-! ### Relations with coefficients that are divisible by all powers of `f` -/

/-- Relations between the equations of a graph and one further function `F none`, with coefficients
that are divisible by all powers of the slope, are combinations of the Koszul relations. -/
private theorem AffineEquations.exists_koszul_option {X ι : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Fintype ι] (D : AffineEquations X ι)
    {F u : Option ι → X → ℝ} (hF : ∀ i p, F (some i) p = D.eqs p i) (sF : ContDiff ℝ ∞ (F none))
    (F_add : ∀ p a, F none (p + D.dir a) = F none p) (dense : Dense {p | F none p ≠ 0})
    (hu : ∀ i, FlatFor D.slope (u i)) (rel : ∀ p, ∑ i, F i p * u i p = 0) :
    ∃ U : Option ι → Option ι → X → ℝ, (∀ i i', ContDiff ℝ ∞ (U i i')) ∧
      (∀ i i' p, U i i' p = -U i' i p) ∧ ∀ i p, u i p = ∑ i', F i' p * U i' i p := by
  obtain ⟨v, W, hv, hW, anti, eq₀, eq⟩ := D.exists_koszul sF F_add dense (fun i ↦ hu (some i))
    (hu none) fun p ↦ by simpa [Fintype.sum_option, hF, add_comm] using rel p
  refine ⟨fun
    | none, none => fun _ ↦ 0
    | none, some i => fun p ↦ -v i p
    | some i, none => v i
    | some i, some i' => W i i', ?_, ?_, ?_⟩
  · rintro (_ | i) (_ | i')
    exacts [contDiff_const, (hv i').contDiff.neg, (hv i).contDiff, (hW i i').contDiff]
  · rintro (_ | i) (_ | i') p
    exacts [neg_zero.symm, rfl, (neg_neg _).symm, anti i i' p]
  · rintro (_ | i) p <;> simp [Fintype.sum_option, hF, eq₀, eq, neg_add_eq_sub]

/-- For a function `q` and finitely many functions `z j` that are divisible by all powers of `f`,
there is a cutoff `ρ` with `ρ (q x) z j x = z j x` such that the functions `ρ t z j x` of `x` and
`t` are again divisible by all powers of `f`. -/
private theorem FlatFor.exists_cutoff {X J : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Finite J] {f : X → ℝ} {z : J → X → ℝ} (hz : ∀ j, FlatFor f (z j)) {q : X → ℝ}
    (hq : Continuous q) :
    ∃ ρ : ℝ → ℝ, (∀ j, FlatFor (fun p : X × ℝ ↦ f p.1) fun p ↦ ρ p.2 * z j p.1) ∧
      ∀ j x, ρ (q x) * z j x = z j x := by
  obtain ⟨r, pos, sub⟩ := (isCompact_iUnion fun j ↦
    (hz j).support.isCompact.image hq).isBounded.subset_closedBall_lt 0 0
  let ρ : ContDiffBump (0 : ℝ) := ⟨r, r + 1, pos, lt_add_one r⟩
  refine ⟨ρ, fun j ↦ ⟨?_, fun p hp ↦ by simp [(hz j).zero p.1 hp], fun k ↦ ?_⟩, fun j x ↦ ?_⟩
  · exact .of_support_subset_isCompact
      ((hz j).support.isCompact.prod ρ.hasCompactSupport.isCompact) fun p hp ↦
        ⟨subset_tsupport _ (right_ne_zero_of_mul hp), subset_tsupport _ (left_ne_zero_of_mul hp)⟩
  · simp only [smul_eq_mul, mul_left_comm _ (ρ _)]
    exact (ρ.contDiff.comp contDiff_snd).mul (((hz j).smooth k).comp contDiff_fst)
  · by_cases hx : z j x = 0
    · rw [hx, mul_zero]
    · rw [ρ.one_of_mem_closedBall (sub (Set.mem_iUnion_of_mem j ⟨x, subset_tsupport _ hx, rfl⟩)),
        one_mul]

/-- Let `A z = F U` with an antisymmetric matrix `U`. Then `s z` is a combination of the vectors
`s eₖ - ∑ᵢ A i k dᵢ` and `F i' dᵢ - F i dᵢ'`, here written for one coordinate `j`. -/
private theorem mul_eq_sum_koszul {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {s : ℝ}
    {z : J → ℝ} {F d : I → ℝ} {A : I → J → ℝ} {U : I → I → ℝ} (anti : ∀ i i', U i i' = -U i' i)
    (h : ∀ i, ∑ k, A i k * z k = ∑ i', F i' * U i' i) (j : J) :
    s * z j = ∑ k, ((if j = k then s else 0) - ∑ i, A i k * d i) * z k +
      ∑ q : I × I, (F q.2 * d q.1 - F q.1 * d q.2) * (U q.2 q.1 / 2) := by
  have first : ∑ k, (∑ i, A i k * d i) * z k = ∑ i, ∑ i', F i' * d i * U i' i := by
    simp only [Finset.sum_mul, mul_right_comm _ (d _)]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, h]
  have swap : ∑ i, ∑ i', F i * d i' * U i' i = -∑ i, ∑ i', F i' * d i * U i' i := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib, ← mul_neg, ← anti]
  simp [sub_mul, Finset.sum_sub_distrib, first, Fintype.sum_prod_type, ← mul_div_assoc,
    ← Finset.sum_div, swap]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {c l : ℕ}

/-- For finitely many elements `g j` of a prime ideal `P` there are `f` outside `P` and elements
`F i` of `P` with `f² g j = ∑ᵢ F i A i j` such that the matrix `A` takes every relation between the
`g j`, with coefficients that are divisible by all powers of `f`, to a combination of the Koszul
relations between the `F i`. -/
private theorem exists_koszul_presentation (P : Ideal (MvPolynomial (Fin c) ℝ)) [P.IsPrime]
    {g : Fin l → MvPolynomial (Fin c) ℝ} (hg : ∀ j, g j ∈ P) :
    ∃ (I : Type) (_ : Fintype I) (f : MvPolynomial (Fin c) ℝ) (F : I → MvPolynomial (Fin c) ℝ)
      (A : I → Fin l → MvPolynomial (Fin c) ℝ), f ∉ P ∧ (∀ i, F i ∈ P) ∧
        (∀ j, f ^ 2 * g j = ∑ i, F i * A i j) ∧
        ∀ z : Fin l → E × Coord c → ℝ, (∀ j, FlatFor (fun x ↦ eval x.2 f) (z j)) →
          (∀ x, ∑ j, eval x.2 (g j) * z j x = 0) → ∃ U : I → I → E × Coord c → ℝ,
            (∀ i i', ContDiff ℝ ∞ (U i i')) ∧ (∀ i i' x, U i i' x = -U i' i x) ∧
              ∀ i x, ∑ j, eval x.2 (A i j) * z j x = ∑ i', eval x.2 (F i') * U i' i x := by
  obtain ⟨Z, f, θ, x, μ, hf, ne, sf, sx, sμ, hx, hμ, comb⟩ := exists_generic_presentation P g hg
  choose b a eq using comb
  let F : Option {i // i ∉ Z} → (MvPolynomial (Fin c) ℝ)[X] :=
    fun i ↦ i.elim μ fun i ↦ .C (f * X i.1) - x i
  let A : Option {i // i ∉ Z} → Fin l → (MvPolynomial (Fin c) ℝ)[X] := fun i j ↦ i.elim (b j) (a j)
  have comb (j) : .C (f ^ 2 * g j) = ∑ i, F i * A i j :=
    (eq j).trans (by simp [F, A, Fintype.sum_option, mul_comm])
  refine ⟨Option {i // i ∉ Z}, inferInstance, f, fun i ↦ (F i).eval θ, fun i j ↦ (A i j).eval θ,
    hf, ?_, fun j ↦ ?_, fun z hz rel ↦ ?_⟩
  · rintro (_ | i)
    exacts [hμ, by simpa [F] using hx i]
  · simpa [Polynomial.eval_finsetSum] using congr(Polynomial.eval θ $(comb j))
  -- A cutoff extends the relation to all `t`. The solution is then restricted to `t = θ y`.
  have sθ : ContDiff ℝ ∞ fun x : E × Coord c ↦ eval x.2 θ :=
    (AnalyticOnNhd.eval_mvPolynomial θ).contDiff.comp contDiff_snd
  obtain ⟨ρ, flat, one⟩ := FlatFor.exists_cutoff hz sθ.continuous
  have rel' (p : (E × Coord c) × ℝ) : ∑ i, (F i).eval₂ (eval p.1.2) p.2 *
      ∑ j, (A i j).eval₂ (eval p.1.2) p.2 * (ρ p.2 * z j p.1) = 0 := by
    have value (j) := congr(Polynomial.eval₂ (eval p.1.2) p.2 $(comb j))
    simp only [Polynomial.eval₂_C, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul] at value
    calc _ = ∑ j, eval p.1.2 (f ^ 2 * g j) * (ρ p.2 * z j p.1) := by
          simp only [value, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = eval p.1.2 (f ^ 2) * ρ p.2 * ∑ j, eval p.1.2 (g j) * z j p.1 := by
          simp only [map_mul, Finset.mul_sum, mul_assoc, mul_left_comm]
      _ = 0 := by rw [rel, mul_zero]
  obtain ⟨U, sU, anti, hU⟩ := (graphEquations (E := E) sf sx).exists_koszul_option
    (F := fun i p ↦ (F i).eval₂ (eval p.1.2) p.2) (fun i p ↦ rfl) (contDiff_eval₂ μ)
    (fun p a ↦ by simpa [graphEquations, F] using eval₂_add_extend sμ p.1.2 a p.2)
    (dense_eval₂_ne_zero ne) (fun i ↦ .sum fun j _ ↦ .smul (contDiff_eval₂ (A i j)) (flat j)) rel'
  refine ⟨fun i i' x ↦ U i i' (x, eval x.2 θ), fun i i' ↦ (sU i i').comp (contDiff_id.prodMk sθ),
    fun i i' x ↦ anti i i' _, fun i x ↦ ?_⟩
  simpa only [one, smul_eq_mul, Polynomial.eval₂_at_apply] using hU i (x, eval x.2 θ)

theorem exists_flat_relations (P : Ideal (MvPolynomial (Fin c) ℝ)) [P.IsPrime]
    (g : Fin l → MvPolynomial (Fin c) ℝ) (hg : Ideal.span (Set.range g) = P) :
    ∃ f ∉ P, ∀ z : Fin l → E × Coord c → ℝ, (∀ j, FlatFor (fun x ↦ eval x.2 f) (z j)) →
      (∀ x, ∑ j, eval x.2 (g j) * z j x = 0) →
        ∃ (κ : Type) (_ : Fintype κ) (a : κ → Fin l → MvPolynomial (Fin c) ℝ)
          (v : κ → E × Coord c → ℝ), (∀ k, ∑ j, g j * a k j = 0) ∧ (∀ k, ContDiff ℝ ∞ (v k)) ∧
            ∀ j x, z j x = ∑ k, eval x.2 (a k j) * v k x := by
  obtain ⟨I, _, f, F, A, hf, hF, comb, koszul⟩ :=
    exists_koszul_presentation (E := E) (g := g) P fun j ↦ hg ▸ Ideal.subset_span ⟨j, rfl⟩
  choose d hd using fun i ↦ Ideal.mem_span_range_iff_exists_fun.mp (hg.symm ▸ hF i)
  refine ⟨f, hf, fun z hz rel ↦ ?_⟩
  -- The functions `z j / f²` satisfy the same relation.
  obtain ⟨U, sU, anti, hU⟩ := koszul _ (fun j ↦ (hz j).div 2) fun x ↦ by
    simp only [smul_eq_mul, mul_left_comm _ (_ ^ 2), ← Finset.mul_sum, rel, mul_zero]
  refine ⟨Fin l ⊕ I × I, inferInstance,
    Sum.elim (fun k ↦ Pi.single k (f ^ 2) - ∑ i, A i k • d i)
      fun q ↦ F q.2 • d q.1 - F q.1 • d q.2,
    Sum.elim (fun k x ↦ (eval x.2 f)⁻¹ ^ 2 • z k x) fun q x ↦ U q.2 q.1 x / 2, ?_, ?_,
    fun j x ↦ ?_⟩
  · have dot (i) : g ⬝ᵥ d i = F i := (dotProduct_comm _ _).trans (hd i)
    rintro (k | q) <;> change g ⬝ᵥ _ = 0
    · simp [dotProduct_sub, dotProduct_sum, dot, mul_comm (A _ _), ← comb, mul_comm (g k)]
    · simp [dotProduct_sub, dot, mul_comm]
  · rintro (k | q)
    exacts [(hz k).smooth 2, (sU q.2 q.1).div_const 2]
  · have cancel : z j x = eval x.2 f ^ 2 * ((eval x.2 f)⁻¹ ^ 2 • z j x) := by
      by_cases h : eval x.2 f = 0 <;> simp [h, (hz j).zero x]
    rw [cancel, mul_eq_sum_koszul (d := fun i ↦ eval x.2 (d i j)) (fun i i' ↦ anti i i' x)
      (fun i ↦ hU i x) j]
    simp [Pi.single_apply, apply_ite]

end Resolution
