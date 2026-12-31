module

public import Resolution.Examples.Radial
public import Resolution.Realization
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Sym.Card
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Independent monic radial families

In three normal variables let `f` be a form of degree `D` in `x` and `y` that is monic in `y`, and
let `g` be a form of degree `D` in `x` and `z` that is monic in `z`. The other coefficients are
arbitrary smooth functions of the parameter. The fields `f E` and `g E`, where `E` is the Euler
field, commute. All relations between them are multiples of `(-g, f)`, over the polynomials of every
real fibre and over smooth functions. In every real fibre the module that they generate has the
Hilbert series `(2 tᴰ - t²ᴰ) / (1 - t)³`. The roots of `f` and `g` may depend on the parameter in a
way that is not smooth (Example 7.4 of the paper).

The coordinates `x`, `y`, `z` are the variables with the numbers `0`, `1`, `2`.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial Topology TopologicalSpace VectorField
open scoped ContDiff Matrix PowerSeries

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {D : ℕ}

/-- For `i ≠ 0`, the form of degree `D` in the variables `0` and `i` that is monic in the variable
`i` and has the other coefficients `a j`. -/
def monicForm (a : Fin D → smoothOn V) (i : Fin 3) : Poly V 3 :=
  X i ^ D + ∑ j : Fin D, C (a j) * X i ^ (j : ℕ) * X 0 ^ (D - (j : ℕ))

/-- The monic form in `x` and `y` with the coefficients `a`, and the monic form in `x` and `z` with
the coefficients `b`. -/
def monicPair (a b : Fin D → smoothOn V) : Fin 2 → Poly V 3 := ![monicForm a 1, monicForm b 2]

/-- The relation `(-g, f)` between the two forms `f` and `g`. -/
def monicRelation (a b : Fin D → smoothOn V) : Matrix (Fin 2) (Fin 1) (Poly V 3) :=
  !![-monicForm b 2; monicForm a 1]

theorem isHomogeneous_monicForm (a : Fin D → smoothOn V) (i : Fin 3) :
    (monicForm a i).IsHomogeneous D := by
  refine (isHomogeneous_X_pow i D).add (IsHomogeneous.sum _ _ _ fun j _ ↦ ?_)
  convert (isHomogeneous_C_mul_X_pow (a j) i j).mul (isHomogeneous_X_pow 0 (D - j)) using 1
  lia

/-- The members of the pair are homogeneous of degree `D`. -/
private theorem monicPairs_isHomogeneous (a b : Fin D → smoothOn V) (i : Fin 2) :
    (monicPair a b i).IsHomogeneous D := by
  fin_cases i
  · exact isHomogeneous_monicForm a 1
  · exact isHomogeneous_monicForm b 2

theorem homogeneous_monicPair (a b : Fin D → smoothOn V) :
    Homogeneous (fun _ ↦ -1) (fun _ ↦ (D : ℤ)) (radialMatrix (monicPair a b)) :=
  homogeneous_radialMatrix (d := fun _ ↦ D) (monicPairs_isHomogeneous a b)

theorem homogeneous_monicRelation (a b : Fin D → smoothOn V) :
    Homogeneous (fun _ ↦ (D : ℤ)) (fun _ ↦ 2 * (D : ℤ)) (monicRelation a b) := by
  intro i j k h
  have deg : (monicRelation a b i j).IsHomogeneous D := by
    fin_cases i <;> fin_cases j
    · exact (isHomogeneous_monicForm b 2).neg
    · exact isHomogeneous_monicForm a 1
  have := not_imp_comm.mp deg.coeff_eq_zero h
  lia

/-- The complex given by the fields `f E`, `g E` and the relation `(-g, f)`. -/
def monicComplex (a b : Fin D → smoothOn V) : GradedComplex V 3 :=
  .ofTwo (homogeneous_monicPair a b) (homogeneous_monicRelation a b)

/-- The fields `f E` and `g E` commute. -/
theorem lieBracket_monicPair (a b : Fin D → smoothOn V) (i j : Fin 2) (s : V) (y : Coord 3) :
    lieBracket ℝ (radialField (monicPair a b i)) (radialField (monicPair a b j)) ((s : E), y) =
      0 := by
  rw [lieBracket_radialField (monicPairs_isHomogeneous a b i) (monicPairs_isHomogeneous a b j),
    sub_self, zero_smul]

/-- The fibres of a monic form. -/
private theorem monicPairs_fibre (a : Fin D → smoothOn V) (i : Fin 3) (s : V) :
    fibre s (monicForm a i) =
      X i ^ D + ∑ j : Fin D, C ((a j).1 s) * X i ^ (j : ℕ) * X 0 ^ (D - (j : ℕ)) := by
  simp [monicForm, fibre]

/-- The fibres of a form that is monic in `y` or in `z` are not zero: the value at the unit vector
of this coordinate is one. -/
private theorem monicPairs_fibre_ne_zero (a : Fin D → smoothOn V) {i : Fin 3} (hi : i ≠ 0)
    (s : V) : fibre s (monicForm a i) ≠ 0 := by
  intro h
  have := congrArg (eval (Pi.single i 1)) h
  rw [monicPairs_fibre] at this
  have pow (j : Fin D) : (0 : ℝ) ^ (D - (j : ℕ)) = 0 := zero_pow (by lia)
  simp [Pi.single_eq_of_ne hi.symm, pow] at this

/-- A monic polynomial over a domain that divides a nonzero constant multiple of `Q` divides
`Q`. -/
private theorem monicPairs_dvd_of_dvd_C_mul {R : Type} [CommRing R] [IsDomain R]
    {P Q : Polynomial R} {r : R} (hP : P.Monic) (hr : r ≠ 0) (h : P ∣ Polynomial.C r * Q) :
    P ∣ Q := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hP] at h ⊢
  rw [← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic] at h
  exact (smul_eq_zero.mp h).resolve_left hr

/-- The polynomials in `x`, `y`, `z` as polynomials in `y` whose coefficients are polynomials in `x`
and `z`. -/
private def monicPairs_equiv :
    MvPolynomial (Fin 3) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin 2) ℝ) :=
  (renameEquiv ℝ (Equiv.swap 0 1)).trans (MvPolynomial.finSuccEquiv ℝ 2)

/-- As polynomials in `y`, the real numbers are constant. -/
private theorem monicPairs_equiv_C (r : ℝ) : monicPairs_equiv (C r) = Polynomial.C (C r) := by
  simp [monicPairs_equiv, MvPolynomial.finSuccEquiv_apply]

/-- As a polynomial in `y`, the coordinate `x` is constant. -/
private theorem monicPairs_equiv_zero : monicPairs_equiv (X 0) = Polynomial.C (X 0) := by
  simpa [monicPairs_equiv] using MvPolynomial.finSuccEquiv_X_succ (R := ℝ) (j := (0 : Fin 2))

/-- As a polynomial in `y`, the coordinate `y` is the variable. -/
private theorem monicPairs_equiv_one : monicPairs_equiv (X 1) = Polynomial.X := by
  simpa [monicPairs_equiv] using MvPolynomial.finSuccEquiv_X_zero (R := ℝ) (n := 2)

/-- As a polynomial in `y`, the coordinate `z` is constant. -/
private theorem monicPairs_equiv_two : monicPairs_equiv (X 2) = Polynomial.C (X 1) := by
  simpa [monicPairs_equiv, Equiv.swap_apply_of_ne_of_ne] using
    MvPolynomial.finSuccEquiv_X_succ (R := ℝ) (j := (1 : Fin 2))

/-- As a polynomial in `y`, every fibre of the first form is monic. -/
private theorem monicPairs_monic (a : Fin D → smoothOn V) (s : V) :
    (monicPairs_equiv (fibre s (monicForm a 1))).Monic := by
  have eq : monicPairs_equiv (fibre s (monicForm a 1)) = Polynomial.X ^ D +
      ∑ j : Fin D, Polynomial.C (C ((a j).1 s) * X 0 ^ (D - (j : ℕ))) * Polynomial.X ^ (j : ℕ) := by
    simp only [monicPairs_fibre, map_add, map_sum, map_mul, map_pow, monicPairs_equiv_C,
      monicPairs_equiv_zero, monicPairs_equiv_one]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ mul_right_comm _ _ _)
  rw [eq]
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

/-- As a polynomial in `y`, every fibre of the second form is constant. -/
private theorem monicPairs_constant (b : Fin D → smoothOn V) (s : V) :
    ∃ r, monicPairs_equiv (fibre s (monicForm b 2)) = Polynomial.C r :=
  ⟨X 1 ^ D + ∑ j : Fin D, C ((b j).1 s) * X 1 ^ (j : ℕ) * X 0 ^ (D - (j : ℕ)), by
    simp only [monicPairs_fibre, map_add, map_sum, map_mul, map_pow, monicPairs_equiv_C,
      monicPairs_equiv_zero, monicPairs_equiv_two]⟩

/-- **Regularity of the pair.** In every real fibre, the relation `(-g, f)` generates the relations
between `f` and `g`. -/
theorem monicPair_relation (a b : Fin D → smoothOn V) (s : V) {u v : MvPolynomial (Fin 3) ℝ}
    (h : fibre s (monicForm a 1) * u + fibre s (monicForm b 2) * v = 0) :
    ∃ w, u = -(fibre s (monicForm b 2) * w) ∧ v = fibre s (monicForm a 1) * w := by
  obtain ⟨r, hr⟩ := monicPairs_constant b s
  have ne : r ≠ 0 := by
    rintro rfl
    rw [map_zero, map_eq_zero_iff _ monicPairs_equiv.injective] at hr
    exact monicPairs_fibre_ne_zero b (by decide) s hr
  -- `f` divides `g v`, hence `v`, because `f` is monic in `y` and `g` does not depend on `y`
  have dvd : fibre s (monicForm a 1) ∣ v := by
    refine (map_dvd_iff monicPairs_equiv).mp
      (monicPairs_dvd_of_dvd_C_mul (monicPairs_monic a s) ne ?_)
    rw [← hr, ← map_mul, map_dvd_iff]
    exact ⟨-u, by linear_combination h⟩
  obtain ⟨w, rfl⟩ := dvd
  refine ⟨w, mul_left_cancel₀ (monicPairs_fibre_ne_zero a (i := 1) (by decide) s) ?_, rfl⟩
  linear_combination h

/-- The image of the relation matrix under a ring homomorphism `φ` sends `w` to
`(-φ(g) w, φ(f) w)`. -/
private theorem monicPairs_relation_mulVec {R : Type} [CommRing R] (φ : Poly V 3 →+* R)
    (a b : Fin D → smoothOn V) (w : Fin 1 → R) :
    (monicRelation a b).map φ *ᵥ w =
      ![-(φ (monicForm b 2) * w 0), φ (monicForm a 1) * w 0] := by
  ext1 i
  fin_cases i <;> simp [monicRelation, Matrix.mulVec, dotProduct]

/-- In every real fibre, the matrix `(-g, f)` generates the relations between the columns of the
anchor matrix. -/
private theorem monicPairs_exact (a b : Fin D → smoothOn V) (s : V) :
    Function.Exact ((monicRelation a b).map (fibre s)).mulVec
      ((radialMatrix (monicPair a b)).map (fibre s)).mulVec := by
  intro v
  rw [fibre_radialMatrix_mulVec_eq_zero_iff (by norm_num), Fin.sum_univ_two]
  constructor
  · intro h
    obtain ⟨w, h₀, h₁⟩ := monicPair_relation a b s h
    refine ⟨fun _ ↦ w, ?_⟩
    rw [monicPairs_relation_mulVec]
    ext1 i
    fin_cases i
    exacts [h₀.symm, h₁.symm]
  · rintro ⟨w, rfl⟩
    rw [monicPairs_relation_mulVec]
    change fibre s (monicForm a 1) * -(fibre s (monicForm b 2) * w 0) +
      fibre s (monicForm b 2) * (fibre s (monicForm a 1) * w 0) = 0
    ring

/-- In every real fibre, the matrix `(-g, f)` is injective. -/
private theorem monicPairs_injective (a b : Fin D → smoothOn V) (s : V) :
    Function.Injective ((monicRelation a b).map (fibre s)).mulVec := by
  intro v w h
  rw [monicPairs_relation_mulVec, monicPairs_relation_mulVec] at h
  funext i
  rw [Subsingleton.elim i 0]
  exact mul_left_cancel₀ (monicPairs_fibre_ne_zero a (by decide) s) (congrFun h 1)

theorem monicPair_fibreExact (a b : Fin D → smoothOn V) (s : V) :
    (monicComplex a b).FibreExact s :=
  GradedComplex.ofTwo_fibreExact _ _ (monicPairs_exact a b s) (monicPairs_injective a b s)

/-- The realized Hilbert function of the module is constant. -/
theorem monicPair_hreal (a b : Fin D → smoothOn V) :
    HReal (fun _ ↦ (D : ℤ)) (radialMatrix (monicPair a b)) :=
  (monicComplex a b).hreal (monicPair_fibreExact a b) 0

/-- The number of monomials of weight `n` in `k` frame vectors of weight `w` in three variables is
`k` times `(n - w + 2) choose 2`, or zero if `n < w`. -/
theorem card_slot_three (k w n : ℕ) :
    Fintype.card (Slot 3 (fun _ : Fin k ↦ (w : ℤ)) n) =
      if w ≤ n then k * (n - w + 2).choose 2 else 0 := by
  split_ifs with h
  · -- the monomials of degree `n - w` are the multisets of `n - w` variables
    have e : Slot 3 (fun _ : Fin k ↦ (w : ℤ)) n ≃ Fin k × Sym (Fin 3) (n - w) :=
      (Equiv.subtypeProdEquivSigmaSubtype fun _ (m : Fin 3 →₀ ℕ) ↦ (m.degree : ℤ) = n - w).trans <|
        (Equiv.sigmaEquivProd _ _).trans <| .prodCongrRight fun _ ↦
          (Equiv.subtypeEquivRight fun m ↦ by change _ ↔ m.degree = n - w; lia).trans
            (Sym.equivNatSum (Fin 3) (n - w)).symm
    rw [Fintype.card_congr e, Fintype.card_prod, Sym.card_sym_eq_choose, Fintype.card_fin,
      Fintype.card_fin, show 3 + (n - w) - 1 = n - w + 2 by lia, Nat.choose_symm_add]
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun x ↦ by have := x.2; lia⟩

/-- In every real fibre and in every weight, the dimension of the image and the number of monomials
in the frame of the relation add up to the number of monomials in the frame of the generators. -/
private theorem monicPairs_hilbert_add (a b : Fin D → smoothOn V) (s : V) (n : ℤ) :
    hilbert (fun _ ↦ (D : ℤ)) ((radialMatrix (monicPair a b)).map (fibre s)) n +
      Fintype.card (Slot 3 (fun _ : Fin 1 ↦ ((2 * D : ℕ) : ℤ)) n) =
        Fintype.card (Slot 3 (fun _ : Fin 2 ↦ (D : ℤ)) n) := by
  have hA := (homogeneous_monicPair a b).map (evalAt s : smoothOn V →+* ℝ)
  have hB : Homogeneous (fun _ ↦ (D : ℤ)) (fun _ ↦ ((2 * D : ℕ) : ℤ))
      ((monicRelation a b).map (fibre s)) := by
    push_cast
    exact (homogeneous_monicRelation a b).map _
  have inj := (injective_iff_slotMatrix hB).mp (monicPairs_injective a b s) n
  have rank := rank_add_rank_of_exact
    ((exact_iff_slotMatrix hA hB).mp (monicPairs_exact a b s) n)
  rw [← (slotMatrix _ _ ((monicRelation a b).map _) n).finrank_range_mulVecLin,
    LinearMap.finrank_range_of_inj inj, Module.finrank_fintype_fun_eq_card] at rank
  exact (congrArg (· + _) (hilbert_eq_rank hA n)).trans rank

/-- The numbers of monomials in `k` frame vectors of weight `w` have the generating function
`k tʷ / (1 - t)³`. -/
private theorem monicPairs_mk_card (k w : ℕ) :
    (PowerSeries.mk fun n : ℕ ↦ (Fintype.card (Slot 3 (fun _ : Fin k ↦ (w : ℤ)) n) : ℤ)) *
      (1 - PowerSeries.X) ^ 3 = (k : ℤ⟦X⟧) * PowerSeries.X ^ w := by
  have eq : (PowerSeries.mk fun n : ℕ ↦ (Fintype.card (Slot 3 (fun _ : Fin k ↦ (w : ℤ)) n) : ℤ)) =
      (k : ℤ⟦X⟧) * PowerSeries.X ^ w * (PowerSeries.invOneSubPow ℤ 3).val := by
    ext n
    rw [PowerSeries.coeff_mk, card_slot_three, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      mul_assoc, PowerSeries.coeff_natCast_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
      add_comm 2]
    split_ifs <;> simp
  rw [eq, mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℤ 3, Units.val_inv, mul_one]

/-- **The Hilbert series.** In every real fibre, the module generated by `f E` and `g E` has the
Hilbert series `(2 tᴰ - t²ᴰ) / (1 - t)³`. -/
theorem monicPair_hilbertSeries (a b : Fin D → smoothOn V) (s : V) :
    (PowerSeries.mk fun n : ℕ ↦ (hilbert (fun _ ↦ (D : ℤ))
        ((radialMatrix (monicPair a b)).map (fibre s)) n : ℤ)) * (1 - PowerSeries.X) ^ 3 =
      2 * PowerSeries.X ^ D - PowerSeries.X ^ (2 * D) := by
  have eq : (PowerSeries.mk fun n : ℕ ↦ (hilbert (fun _ ↦ (D : ℤ))
        ((radialMatrix (monicPair a b)).map (fibre s)) n : ℤ)) =
      (PowerSeries.mk fun n : ℕ ↦ (Fintype.card (Slot 3 (fun _ : Fin 2 ↦ (D : ℤ)) n) : ℤ)) -
        PowerSeries.mk fun n : ℕ ↦
          (Fintype.card (Slot 3 (fun _ : Fin 1 ↦ ((2 * D : ℕ) : ℤ)) n) : ℤ) := by
    ext n
    have := monicPairs_hilbert_add a b s n
    rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    lia
  rw [eq, sub_mul, monicPairs_mk_card, monicPairs_mk_card, Nat.cast_ofNat, Nat.cast_one, one_mul]

/-- There are no elements of negative weight. -/
theorem monicPair_hilbert_of_neg (a b : Fin D → smoothOn V) (s : V) {n : ℤ} (hn : n < 0) :
    hilbert (fun _ ↦ (D : ℤ)) ((radialMatrix (monicPair a b)).map (fibre s)) n = 0 := by
  have none : Fintype.card (Slot 3 (fun _ : Fin 2 ↦ (D : ℤ)) n) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun x ↦ ?_⟩
    have := x.2
    lia
  exact Nat.eq_zero_of_add_eq_zero_right ((monicPairs_hilbert_add a b s n).trans none)

/-- The matrices stay exact over smooth germs at every point of the tube, by Theorem 7.2. (The paper
uses Theorem A.1 here.) -/
theorem monicPair_smoothExact [FiniteDimensional ℝ E] (a b : Fin D → smoothOn V) (s : V)
    (y : Coord 3) : (monicComplex a b).SmoothExact s y :=
  (monicComplex a b).smoothExact le_rfl (monicPair_fibreExact a b) s y

/-- **The resolution of the example** (Example 7.4). At every point of the tube,
`0 → 𝓐 → 𝓐² → 𝓕 → 0` is exact, where the maps are given by `(-g, f)` and by the fields `f E` and
`g E`. -/
theorem monicPair_resolution [FiniteDimensional ℝ E] (a b : Fin D → smoothOn V) (s : V)
    (y : Coord 3) :
    Function.Injective ((monicRelation a b).map (toGerm s y)).mulVec ∧
      Function.Exact ((monicRelation a b).map (toGerm s y)).mulVec
        (generatedMap (fun i ↦ radialField (monicPair a b i)) ((s : E), y)) ∧
      LinearMap.range (generatedMap (fun i ↦ radialField (monicPair a b i)) ((s : E), y)) =
        radialModule (monicPair a b) ((s : E), y) := by
  obtain ⟨inj, ex⟩ := (GradedComplex.ofTwo_smoothExact_iff _ _).mp (monicPair_smoothExact a b s y)
  exact ⟨inj, (exact_generatedMap_radialField_iff _ _).mpr ex, range_generatedMap _ _⟩

/-- For the coefficients `(-a, 0, 0)` the monic form of degree three is `yᵢ³ - a x³`. -/
theorem monicForm_cubic (a : smoothOn V) (i : Fin 3) :
    monicForm ![-a, 0, 0] i = X i ^ 3 - C a * X 0 ^ 3 := by
  simp [monicForm, Fin.sum_univ_three, sub_eq_add_neg]

/-- If `α f + β g = 0` near a point, with smooth `α` and `β`, then near this point `α = -g w` and
`β = f w` for a smooth function `w`. This is the exactness in the middle term, stated for
functions. -/
theorem monicPair_smooth_relation [FiniteDimensional ℝ E] (a b : Fin D → smoothOn V)
    (s : V) (y : Coord 3) {α β : E × Coord 3 → ℝ} (sα : SmoothNear α ((s : E), y))
    (sβ : SmoothNear β ((s : E), y))
    (h : ∀ᶠ x in 𝓝 ((s : E), y),
      α x * value (monicForm a 1) x + β x * value (monicForm b 2) x = 0) :
    ∃ w : E × Coord 3 → ℝ, SmoothNear w ((s : E), y) ∧ ∀ᶠ x in 𝓝 ((s : E), y),
      α x = -(value (monicForm b 2) x * w x) ∧ β x = value (monicForm a 1) x * w x := by
  have smooth (i : Fin 2) : SmoothNear (![α, β] i) ((s : E), y) := by
    fin_cases i
    exacts [sα, sβ]
  obtain ⟨z, hz⟩ := ((monicPair_resolution a b s y).2.1 fun i ↦ germAt (smooth i)).mp (by
    rw [generatedMap_germAt]
    refine Germ.coe_eq.mpr ?_
    filter_upwards [h] with x hx
    rw [Fin.sum_univ_two]
    change α x • value (monicForm a 1) x • euler x + β x • value (monicForm b 2) x • euler x = 0
    rw [smul_smul, smul_smul, ← add_smul, hx, zero_smul])
  obtain ⟨w, sw, hw⟩ := exists_germAt (z 0)
  rw [monicPairs_relation_mulVec, ← hw] at hz
  have first : germAt sα = germAt ((smoothNear_value (monicForm b 2) s y).mul sw).neg :=
    (congrFun hz 0).symm
  have second : germAt sβ = germAt ((smoothNear_value (monicForm a 1) s y).mul sw) :=
    (congrFun hz 1).symm
  exact ⟨w, sw, (germAt_eq_iff.mp first).and (germAt_eq_iff.mp second)⟩

/-- **The cubic pair** `f = y³ - a x³`, `g = z³ - b x³`, for arbitrary smooth functions `a` and `b`
of the parameter: if `α f + β g = 0` near a point, with smooth `α` and `β`, then `α = -g w` and
`β = f w` for a smooth function `w`. -/
theorem cubicPair_relation [FiniteDimensional ℝ E] (a b : smoothOn V) (s : V) (y : Coord 3)
    {α β : E × Coord 3 → ℝ} (sα : SmoothNear α ((s : E), y)) (sβ : SmoothNear β ((s : E), y))
    (h : ∀ᶠ x in 𝓝 ((s : E), y), α x * value (X 1 ^ 3 - C a * X 0 ^ 3 : Poly V 3) x +
      β x * value (X 2 ^ 3 - C b * X 0 ^ 3 : Poly V 3) x = 0) :
    ∃ w : E × Coord 3 → ℝ, SmoothNear w ((s : E), y) ∧ ∀ᶠ x in 𝓝 ((s : E), y),
      α x = -(value (X 2 ^ 3 - C b * X 0 ^ 3 : Poly V 3) x * w x) ∧
        β x = value (X 1 ^ 3 - C a * X 0 ^ 3 : Poly V 3) x * w x := by
  simp only [← monicForm_cubic] at h ⊢
  exact monicPair_smooth_relation _ _ s y sα sβ h

/-- A real function `r` with `r(s)³ = s` near `s = 0` is not differentiable at `0`. So for
`a(s) = s` the form `y³ - a(s) x³` has no linear factor `y - r(s) x` with a smooth function `r`. -/
theorem not_differentiableAt_cubeRoot {r : ℝ → ℝ} (hr : ∀ᶠ s in 𝓝 0, r s ^ 3 = s) :
    ¬ DifferentiableAt ℝ r 0 := by
  intro h
  have cube := h.hasDerivAt.pow 3
  rw [(pow_eq_zero_iff three_ne_zero).mp hr.self_of_nhds] at cube
  simpa using ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hr).unique cube

end Resolution
