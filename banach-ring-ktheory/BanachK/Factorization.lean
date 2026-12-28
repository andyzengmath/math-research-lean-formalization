module

public import BanachK.MatrixNorm
public import BanachK.Patching
public import BanachK.WienerRing
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Factorization and the comparison with the Wiener ring

Let `P` be an additive map of a complete normed ring `B` with `‖P x‖ ≤ ‖x‖`, and let `Bm` and `Bp`
be complete normed rings with unital ring homomorphisms to `B` which do not decrease norms, such
that `P x` comes from `Bm` and `x - P x` comes from `Bp` for all `x`. An element `1 + e` with
`‖e‖ ≤ 1 / 4` is the product of the image of a unit of `Bm` and that of a unit of `Bp`
(`exists_factorization`). For matrices over the Wiener ring of a normed ring `E` and the truncation
to nonnegative or to nonpositive exponents this gives factorizations in both orders
(`exists_unit_mul_unit`).

Every matrix `whitehead u v` over the Wiener ring is a matrix near `1` times a matrix
`whitehead u' v'`, where the entries of `u'` and `v'` are Laurent polynomials
(`exists_whitehead_approx`). For complete `E` this gives the factorizations needed to patch
idempotents, first along the square with corners `E[z⁻¹]`, `Wiener.bddBelow E`, `Wiener.nonpos E`
and `Wiener E` (`factors_neg`), and then along the square with corners `E[z]`, `E[z, z⁻¹]`,
`Wiener.nonneg E` and `Wiener.bddBelow E` (`factors_pos`). The result is
`mem_extendedClasses_of_wiener`: a class in `K₀(E[z, z⁻¹])` which over the Wiener ring becomes a sum
of classes from `Wiener.nonneg E` and `Wiener.nonpos E` is already a sum of classes from `E[z]` and
`E[z⁻¹]`.
-/

@[expose] public section

namespace BanachK

open Matrix Polynomial LaurentPolynomial

section Abstract

variable {B : Type*} [NormedRing B] [CompleteSpace B]

/-- The equation `b = -P (e + L b)` has a solution of norm at most `1 / 3`, by the contraction
mapping theorem. -/
theorem exists_fixedPoint (P L : B →+ B) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (hL : ∀ x, ‖L x‖ ≤ 1 / 4 * ‖x‖)
    {e : B} (he : ‖e‖ ≤ 1 / 4) : ∃ b : B, b = -P (e + L b) ∧ ‖b‖ ≤ 1 / 3 := by
  let Φ : B → B := fun b ↦ -P (e + L b)
  have hΦ : ContractingWith (1 / 4) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have h : Φ x - Φ y = -P (L (x - y)) := by
      simp only [Φ, map_add, map_sub]
      abel
    rw [h, norm_neg]
    simpa using (hP _).trans (hL (x - y))
  refine ⟨hΦ.fixedPoint Φ, hΦ.fixedPoint_isFixedPt.symm, ?_⟩
  have h₁ : hΦ.fixedPoint Φ = -P (e + L (hΦ.fixedPoint Φ)) := hΦ.fixedPoint_isFixedPt.symm
  have h₂ : ‖hΦ.fixedPoint Φ‖ ≤ ‖e‖ + ‖L (hΦ.fixedPoint Φ)‖ := by
    conv_lhs => rw [h₁, norm_neg]
    exact (hP _).trans (norm_add_le _ _)
  have h₃ := hL (hΦ.fixedPoint Φ)
  linarith

variable {Bm Bp : Type*} [NormedRing Bm] [CompleteSpace Bm] [NormedRing Bp] [CompleteSpace Bp]

/-- Let `P` be an additive map of a complete normed ring `B` with `‖P x‖ ≤ ‖x‖` such that `P x`
comes from `Bm` and `x - P x` comes from `Bp`, for complete normed rings `Bm` and `Bp` with unital
ring homomorphisms to `B` which do not decrease norms. An element near `1` is the image of a unit of
`Bm` times that of a unit of `Bp`. -/
theorem exists_factorization (P : B →+ B) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (jm : Bm →+* B) (jp : Bp →+* B)
    (hjm : ∀ x, ‖x‖ ≤ ‖jm x‖) (hjp : ∀ x, ‖x‖ ≤ ‖jp x‖) (hPm : ∀ x, ∃ y, jm y = P x)
    (hPp : ∀ x, ∃ y, jp y = x - P x) {e : B} (he : ‖e‖ ≤ 1 / 4) :
    ∃ (a : Bmˣ) (c : Bpˣ), 1 + e = jm a * jp c := by
  obtain ⟨b, hb, hb'⟩ := exists_fixedPoint P (AddMonoidHom.mulRight e) hP
    (fun x ↦ (norm_mul_le x e).trans (by nlinarith [norm_nonneg x])) he
  rw [AddMonoidHom.coe_mulRight] at hb
  -- `b` comes from `Bm`, and `(1 + b) * (1 + e) - 1` comes from `Bp`
  obtain ⟨y, hy⟩ := hPm (-(e + b * e))
  obtain ⟨z, hz⟩ := hPp (e + b * e)
  rw [map_neg, ← hb] at hy
  rw [sub_eq_neg_add, ← hb] at hz
  have hy' : ‖-y‖ < 1 := by
    rw [norm_neg]
    exact (hjm y).trans_lt (by rw [hy]; linarith)
  have hz' : ‖-z‖ < 1 := by
    rw [norm_neg]
    refine (hjp z).trans_lt ?_
    rw [hz]
    nlinarith [norm_add_le b (e + b * e), norm_add_le e (b * e), norm_mul_le b e, norm_nonneg b,
      norm_nonneg e]
  refine ⟨(Units.oneSub _ hy')⁻¹, Units.oneSub _ hz', ?_⟩
  have h : jp (Units.oneSub _ hz').val = jm (Units.oneSub _ hy').val * (1 + e) := by
    simp only [Units.val_oneSub, sub_neg_eq_add, map_add, map_one, hy, hz]
    noncomm_ring
  rw [h, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

end Abstract

open scoped Matrix.Norms.Operator

universe u

variable {E : Type u} [NormedRing E]

section Matrices

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Let `S` and `S'` be additive submonoids of `ℤ` with union `ℤ`. A matrix near `1` over the Wiener
ring is the product of an invertible matrix over `Wiener.supported S` and an invertible matrix over
`Wiener.supported S'`. -/
theorem exists_unit_mul_unit (S S' : AddSubmonoid ℤ) (h : (S : Set ℤ)ᶜ ⊆ S')
    {W : (Matrix N N (Wiener E))ˣ} (hW : ‖W.val - 1‖ ≤ 1 / 4) :
    ∃ (a : (Matrix N N (Wiener.supported (E := E) S))ˣ)
      (c : (Matrix N N (Wiener.supported (E := E) S'))ˣ),
      W = mapUnit (Wiener.supported S).subtype a * mapUnit (Wiener.supported S').subtype c := by
  have hj (S : AddSubmonoid ℤ) (M : Matrix N N (Wiener.supported (E := E) S)) :
      ‖M‖ ≤ ‖(Wiener.supported S).subtype.mapMatrix M‖ :=
    norm_le_of_row_sum_le (norm_nonneg _)
      (row_sum_le_norm ((Wiener.supported S).subtype.mapMatrix M))
  have hP (M : Matrix N N (Wiener E)) : ‖(Wiener.trunc (S : Set ℤ)).mapMatrix M‖ ≤ ‖M‖ :=
    norm_matrixMap_le _ (Wiener.norm_trunc_le _) M
  have h₁ (M : Matrix N N (Wiener E)) : ∃ M' : Matrix N N (Wiener.supported (E := E) S),
      (Wiener.supported S).subtype.mapMatrix M' = (Wiener.trunc (S : Set ℤ)).mapMatrix M :=
    ⟨.of fun i j ↦ ⟨_, Wiener.trunc_mem_supported S subset_rfl (M i j)⟩, rfl⟩
  have h₂ (M : Matrix N N (Wiener E)) : ∃ M' : Matrix N N (Wiener.supported (E := E) S'),
      (Wiener.supported S').subtype.mapMatrix M' = M - (Wiener.trunc (S : Set ℤ)).mapMatrix M :=
    ⟨.of fun i j ↦ ⟨_, Wiener.trunc_mem_supported S' h (M i j)⟩, by
      ext i j; exact eq_sub_of_add_eq' (Wiener.trunc_add_trunc_compl S (M i j))⟩
  obtain ⟨a, c, hac⟩ := exists_factorization _ hP _ _ (hj S) (hj S') h₁ h₂ hW
  exact ⟨a, c, Units.ext ((add_sub_cancel _ _).symm.trans hac)⟩

end Matrices

section Approximation

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The matrix `whitehead u v` over the Wiener ring is, up to a factor near `1`, the matrix
`whitehead u' v'` for two matrices `u'` and `v'` of Laurent polynomials. -/
theorem exists_whitehead_approx (u : Matrix n m (Wiener E)) (v : Matrix m n (Wiener E)) :
    ∃ (u' : Matrix n m E[T;T⁻¹]) (v' : Matrix m n E[T;T⁻¹]),
      ‖(whitehead u v *
        (whitehead (u'.map (toWiener E)) (v'.map (toWiener E)))⁻¹).val - 1‖ < 1 / 4 := by
  let Φ : Matrix n m (Wiener E) × Matrix m n (Wiener E) → Matrix (m ⊕ n) (m ⊕ n) (Wiener E) :=
    fun p ↦ (whitehead u v).val * (whitehead p.1 p.2)⁻¹.val - 1
  have hΦ : Continuous Φ :=
    (continuous_const.mul continuous_whitehead_inv).sub continuous_const
  have hopen : IsOpen {p | ‖Φ p‖ < 1 / 4} := isOpen_lt hΦ.norm continuous_const
  have hdense : DenseRange (Prod.map (fun M : Matrix n m E[T;T⁻¹] ↦ M.map (toWiener E))
      fun M : Matrix m n E[T;T⁻¹] ↦ M.map (toWiener E)) :=
    (denseRange_matrixMap _ Wiener.denseRange_toWiener).prodMap
      (denseRange_matrixMap _ Wiener.denseRange_toWiener)
  obtain ⟨p, hp⟩ := hdense.exists_mem_open hopen ⟨(u, v), by
    change ‖(whitehead u v).val * (whitehead u v)⁻¹.val - 1‖ < 1 / 4
    rw [Units.mul_inv, sub_self, norm_zero]
    norm_num⟩
  exact ⟨p.1, p.2, hp⟩

end Approximation

section Squares

variable (E) in
/-- The inclusion of Laurent polynomials in the series with finitely many negative powers. -/
noncomputable def laurentToBddBelow : E[T;T⁻¹] →+* Wiener.bddBelow E :=
  (toWiener E).codRestrict _ Wiener.toWiener_mem_bddBelow

variable (E) in
/-- The inclusion of `E[z]` in the series in nonnegative powers. -/
noncomputable def polyToNonneg : E[X] →+* Wiener.nonneg E :=
  ((toWiener E).comp (posInclusion E)).codRestrict _ Wiener.toWiener_posInclusion_mem

variable (E) in
/-- The inclusion of `E[z⁻¹]` in the series in nonpositive powers. -/
noncomputable def polyToNonpos : E[X] →+* Wiener.nonpos E :=
  ((toWiener E).comp (negInclusion E)).codRestrict _ Wiener.toWiener_negInclusion_mem

variable (E) in
/-- The inclusion of the series in nonnegative powers in those with finitely many negative ones. -/
noncomputable def nonnegToBddBelow : Wiener.nonneg E →+* Wiener.bddBelow E :=
  Subring.inclusion Wiener.nonneg_le_bddBelow

@[simp]
theorem coe_laurentToBddBelow (f : E[T;T⁻¹]) :
    (laurentToBddBelow E f : Wiener E) = toWiener E f := rfl

@[simp]
theorem coe_polyToNonneg (p : E[X]) :
    (polyToNonneg E p : Wiener E) = toWiener E (posInclusion E p) := rfl

@[simp]
theorem coe_polyToNonpos (p : E[X]) :
    (polyToNonpos E p : Wiener E) = toWiener E (negInclusion E p) := rfl

@[simp]
theorem coe_nonnegToBddBelow (x : Wiener.nonneg E) :
    (nonnegToBddBelow E x : Wiener E) = x := rfl

/-- For complete `E`, the square with corners `E[z⁻¹]`, `Wiener.bddBelow E`, `Wiener.nonpos E` and
`Wiener E` is a pullback square. -/
theorem pullbackSquare_neg [CompleteSpace E] : PullbackSquare
    ((laurentToBddBelow E).comp (negInclusion E)) (polyToNonpos E) (Wiener.bddBelow E).subtype
      (Wiener.nonpos E).subtype where
  comm _ := rfl
  exists_lift a₁ a₂ h := by
    have h' : (a₁ : Wiener E) = a₂ := h
    obtain ⟨p, hp⟩ := Wiener.exists_toWiener_negInclusion_eq a₂.property (h' ▸ a₁.property)
    exact ⟨p, Subtype.ext (hp.trans h'.symm), Subtype.ext hp⟩
  ext a b h _ :=
    negInclusion_injective (Wiener.toWiener_injective (congrArg Subtype.val h))

/-- The square with corners `E[z]`, `E[z, z⁻¹]`, `Wiener.nonneg E` and `Wiener.bddBelow E` is a
pullback square. -/
theorem pullbackSquare_pos : PullbackSquare (posInclusion E) (polyToNonneg E)
    (laurentToBddBelow E) (nonnegToBddBelow E) where
  comm _ := rfl
  exists_lift a₁ a₂ h := by
    have h' : toWiener E a₁ = a₂ := congrArg Subtype.val h
    obtain ⟨p, hp⟩ := Wiener.exists_posInclusion_eq_of_mem_nonneg (h' ▸ a₂.property)
    exact ⟨p, hp, Subtype.ext (by rw [coe_polyToNonneg, hp, h'])⟩
  ext _ _ h _ := posInclusion_injective h

/-- The factorizations needed to patch along `pullbackSquare_neg`. -/
theorem factors_neg : Factors (Wiener.bddBelow E).subtype (Wiener.nonpos E).subtype := by
  intro m n _ _ _ _ u v
  obtain ⟨u', v', h⟩ := exists_whitehead_approx u v
  obtain ⟨a, c, hac⟩ := exists_unit_mul_unit Wiener.nonposExponents Wiener.nonnegExponents
    (fun n hn ↦ (le_total 0 n).resolve_right hn) h.le
  refine ⟨mapUnit (nonnegToBddBelow E) c *
    whitehead (u'.map (laurentToBddBelow E)) (v'.map (laurentToBddBelow E)), a, ?_⟩
  rw [map_mul, mapUnit_whitehead, ← mul_assoc, ← mul_inv_eq_iff_eq_mul]
  exact hac

/-- For complete `E`, the factorizations needed to patch along `pullbackSquare_pos`. -/
theorem factors_pos [CompleteSpace E] : Factors (laurentToBddBelow E) (nonnegToBddBelow E) := by
  intro m n _ _ _ _ u v
  obtain ⟨u', v', h⟩ := exists_whitehead_approx (u.map (Wiener.bddBelow E).subtype)
    (v.map (Wiener.bddBelow E).subtype)
  obtain ⟨c, a, hac⟩ := exists_unit_mul_unit Wiener.nonnegExponents Wiener.nonposExponents
    (fun n hn ↦ (le_total 0 n).resolve_left hn) h.le
  -- `a` also comes from an invertible matrix over `Wiener.bddBelow E`, so it comes from `E[z⁻¹]`
  obtain ⟨g, hg, -⟩ := pullbackSquare_neg.exists_unit
    ((mapUnit (nonnegToBddBelow E) c)⁻¹ * (whitehead u v *
      (whitehead (u'.map (laurentToBddBelow E)) (v'.map (laurentToBddBelow E)))⁻¹)) a (by
      rw [map_mul, map_inv, map_mul, map_inv, mapUnit_whitehead, mapUnit_whitehead,
        inv_mul_eq_iff_eq_mul]
      exact hac)
  refine ⟨mapUnit (negInclusion E) g * whitehead u' v', c, ?_⟩
  have hg' : mapUnit (laurentToBddBelow E) (mapUnit (negInclusion E) g) = _ := hg
  rw [map_mul, hg', mapUnit_whitehead, mul_assoc, inv_mul_cancel_right, mul_inv_cancel_left]

end Squares

/-- **Comparison with the Wiener ring.** Let `E` be a complete normed ring. A class in
`K₀(E[z, z⁻¹])` which over the Wiener ring is a sum of classes from `Wiener.nonneg E` and
`Wiener.nonpos E` is a sum of classes extended from `E[z]` and `E[z⁻¹]`. -/
theorem mem_extendedClasses_of_wiener [CompleteSpace E] (x : KZero E[T;T⁻¹])
    (yp : KZero (Wiener.nonneg E)) (ym : KZero (Wiener.nonpos E))
    (h : KZero.map (toWiener E) x =
      KZero.map (Wiener.nonneg E).subtype yp + KZero.map (Wiener.nonpos E).subtype ym) :
    x ∈ extendedClasses E := by
  obtain ⟨w, hw₁, -⟩ := KZero.exists_of_factors pullbackSquare_neg factors_neg
    (KZero.map (laurentToBddBelow E) x - KZero.map (nonnegToBddBelow E) yp) ym (by
      rw [map_sub, KZero.map_map, KZero.map_map, sub_eq_iff_eq_add']
      exact h)
  obtain ⟨w', hw₁', -⟩ := KZero.exists_of_factors pullbackSquare_pos factors_pos
    (x - KZero.map (negInclusion E) w) yp (by
      rw [map_sub, KZero.map_map, hw₁, sub_sub_cancel])
  exact mem_extendedClasses.2 ⟨w', w, by rw [hw₁', sub_add_cancel]⟩

end BanachK
