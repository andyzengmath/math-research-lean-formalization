module

public import EndpointMatrices.Taylor
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.UnitInterval

/-!
# Idempotent matrices of smooth functions and of formal power series

This file proves Lemma 5.1: an idempotent matrix over `C^∞_ext([a, b]; ℂ)` or over `ℂ⟦X⟧` is
conjugate to a diagonal matrix with entries `1, …, 1, 0, …, 0`.

Two idempotents `p` and `q` of a ring are conjugate if `p q + (1 - p) (1 - q)` is a unit. Over the
ring of an interval this is applied to the idempotent matrices `x ↦ P(a + t (x - a))` with
`0 ≤ t ≤ 1`: their conjugacy class does not change locally in `t`, so `P` is conjugate to the
constant matrix `P(a)`. Over `ℂ⟦X⟧` it is applied to `P` and to its constant term. Both cases reduce
to complex matrices, where idempotents of the same rank are conjugate.
-/

@[expose] public section

open Set PowerSeries Matrix
open scoped ContDiff unitInterval

namespace EndpointMatrices

/-- Two idempotents `p` and `q` are conjugate if `p q + (1 - p) (1 - q)` is a unit. -/
theorem isConj_of_isUnit {R : Type*} [Ring R] {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (h : IsUnit (p * q + (1 - p) * (1 - q))) : IsConj p q := by
  obtain ⟨w, hw⟩ := h
  refine IsConj.symm ⟨w, ?_⟩
  rw [SemiconjBy, hw, add_mul, mul_add, mul_assoc, mul_assoc, hq.eq, hq.one_sub_mul_self,
    hp.mul_self_mul, ← mul_assoc, hp.mul_one_sub_self, mul_zero, zero_mul]

section Field

variable {K : Type*} [Field K]

/-- The rank of an idempotent matrix over a field, as an element of the field, is its trace. -/
theorem rank_eq_trace_of_isIdempotentElem {m : Type*} [Fintype m] {P : Matrix m m K}
    (hP : IsIdempotentElem P) : (P.rank : K) = P.trace := by
  have h : IsIdempotentElem P.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← mulVecLin_mul, hP.eq]
  rw [← finrank_range_mulVecLin, ← (LinearMap.IsIdempotentElem.isProj_range _ h).trace,
    trace_mulVecLin_eq]

/-- Idempotent endomorphisms of a finite-dimensional vector space are conjugate if their ranges have
the same dimension. -/
theorem isConj_of_finrank_range_eq {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f g : V →ₗ[K] V} (hf : IsIdempotentElem f) (hg : IsIdempotentElem g)
    (h : Module.finrank K f.range = Module.finrank K g.range) : IsConj f g := by
  have h' : Module.finrank K f.ker = Module.finrank K g.ker := by
    have h₁ := f.finrank_range_add_finrank_ker
    have h₂ := g.finrank_range_add_finrank_ker
    omega
  have hf' := LinearMap.IsIdempotentElem.isProj_range f hf
  have hg' := LinearMap.IsIdempotentElem.isProj_range g hg
  let e := (Submodule.prodEquivOfIsCompl _ _ hf'.isCompl).symm ≪≫ₗ
    ((LinearEquiv.ofFinrankEq _ _ h).prodCongr (LinearEquiv.ofFinrankEq _ _ h')) ≪≫ₗ
      Submodule.prodEquivOfIsCompl _ _ hg'.isCompl
  refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv e, LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨⟨y, z⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl _ _ hf'.isCompl).surjective x
  have hy : f y = y := hf'.map_id _ y.2
  have hz : f z = 0 := z.2
  have hy' (y : g.range) : g y = y := hg'.map_id _ y.2
  have hz' (z : g.ker) : g z = 0 := z.2
  have h₁ : (Submodule.prodEquivOfIsCompl _ _ hf'.isCompl).symm (y : V) = (y, 0) := by simp
  simp [LinearMap.GeneralLinearGroup.ofLinearEquiv, e, hy, hz, hy', hz']

/-- Idempotent matrices over a field are conjugate if they have the same rank. -/
theorem isConj_of_rank_eq {n : Type*} [Fintype n] [DecidableEq n] {P Q : Matrix n n K}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (h : P.rank = Q.rank) : IsConj P Q := by
  have := isConj_of_finrank_range_eq (hP.map toLinAlgEquiv') (hQ.map toLinAlgEquiv')
    (by rwa [← finrank_range_mulVecLin, ← finrank_range_mulVecLin] at h)
  simpa using (toLinAlgEquiv' (R := K) (n := n)).symm.toRingEquiv.toMonoidHom.map_isConj this

theorem rank_eq_of_isConj {n : Type*} [Fintype n] [DecidableEq n] {P Q : Matrix n n K}
    (h : IsConj P Q) : P.rank = Q.rank := by
  obtain ⟨g, hg⟩ := h
  have hdet : IsUnit g.1.det := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
  rw [← rank_mul_eq_right_of_isUnit_det g.1 P hdet, hg.eq,
    rank_mul_eq_left_of_isUnit_det g.1 Q hdet]

end Field

section Diagonal

variable {n d : ℕ}

/-- The diagonal idempotent matrix `diag(1, …, 1, 0, …, 0)` of size `n` with `d` ones, for
`d ≤ n`. -/
def diagIdem (R : Type*) [Zero R] [One R] (n d : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i ↦ if (i : ℕ) < d then 1 else 0

theorem isIdempotentElem_diagIdem (R : Type*) [Semiring R] (n d : ℕ) :
    IsIdempotentElem (diagIdem R n d) := by
  rw [IsIdempotentElem, diagIdem, diagonal_mul_diagonal]
  congr 1
  ext i
  split_ifs <;> simp

theorem map_diagIdem {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n d : ℕ) :
    (diagIdem R n d).map f = diagIdem S n d := by
  rw [diagIdem, diagonal_map (map_zero f), diagIdem]
  congr 1
  ext i
  split_ifs <;> simp

theorem rank_diagIdem {K : Type*} [Field K] (h : d ≤ n) : (diagIdem K n d).rank = d := by
  classical
  simp [diagIdem, rank_diagonal, Fintype.card_subtype, Fin.card_filter_val_lt, h]

/-- A matrix which is conjugate to `diag(1, …, 1, 0, …, 0)` with `d` ones is a product `α β` with
`β α = 1` of size `d`. -/
theorem exists_mul_eq_of_eq_conj_diagIdem {R : Type*} [CommRing R] (hd : d ≤ n)
    {P : Matrix (Fin n) (Fin n) R} {g : GL (Fin n) R}
    (hP : P = g.1 * diagIdem R n d * (g⁻¹).1) :
    ∃ (α : Matrix (Fin n) (Fin d) R) (β : Matrix (Fin d) (Fin n) R), α * β = P ∧ β * α = 1 := by
  let e : Fin d → Fin n := Fin.castLE hd
  let α : Matrix (Fin n) (Fin d) R := (1 : Matrix (Fin n) (Fin n) R).submatrix id e
  let β : Matrix (Fin d) (Fin n) R := (1 : Matrix (Fin n) (Fin n) R).submatrix e id
  have h₁ : α * β = diagIdem R n d := by
    ext i j
    by_cases hi : (i : ℕ) < d
    · obtain ⟨k, rfl⟩ : ∃ k, e k = i := ⟨⟨i, hi⟩, rfl⟩
      rw [Matrix.mul_apply, Fintype.sum_eq_single k fun l hl ↦ by
        simp [α, e, (Fin.castLE_injective hd).eq_iff, hl.symm]]
      simp [α, β, diagIdem, Matrix.one_apply, Matrix.diagonal_apply, hi]
    · have (k : Fin d) : i ≠ e k := fun h ↦ hi (h ▸ k.2)
      simp [α, β, diagIdem, Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply, hi, this]
  have h₂ : β * α = 1 := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, one_mul,
      Matrix.submatrix_one _ (Fin.castLE_injective hd)]
  refine ⟨g.1 * α, β * (g⁻¹).1, ?_, ?_⟩
  · rw [hP, ← h₁]
    simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ g.1, Units.inv_mul, Matrix.one_mul, h₂]

/-- An idempotent matrix over a commutative ring which is conjugate to the image of an idempotent
matrix of rank `d` over a field is conjugate to `diag(1, …, 1, 0, …, 0)` with `d` ones. -/
theorem exists_eq_conj_diagIdem_of_isConj {K R : Type*} [Field K] [CommRing R] (f : K →+* R)
    {P : Matrix (Fin n) (Fin n) R} {P₀ : Matrix (Fin n) (Fin n) K} (hP₀ : IsIdempotentElem P₀)
    (h : IsConj P (P₀.map f)) :
    ∃ g : GL (Fin n) R, P = g.1 * diagIdem R n P₀.rank * (g⁻¹).1 := by
  have h₁ : IsConj P₀ (diagIdem K n P₀.rank) :=
    isConj_of_rank_eq hP₀ (isIdempotentElem_diagIdem K n _)
      (rank_diagIdem ((rank_le_card_width P₀).trans_eq (Fintype.card_fin n))).symm
  have h₂ : IsConj (f.mapMatrix P₀) (f.mapMatrix (diagIdem K n P₀.rank)) :=
    f.mapMatrix.toMonoidHom.map_isConj h₁
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, map_diagIdem] at h₂
  obtain ⟨g, hg⟩ := (h.trans h₂).symm
  exact ⟨g, (Units.eq_mul_inv_iff_mul_eq g).2 hg.eq.symm⟩

end Diagonal

section Interval

variable {a b : ℝ} {n : ℕ}

/-- The point `a + t (x - a)` of `[a, b]`, for `0 ≤ t ≤ 1` and `x` in `[a, b]`. -/
def contractPoint (t : I) (x : Icc a b) : Icc a b :=
  ⟨a + t * (x - a), le_add_of_nonneg_right (mul_nonneg t.2.1 (sub_nonneg.2 x.2.1)), by
    have := mul_le_mul_of_nonneg_right t.2.2 (sub_nonneg.2 x.2.1)
    linarith [x.2.2]⟩

theorem continuous_contractPoint :
    Continuous fun z : I × Icc a b ↦ contractPoint z.1 z.2 := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- The ring homomorphism which sends `f` to the function `x ↦ f(a + t (x - a))`. -/
def contract (t : I) : smoothExt a b →+* smoothExt a b where
  toFun f := ⟨fun x ↦ f.1 (contractPoint t x), by
    obtain ⟨g, hg, hgf⟩ := smoothExt.exists_contDiff_eqOn f
    exact ⟨univ, isOpen_univ, subset_univ _, fun x ↦ g (a + t * (x - a)),
      (hg.comp (by fun_prop)).contDiffOn, fun x ↦ hgf (contractPoint t x)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem isConj_map_contract {P : Matrix (Fin n) (Fin n) (smoothExt a b)} (hP : IsIdempotentElem P)
    (s t : I) : IsConj (P.map (contract s)) (P.map (contract t)) := by
  have hidem (t : I) : IsIdempotentElem (P.map (contract t)) := hP.map (contract t).mapMatrix
  have hloc : IsLocallyConstant fun t : I ↦ ConjClasses.mk (P.map (contract t)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t ↦ ?_
    let N (z : I × Icc a b) : Matrix (Fin n) (Fin n) ℂ :=
      P.map (smoothExt.eval (contractPoint z.1 z.2))
    have hN : Continuous N := continuous_matrix fun i j ↦
      (smoothExt.continuous_coe (P i j)).comp continuous_contractPoint
    have hNt (x : Icc a b) : N (t, x) * N (t, x) = N (t, x) :=
      (hP.map (smoothExt.eval (contractPoint t x)).mapMatrix).eq
    have h : ∀ᶠ s in nhds t, ∀ x : Icc a b,
        (N (s, x) * N (t, x) + (1 - N (s, x)) * (1 - N (t, x))).det ≠ 0 := by
      have hc : Continuous fun z : I × Icc a b ↦
          (N z * N (t, z.2) + (1 - N z) * (1 - N (t, z.2))).det := by fun_prop
      have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := t)
        (P := fun s (x : Icc a b) ↦ (N (s, x) * N (t, x) + (1 - N (s, x)) * (1 - N (t, x))).det ≠ 0)
        fun x _ ↦ hc.continuousAt.eventually_ne (x := (t, x)) (by
          rw [mul_sub, sub_mul, sub_mul, hNt]
          simp)
      simpa using this
    filter_upwards [h] with s hs
    refine ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_of_isUnit (hidem s) (hidem t) ?_)
    refine smoothExt.isUnit_matrix_iff.2 fun x ↦ ?_
    rw [← RingHom.mapMatrix_apply]
    simp only [map_add, map_mul, map_sub, map_one]
    exact hs x
  exact ConjClasses.mk_eq_mk_iff_isConj.1 (hloc.apply_eq_of_preconnectedSpace s t)

/-- An idempotent matrix `P` over `C^∞_ext([a, b]; ℂ)` is conjugate to the constant matrix
`P(a)`. -/
theorem isConj_map_eval_left (h : a ≤ b) {P : Matrix (Fin n) (Fin n) (smoothExt a b)}
    (hP : IsIdempotentElem P) :
    IsConj P ((P.map (smoothExt.eval ⟨a, left_mem_Icc.2 h⟩)).map
      (algebraMap ℂ (smoothExt a b))) := by
  convert isConj_map_contract hP 1 0 using 1
  · ext i j x
    have : contractPoint 1 x = x := Subtype.ext (by simp [contractPoint])
    exact (congrArg (P i j).1 this).symm
  · ext i j x
    have : contractPoint 0 x = ⟨a, left_mem_Icc.2 h⟩ := Subtype.ext (by simp [contractPoint])
    exact (congrArg (P i j).1 this).symm

/-- The first part of Lemma 5.1: an idempotent matrix of extendible smooth functions on `[a, b]` has
constant rank `d`, and it is conjugate to `diag(1, …, 1, 0, …, 0)` with `d` ones. -/
theorem exists_eq_conj_diagIdem (h : a ≤ b) {P : Matrix (Fin n) (Fin n) (smoothExt a b)}
    (hP : IsIdempotentElem P) :
    ∃ d ≤ n, (∀ x, (P.map (smoothExt.eval x)).rank = d) ∧
      ∃ g : GL (Fin n) (smoothExt a b),
        P = g.1 * diagIdem (smoothExt a b) n d * (g⁻¹).1 := by
  let P₀ := P.map (smoothExt.eval ⟨a, left_mem_Icc.2 h⟩)
  have hP₀ : IsIdempotentElem P₀ := hP.map (smoothExt.eval _).mapMatrix
  have hconj := isConj_map_eval_left h hP
  refine ⟨P₀.rank, (rank_le_card_width P₀).trans_eq (Fintype.card_fin n), fun x ↦ ?_,
    exists_eq_conj_diagIdem_of_isConj _ hP₀ hconj⟩
  exact rank_eq_of_isConj ((smoothExt.eval x).mapMatrix.toMonoidHom.map_isConj hconj)

end Interval

/-- The second part of Lemma 5.1: an idempotent matrix of formal power series is conjugate to the
diagonal idempotent matrix determined by the rank of its constant term. -/
theorem exists_eq_conj_diagIdem_powerSeries {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ⟦X⟧}
    (hP : IsIdempotentElem P) :
    (P.map (constantCoeff (R := ℂ))).rank ≤ n ∧
      ∃ g : GL (Fin n) ℂ⟦X⟧,
        P = g.1 * diagIdem ℂ⟦X⟧ n (P.map (constantCoeff (R := ℂ))).rank * (g⁻¹).1 := by
  let P₀ := P.map (constantCoeff (R := ℂ))
  have hP₀ : IsIdempotentElem P₀ := hP.map (constantCoeff (R := ℂ)).mapMatrix
  have hC : (P₀.map (C (R := ℂ))).map (constantCoeff (R := ℂ)) = P₀ := by
    ext i j
    simp
  refine ⟨(rank_le_card_width P₀).trans_eq (Fintype.card_fin n),
    exists_eq_conj_diagIdem_of_isConj (C (R := ℂ)) hP₀
      (isConj_of_isUnit hP (hP₀.map (C (R := ℂ)).mapMatrix) ?_)⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_constantCoeff, RingHom.map_det]
  simp only [map_add, map_mul, map_sub, map_one, RingHom.mapMatrix_apply]
  rw [hC]
  change IsUnit (P₀ * P₀ + (1 - P₀) * (1 - P₀)).det
  rw [mul_sub, sub_mul, sub_mul, hP₀.eq]
  simp

end EndpointMatrices
