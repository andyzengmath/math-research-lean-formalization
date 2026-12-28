module

public import Resolution.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Data.Fintype.Order

/-!
# Exactness after evaluation

Dividing by one regular element costs one step of exactness. Killing all but one of the variables
of a homogeneous complex, and then setting the last variable equal to one, evaluates it at a
nonzero point.
-/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped Matrix

namespace Resolution

/-- `Syz k D` says that `D` is followed by `k` further matrices, with exactness at the target of
`D` and at the targets of all but the last of these matrices. -/
def Syz {R : Type} [CommRing R] : ℕ → ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) R → Prop
  | 0, _, _, _ => True
  | k + 1, m, _, D => ∃ (l : ℕ) (D' : Matrix (Fin l) (Fin m) R),
      Function.Exact D.mulVec D'.mulVec ∧ Syz k D'

section Quotient

variable {R S : Type} [CommRing R] [CommRing S] {a b e f : ℕ}

/-- An exact pair of matrices has product zero after any change of rings. -/
private theorem map_mulVec_map_mulVec (π : R →+* S) {M : Matrix (Fin a) (Fin b) R}
    {N : Matrix (Fin b) (Fin e) R} (h : Function.Exact N.mulVec M.mulVec) (t : Fin e → S) :
    M.map π *ᵥ (N.map π *ᵥ t) = 0 := by
  have zero : M * N = 0 := Matrix.ext_of_mulVec_single fun j ↦ by
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact (h _).mpr ⟨_, rfl⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, zero, Matrix.map_zero _ (map_zero π),
    Matrix.zero_mulVec]

/-- A surjective change of rings preserves exactness of a pair of matrices when every vector
annihilated after the change lifts to an annihilated vector. -/
private theorem exact_map_of_lift (π : R →+* S) (surj : Function.Surjective π)
    {M : Matrix (Fin a) (Fin b) R} {N : Matrix (Fin b) (Fin e) R}
    (h : Function.Exact N.mulVec M.mulVec)
    (lift : ∀ u, (∀ i, π ((M *ᵥ u) i) = 0) → ∃ u', M *ᵥ u' = 0 ∧ ∀ i, π (u' i) = π (u i)) :
    Function.Exact (N.map π).mulVec (M.map π).mulVec := by
  intro v
  constructor
  · intro hv
    choose u hu using fun i ↦ surj (v i)
    obtain rfl : π ∘ u = v := funext hu
    obtain ⟨u', zero, eq⟩ := lift u fun i ↦ (RingHom.map_mulVec π M u i).trans (congrFun hv i)
    obtain ⟨t, rfl⟩ := (h u').mp zero
    exact ⟨π ∘ t, funext fun i ↦ (RingHom.map_mulVec π N t i).symm.trans (eq i)⟩
  · rintro ⟨t, rfl⟩
    exact map_mulVec_map_mulVec π h t

/-- A bijective change of rings preserves exactness of a pair of matrices. -/
private theorem exact_map_of_bijective (π : R →+* S) (bij : Function.Bijective π)
    {M : Matrix (Fin a) (Fin b) R} {N : Matrix (Fin b) (Fin e) R}
    (h : Function.Exact N.mulVec M.mulVec) :
    Function.Exact (N.map π).mulVec (M.map π).mulVec :=
  exact_map_of_lift π bij.2 h fun u hu ↦
    ⟨u, funext fun i ↦ (map_eq_zero_iff π bij.1).mp (hu i), fun _ ↦ rfl⟩

/-- Exactness at two consecutive terms gives exactness at the first one modulo a regular
element. -/
theorem exact_map_of_regular (π : R →+* S) (surj : Function.Surjective π) {x : R}
    (reg : ∀ r, x * r = 0 → r = 0) (ker : ∀ r, π r = 0 ↔ x ∣ r)
    {L : Matrix (Fin a) (Fin b) R} {M : Matrix (Fin b) (Fin e) R} {N : Matrix (Fin e) (Fin f) R}
    (h₁ : Function.Exact N.mulVec M.mulVec) (h₂ : Function.Exact M.mulVec L.mulVec) :
    Function.Exact (N.map π).mulVec (M.map π).mulVec := by
  refine exact_map_of_lift π surj h₁ fun u hu ↦ ?_
  choose w hw using fun i ↦ (ker _).mp (hu i)
  have divided : M *ᵥ u = x • w := funext hw
  have zero : L *ᵥ w = 0 := funext fun i ↦ reg _ <| by
    have := (h₂ (M *ᵥ u)).mpr ⟨u, rfl⟩
    rw [divided, Matrix.mulVec_smul] at this
    exact congrFun this i
  obtain ⟨u', hu'⟩ := (h₂ w).mp zero
  refine ⟨u - x • u', ?_, fun i ↦ ?_⟩
  · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, divided, hu', sub_self]
  · simp [(ker x).mpr dvd_rfl]

/-- A bijective change of rings preserves chains of exact steps. -/
private theorem Syz.map_of_bijective (π : R →+* S) (bij : Function.Bijective π) :
    ∀ {k m n : ℕ} {D : Matrix (Fin m) (Fin n) R}, Syz k D → Syz k (D.map π)
  | 0, _, _, _, _ => trivial
  | _ + 1, _, _, _, ⟨l, D', h, syz⟩ =>
    ⟨l, D'.map π, exact_map_of_bijective π bij h, syz.map_of_bijective π bij⟩

/-- Modulo a regular element, a chain of exact steps loses its last step. -/
private theorem Syz.map_of_regular (π : R →+* S) (surj : Function.Surjective π) {x : R}
    (reg : ∀ r, x * r = 0 → r = 0) (ker : ∀ r, π r = 0 ↔ x ∣ r) :
    ∀ {k m n : ℕ} {D : Matrix (Fin m) (Fin n) R}, Syz (k + 1) D → Syz k (D.map π)
  | 0, _, _, _, _ => trivial
  | _ + 1, _, _, _, ⟨l, D', h, syz⟩ =>
    have ⟨_, _, next, _⟩ := syz
    ⟨l, D'.map π, exact_map_of_regular π surj reg ker h next, syz.map_of_regular π surj reg ker⟩

/-- Setting `k` variables to zero preserves exactness at a term followed by `k` exact steps. -/
theorem exact_constantCoeff {k : ℕ} {M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin k) R)}
    {N : Matrix (Fin b) (Fin e) (MvPolynomial (Fin k) R)} (h : Function.Exact N.mulVec M.mulVec)
    (syz : Syz k M) :
    Function.Exact (N.map constantCoeff).mulVec (M.map constantCoeff).mulVec := by
  induction k with
  | zero =>
    refine exact_map_of_bijective constantCoeff ⟨fun p q eq ↦ ?_, fun r ↦ ⟨C r, by simp⟩⟩ h
    rw [eq_C_of_isEmpty p, eq_C_of_isEmpty q]
    exact congrArg C eq
  | succ k ih =>
    let π : MvPolynomial (Fin (k + 1)) R →+* MvPolynomial (Fin k) R :=
      Polynomial.constantCoeff.comp (RingHomClass.toRingHom (finSuccEquiv R k))
    have surj : Function.Surjective π := fun p ↦
      ⟨(finSuccEquiv R k).symm (Polynomial.C p), by simp [π]⟩
    have ker (r) : π r = 0 ↔ X 0 ∣ r := by
      rw [← map_dvd_iff (finSuccEquiv R k), finSuccEquiv_X_zero, Polynomial.X_dvd_iff]
      rfl
    have reg (r : MvPolynomial (Fin (k + 1)) R) (hr : X 0 * r = 0) : r = 0 :=
      isRegular_X.left (hr.trans (mul_zero _).symm)
    have comp : constantCoeff.comp π = constantCoeff := by
      refine ringHom_ext (fun r ↦ ?_) (Fin.cases ?_ fun i ↦ ?_)
      · simp [π, finSuccEquiv_apply]
      · simp [π, finSuccEquiv_X_zero]
      · simp [π, finSuccEquiv_X_succ]
    have ⟨_, _, next, _⟩ := syz
    have step := ih (exact_map_of_regular π surj reg ker h next) (syz.map_of_regular π surj reg ker)
    rwa [Matrix.map_map, Matrix.map_map, ← RingHom.coe_comp, comp] at step

end Quotient

/-- The restriction of a polynomial to the line through `y`, as a polynomial in the parameter of
the line. -/
private def onLine {c : ℕ} (y : Coord c) : MvPolynomial (Fin c) ℝ →ₐ[ℝ] Polynomial ℝ :=
  aeval fun i ↦ y i • Polynomial.X

/-- On the line through `y`, a homogeneous polynomial is its value at `y` times a power of the
parameter. -/
private theorem onLine_eq {c : ℕ} (y : Coord c) {p : MvPolynomial (Fin c) ℝ} {d : ℤ}
    (hp : ∀ k, p.coeff k ≠ 0 → (k.degree : ℤ) = d) :
    onLine y p = eval y p • Polynomial.X ^ d.toNat := by
  rw [onLine, aeval_def, eval₂_eq', eval_eq', Finset.sum_smul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have degree : ∑ i, k i = d.toNat := by
    have := hp k (mem_support_iff.mp hk)
    rw [Finsupp.degree_eq_sum] at this
    omega
  simp_rw [← Algebra.smul_def, smul_pow, Finset.prod_smul, Finset.prod_pow_eq_pow_sum, degree,
    smul_smul]

/-- In suitable coordinates, restriction to the line through a nonzero point sets all but one of
the variables to zero. -/
private theorem exists_coordinates {k : ℕ} {y : Coord (k + 1)} (hy : y ≠ 0) :
    ∃ Φ : MvPolynomial (Fin (k + 1)) ℝ →+* MvPolynomial (Fin k) (Polynomial ℝ),
      Function.Bijective Φ ∧ constantCoeff.comp Φ = onLine y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  replace hi : y i ≠ 0 := hi
  let Φ : MvPolynomial (Fin (k + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin k) (Polynomial ℝ) :=
    aeval fun j ↦ y j • C Polynomial.X + i.insertNth (α := fun _ ↦ _) 0 X j
  let Ψ : MvPolynomial (Fin k) (Polynomial ℝ) →ₐ[ℝ] MvPolynomial (Fin (k + 1)) ℝ :=
    aevalTower (Polynomial.aeval ((y i)⁻¹ • X i))
      fun j ↦ X (i.succAbove j) - y (i.succAbove j) • (y i)⁻¹ • X i
  have left : Ψ.comp Φ = AlgHom.id ℝ _ := by
    refine algHom_ext fun j ↦ ?_
    induction j using i.succAboveCases with
    | x => simp [Φ, Ψ, hi]
    | p j => simp [Φ, Ψ]
  have right : Φ.comp Ψ = AlgHom.id ℝ _ := by
    refine algHom_ext' (Polynomial.algHom_ext ?_) fun j ↦ ?_
    · simp [Φ, Ψ, hi]
    · simp [Φ, Ψ, hi]
  refine ⟨Φ, Function.bijective_iff_has_inverse.mpr ⟨Ψ, DFunLike.congr_fun left,
    DFunLike.congr_fun right⟩, ringHom_ext (fun r ↦ ?_) fun j ↦ ?_⟩
  · simp [Φ, onLine]
  · induction j using i.succAboveCases with
    | x => simp [Φ, onLine]
    | p j => simp [Φ, onLine]

/-- Exactness at a term followed by `c - 1` exact steps survives restriction to the line through a
nonzero point. -/
private theorem exact_onLine {c a b e : ℕ} {M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin c) ℝ)}
    {N : Matrix (Fin b) (Fin e) (MvPolynomial (Fin c) ℝ)} (h : Function.Exact N.mulVec M.mulVec)
    (syz : Syz (c - 1) M) {y : Coord c} (hy : y ≠ 0) :
    Function.Exact (N.map (onLine y)).mulVec (M.map (onLine y)).mulVec := by
  cases c with
  | zero => exact absurd (Subsingleton.elim y 0) hy
  | succ k =>
    obtain ⟨Φ, bij, comp⟩ := exists_coordinates hy
    have step := exact_constantCoeff (exact_map_of_bijective Φ bij h) (syz.map_of_bijective Φ bij)
    rw [Matrix.map_map, Matrix.map_map, ← RingHom.coe_comp, comp] at step
    exact step

/-- A homogeneous complex in `c` variables is exact after evaluation at a nonzero point, at every
term followed by `c - 1` exact steps. -/
theorem exact_eval {c a b e : ℕ} {w₀ : Fin a → ℤ} {w₁ : Fin b → ℤ} {w₂ : Fin e → ℤ}
    {M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin c) ℝ)}
    {N : Matrix (Fin b) (Fin e) (MvPolynomial (Fin c) ℝ)} (hM : Homogeneous w₀ w₁ M)
    (hN : Homogeneous w₁ w₂ N) (h : Function.Exact N.mulVec M.mulVec) (syz : Syz (c - 1) M)
    {y : Coord c} (hy : y ≠ 0) :
    Function.Exact (N.map (eval y)).mulVec (M.map (eval y)).mulVec := by
  refine fun v ↦ ⟨fun hv ↦ ?_, ?_⟩
  · obtain ⟨K, hK⟩ := Finite.exists_le w₁
    let g : Fin b → Polynomial ℝ := fun j ↦ v j • Polynomial.X ^ (K - w₁ j).toNat
    have term (i j) : onLine y (M i j) * g j =
        (eval y (M i j) * v j) • Polynomial.X ^ (K - w₀ i).toNat := by
      rw [onLine_eq y (hM i j), smul_mul_smul_comm, ← pow_add]
      by_cases zero : M i j = 0
      · simp [zero]
      · obtain ⟨k, hk⟩ := ne_zero_iff.mp zero
        have degree := hM i j k hk
        have le := hK j
        congr 2
        omega
    have hg : M.map (onLine y) *ᵥ g = 0 := funext fun i ↦ by
      calc ∑ j, onLine y (M i j) * g j
          = (∑ j, eval y (M i j) * v j) • Polynomial.X ^ (K - w₀ i).toNat := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j _ ↦ term i j
        _ = 0 := by rw [show ∑ j, eval y (M i j) * v j = 0 from congrFun hv i, zero_smul]
    obtain ⟨u, hu⟩ := (exact_onLine h syz hy g).mp hg
    refine ⟨fun j ↦ (u j).eval 1, funext fun i ↦ ?_⟩
    calc ∑ j, eval y (N i j) * (u j).eval 1
        = (∑ j, onLine y (N i j) * u j).eval 1 := by
          simp [Polynomial.eval_finsetSum, onLine_eq y (hN i _)]
      _ = (g i).eval 1 := congrArg (Polynomial.eval 1) (congrFun hu i)
      _ = v i := by simp [g]
  · rintro ⟨t, rfl⟩
    exact map_mulVec_map_mulVec (eval y) h t

end Resolution
