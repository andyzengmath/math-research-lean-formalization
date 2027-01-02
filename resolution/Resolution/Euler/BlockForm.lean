module

public import Resolution.Euler.FlatGauge
public import Resolution.Euler.FormalGauge
public import Resolution.Euler.ResidueBlocks
import Resolution.Perfection.Representatives

/-!
# The normal form of an Euler equation with a residue in block form

Let `C(s, y)` be a smooth square matrix on a tube `V × B_ε`, and let `E` be the Euler field in the
normal variables `y`. Let the residue `C(s, 0)` be block diagonal as in `exists_residue_blocks`: the
blocks are numbered by `Option ℤ`, the eigenvalues of the block `some n` are near the integer `n`,
and those of the block `none` are not near an integer. Then there is on a smaller tube a smooth
invertible matrix `G` with `G = 1` on the zero section and `E(G) + G C = M G`, where `M` is in
normal form (`exists_normal_form_of_residue_blocks`): `M(s, 0) = C(s, 0)`, and the entries of `M`
outside of the block `(none, none)` are those of `C(s, 0) + N(s, y)`. Here `N` is a matrix of
polynomials in `y`. Its entries in the blocks `(some l, some n)` with `l > n` are homogeneous of
degree `l - n`, and its other entries vanish. This is the main part of Lemma 3.3 of the paper.

The Taylor series of `G` and `M` are given by `exists_formal_normal_form`. By the relative Borel
lemma (`taylor_surjective`) there are smooth matrices `G₀` and `M` with these Taylor series, and for
the entries of `M` outside of the block `(none, none)` one can take the polynomials `C(s, 0) + N`.
The matrix `E(G₀) + G₀ C - M G₀` is normally flat (`exists_realization`). On a smaller tube `G₀` is
invertible, and `E(G₀) + G₀ C = (M + R) G₀` with a normally flat matrix `R`. Lemma 3.2 of the paper
(`exists_flat_gauge_tube`) gives an invertible matrix `H` with `E(H) + H (M + R) = M H`, and the
matrix `G = H G₀` satisfies `E(G) + G C = M G` (`exists_exact_gauge`).
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c m : ℕ}
  {O : Opens (E × Coord c)}

/-! ### Realization of the formal normal form -/

/-- The constant term of the Taylor series in the normal variables is the value at the zero
section. -/
theorem coeff_zero_taylor [FiniteDimensional ℝ E] (hO : ∀ s ∈ V, (s, (0 : Coord c)) ∈ O)
    (f : smoothOn O) (s : V) :
    (MvPowerSeries.coeff 0 (taylor hO f)).1 s = f.1 ⟨((s : E), 0), hO s s.2⟩ := by
  rw [coeff_taylor hO f s (n := 0) Fin.elim0 (by simp)]
  simp [extend_of_mem _ (hO s s.2)]

/-- A function on the exponents that vanishes outside of a fixed degree is given by the
coefficients of a polynomial. -/
private theorem exists_coeff_eq (φ : (Fin c →₀ ℕ) → smoothOn V) {d : ℕ}
    (h : ∀ k, k.degree ≠ d → φ k = 0) : ∃ P : Poly V c, ∀ k, P.coeff k = φ k := by
  classical
  have finite : {k : Fin c →₀ ℕ | k.degree = d}.Finite := Finsupp.finite_of_degree_eq d
  refine ⟨∑ k ∈ finite.toFinset, monomial k (φ k), fun k ↦ ?_⟩
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq finite.toFinset k]
  by_cases hk : k.degree = d
  · exact ite_eq_left (finite.mem_toFinset.mpr hk)
  · rw [h k hk, ite_self]

/-- The coefficients of the Taylor series of a product of matrices. -/
private theorem coeff_taylor_mul [FiniteDimensional ℝ E]
    (hO : ∀ s ∈ V, (s, (0 : Coord c)) ∈ O) (A B : Matrix (Fin m) (Fin m) (smoothOn O))
    (k : Fin c →₀ ℕ) (i j : Fin m) :
    MvPowerSeries.coeff k (taylor hO ((A * B) i j)) =
      (∑ x ∈ Finset.antidiagonal k,
        (Matrix.of fun i l ↦ MvPowerSeries.coeff x.1 (taylor hO (A i l))) *
          Matrix.of fun l j ↦ MvPowerSeries.coeff x.2 (taylor hO (B l j))) i j := by
  have sum : taylor hO ((A * B) i j) = ∑ l, taylor hO (A i l) * taylor hO (B l j) := by
    rw [Matrix.mul_apply]
    refine (map_sum (taylor hO) _ _).trans (Finset.sum_congr rfl fun l _ ↦ ?_)
    exact map_mul (taylor hO) _ _
  rw [sum, map_sum, Matrix.sum_apply]
  simp only [MvPowerSeries.coeff_mul, Matrix.mul_apply, Matrix.of_apply]
  exact Finset.sum_comm

/-- Let `C` be a matrix of smooth functions on `O` whose residue `D`, the constant term of its
Taylor series, is block diagonal and satisfies the conditions of `add_notMem_blockSpectrum` on the
eigenvalues. Then there are matrices `G` and `M` of smooth functions on `O` with the residues `1`
and `D` such that `E(G) + G C - M G` is normally flat. The entries of `M` outside of the block
`(none, none)` are the polynomials `D + N`, where the entries of `N` in the block `(some l, some n)`
contain only monomials of degree `l - n > 0`, and the other entries of `N` vanish. -/
private theorem exists_realization [FiniteDimensional ℝ E]
    (hO : ∀ s ∈ V, (s, (0 : Coord c)) ∈ O) (hV : ∀ x ∈ O, x.1 ∈ V)
    {C : Matrix (Fin m) (Fin m) (smoothOn O)} {D : Matrix (Fin m) (Fin m) (smoothOn V)}
    (residue : ∀ i j, MvPowerSeries.coeff 0 (taylor hO (C i j)) = D i j)
    {block : Fin m → Option ℤ} {δ : ℝ}
    (lt : δ < 1 / 4) (diag : ∀ i j, block i ≠ block j → D i j = 0)
    (good : ∀ s : V, ∀ n : ℤ, ∀ z ∈ blockSpectrum (D.map (evalAt s)) block (some n), ‖z - n‖ < δ)
    (bad : ∀ s : V, ∀ n : ℤ, ∀ z ∈ blockSpectrum (D.map (evalAt s)) block none, 3 * δ < ‖z - n‖) :
    ∃ (N : Matrix (Fin m) (Fin m) (Poly V c)) (G M : Matrix (Fin m) (Fin m) (smoothOn O)),
      (∀ i j k, (N i j).coeff k ≠ 0 →
        k ≠ 0 ∧ ∃ l n : ℤ, block i = some l ∧ block j = some n ∧ (k.degree : ℤ) = l - n) ∧
      (∀ i j, MvPowerSeries.coeff 0 (taylor hO (G i j)) =
        (1 : Matrix (Fin m) (Fin m) (smoothOn V)) i j) ∧
      (∀ i j, MvPowerSeries.coeff 0 (taylor hO (M i j)) = D i j) ∧
      (∀ i j, ¬(block i = none ∧ block j = none) →
        M i j = toSmooth hV (MvPolynomial.C (D i j) + N i j)) ∧
      ∀ i j, eulerOn O (G i j) + (G * C) i j - (M * G) i j ∈ normallyFlat hO := by
  obtain ⟨g, M, hg, hM, zero, eq⟩ := exists_formal_normal_form lt diag good bad
    (C := fun k ↦ Matrix.of fun i j ↦ MvPowerSeries.coeff k (taylor hO (C i j)))
    (Matrix.ext residue)
  have poly (i j : Fin m) : ∃ P : Poly V c, ∀ k, P.coeff k =
      if k ≠ 0 ∧ ¬(block i = none ∧ block j = none) then M k i j else 0 := by
    rcases hi : block i with _ | l <;> rcases hj : block j with _ | n
    · exact ⟨0, fun k ↦ by simp⟩
    · refine ⟨0, fun k ↦ ?_⟩
      by_cases hk : k = 0
      · simp [hk]
      · simp [zero k hk i j (by rw [hi, hj]; exact id)]
    · refine ⟨0, fun k ↦ ?_⟩
      by_cases hk : k = 0
      · simp [hk]
      · simp [zero k hk i j (by rw [hi, hj]; exact id)]
    · refine exists_coeff_eq _ (d := (l - n).toNat) fun k hk ↦ ?_
      by_cases h : k = 0
      · simp [h]
      · rw [zero k h i j, ite_self]
        rw [hi, hj]
        intro (retained : (k.degree : ℤ) = l - n)
        exact hk (by rw [← retained, Int.toNat_natCast])
  choose N hN using poly
  have surj := taylor_surjective hO fun s hs ↦ hV _ hs
  choose G hG using fun i j ↦ surj fun k ↦ g k i j
  have target (i j : Fin m) : ∃ f : smoothOn O, (taylor hO f = fun k ↦ M k i j) ∧
      (¬(block i = none ∧ block j = none) →
        f = toSmooth hV (MvPolynomial.C (D i j) + N i j)) := by
    by_cases h : block i = none ∧ block j = none
    · obtain ⟨f, hf⟩ := surj fun k ↦ M k i j
      exact ⟨f, hf, fun h' ↦ (h' h).elim⟩
    · refine ⟨_, ?_, fun _ ↦ rfl⟩
      rw [taylor_toSmooth]
      refine MvPowerSeries.ext fun k ↦ ?_
      rw [MvPolynomial.coeff_coe, AddMonoidAlgebra.coeff_add, _root_.add_apply, coeff_C, hN]
      change _ = M k i j
      by_cases hk : k = 0
      · subst hk
        simp [hM]
      · simp [hk, h]
  choose T hT form using target
  refine ⟨N, Matrix.of G, Matrix.of T, fun i j k h ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, form,
    fun i j ↦ ?_⟩
  · rw [hN] at h
    obtain ⟨⟨hk, ne⟩, ne'⟩ := ite_ne_right_iff.mp h
    have retained : IsRetained k.degree (block i) (block j) := by
      by_contra not
      exact ne' (zero k hk i j not)
    refine ⟨hk, ?_⟩
    rcases hi : block i with _ | l <;> rcases hj : block j with _ | n <;> rw [hi, hj] at retained
    · exact (ne ⟨hi, hj⟩).elim
    · exact retained.elim
    · exact retained.elim
    · exact ⟨l, n, rfl, rfl, retained⟩
  · rw [Matrix.of_apply, hG, ← hg]
    rfl
  · rw [Matrix.of_apply, hT, ← hM]
    rfl
  · have series : taylor hO (eulerOn O (G i j)) + taylor hO ((Matrix.of G * C) i j) =
        taylor hO ((Matrix.of T * Matrix.of G) i j) := by
      refine MvPowerSeries.ext fun k ↦ ?_
      have entry := congrFun (congrFun (eq k) i) j
      rw [map_add, coeff_taylor_eulerOn, coeff_taylor_mul, coeff_taylor_mul]
      simp only [Matrix.of_apply, hG, hT]
      exact entry
    rw [← taylor_eq_zero_iff hO]
    exact (map_sub (taylor hO) _ _).trans
      (sub_eq_zero.mpr ((map_add (taylor hO) _ _).trans series))

/-! ### Restriction to smaller tubes -/

section Restriction

variable {V' : Opens E} {O' : Opens (E × Coord c)}

/-- The restriction of a normally flat function is normally flat. -/
private theorem restrict_mem_normallyFlat {hO : ∀ s ∈ V, (s, (0 : Coord c)) ∈ O}
    {hO' : ∀ s ∈ V', (s, (0 : Coord c)) ∈ O'} (leV : V' ≤ V) (leO : O' ≤ O) {f : smoothOn O}
    (hf : f ∈ normallyFlat hO) : restrict leO f ∈ normallyFlat hO' := by
  intro s hs n
  have line : Tendsto (fun y : Coord c ↦ (s, y)) (𝓝 0) (𝓝 (s, 0)) :=
    Continuous.tendsto (by fun_prop) _
  have near : (fun y : Coord c ↦ extend (restrict leO f).1 (s, y)) =ᶠ[𝓝 0]
      fun y ↦ extend f.1 (s, y) := by
    filter_upwards [line (O'.isOpen.mem_nhds (hO' s hs))] with y hy
    rw [extend_of_mem _ hy, extend_of_mem _ (leO hy), restrict_apply]
  rw [(near.iteratedFDeriv ℝ n).eq_of_nhds]
  exact hf s (leV hs) n

/-- The derivative along the Euler field is compatible with restriction. -/
private theorem eulerOn_restrict (le : O' ≤ O) (f : smoothOn O) :
    eulerOn O' (restrict le f) = restrict le (eulerOn O f) := by
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [restrict_apply, eulerOn, eulerOn,
    alongFieldOn_apply _ (g := extend f.1) (fun x ↦ extend_of_mem _ (le x.2)),
    alongFieldOn_apply _ (extend_coe f.1)]

/-- A normally flat function vanishes on the zero section. -/
private theorem normallyFlat_apply_zero {hO : ∀ s ∈ V, (s, (0 : Coord c)) ∈ O} {f : smoothOn O}
    (hf : f ∈ normallyFlat hO) (s : V) : f.1 ⟨((s : E), 0), hO s s.2⟩ = 0 := by
  have h := congrArg (fun L ↦ L Fin.elim0) (hf s s.2 0)
  simpa [extend_of_mem _ (hO s s.2)] using h

end Restriction

/-! ### Matrices of smooth functions -/

section Matrices

/-- Matrices of smooth functions are equal if their values are equal at all points. -/
private theorem matrix_ext {A B : Matrix (Fin m) (Fin m) (smoothOn O)}
    (h : ∀ x : O, A.map (evalAt x) = B.map (evalAt x)) : A = B :=
  Matrix.ext fun i j ↦ Subtype.ext (funext fun x ↦ congrFun (congrFun (h x) i) j)

/-- The product rule for the derivative of a product of matrices along the Euler field. -/
private theorem map_eulerOn_mul (A B : Matrix (Fin m) (Fin m) (smoothOn O)) :
    (A * B).map (eulerOn O) = A.map (eulerOn O) * B + A * B.map (eulerOn O) := by
  ext1 i j
  rw [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Derivation.leibniz, Matrix.map_apply, Matrix.map_apply, smul_eq_mul, smul_eq_mul, add_comm,
    mul_comm (B l j)]

/-- The matrix-valued function that extends a matrix of smooth functions on `O` by zero has the same
values at the points of `O`. -/
private theorem extendMatrix_coe (A : Matrix (Fin m) (Fin m) (smoothOn O)) (x : O) :
    extendMatrix A x = A.map (evalAt x) :=
  Matrix.ext fun i j ↦ extend_coe (A i j).1 x

private theorem contDiffOn_extendMatrix (A : Matrix (Fin m) (Fin m) (smoothOn O)) (i j : Fin m) :
    ContDiffOn ℝ ∞ (fun x ↦ extendMatrix A x i j) O :=
  contDiffOn_extend (A i j)

/-- The derivative of the extended matrix along the Euler field is given on `O` by the derivation
`eulerOn`. -/
private theorem eulerDerivative_extendMatrix (A : Matrix (Fin m) (Fin m) (smoothOn O)) (x : O) :
    eulerDerivative (extendMatrix A) x = (A.map (eulerOn O)).map (evalAt x) :=
  Matrix.ext fun i j ↦
    (alongFieldOn_apply contDiff_euler.contDiffOn (extend_coe (A i j).1) x).symm

/-- The tube over `V` whose fibres are the balls of radius `ε` around the origin. -/
private def ballTube (V : Opens E) (c : ℕ) (ε : ℝ) : Opens (E × Coord c) :=
  productTube V ⟨Metric.ball 0 ε, Metric.isOpen_ball⟩

/-- The flat gauge transformation of Lemma 3.2 for matrices of smooth functions on a tube. -/
private theorem exists_flat_gauge_matrix {ε : ℝ} (pos : 0 < ε)
    (hO : ∀ s ∈ V, (s, (0 : Coord c)) ∈ ballTube V c ε)
    {M R : Matrix (Fin m) (Fin m) (smoothOn (ballTube V c ε))}
    (flat : ∀ i j, R i j ∈ normallyFlat hO) :
    ∃ K : Matrix (Fin m) (Fin m) (smoothOn (ballTube V c ε)),
      (∀ i j, K i j ∈ normallyFlat hO) ∧ (∀ x, IsUnit ((1 + K).map (evalAt x))) ∧
        K.map (eulerOn _) + (1 + K) * (M + R) = M * (1 + K) := by
  obtain ⟨K, sK, fK, hK⟩ := exists_flat_gauge_tube pos (M := extendMatrix M) (R := extendMatrix R)
    (contDiffOn_extendMatrix M) (contDiffOn_extendMatrix R)
    fun s hs i j ↦ mem_normallyFlat_iff_forall_near.mp (flat i j) s hs
  let K' : Matrix (Fin m) (Fin m) (smoothOn (ballTube V c ε)) :=
    Matrix.of fun i j ↦ ⟨fun x ↦ K x i j, fun x ↦ K x i j, sK i j, fun _ ↦ rfl⟩
  have one (x : ballTube V c ε) : (1 + K').map (evalAt x) = 1 + K x := by
    rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
    rfl
  refine ⟨K', fun i j s hs n ↦ ?_, fun x ↦ ?_, matrix_ext fun x ↦ ?_⟩
  · have line : Tendsto (fun y : Coord c ↦ (s, y)) (𝓝 0) (𝓝 (s, 0)) :=
      Continuous.tendsto (by fun_prop) _
    have near : (fun y : Coord c ↦ extend (K' i j).1 (s, y)) =ᶠ[𝓝 0] fun y ↦ K (s, y) i j := by
      filter_upwards [line ((ballTube V c ε).isOpen.mem_nhds (hO s hs))] with y hy
      exact extend_of_mem _ hy
    rw [(near.iteratedFDeriv ℝ n).eq_of_nhds]
    exact (fK s hs i j).self_of_nhds rfl n
  · rw [one]
    exact (hK x x.2).1
  · have eq := (hK x x.2).2
    rw [extendMatrix_coe, extendMatrix_coe] at eq
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, one,
      Matrix.map_add _ (map_add _), ← eq]
    congr 1
    ext i j
    refine (alongFieldOn_apply contDiff_euler.contDiffOn (f := K' i j) (g := fun z ↦ K z i j)
      (fun _ ↦ rfl) x).trans ?_
    change _ = fderiv ℝ (fun z ↦ (1 : Matrix (Fin m) (Fin m) ℝ) i j + K z i j) x (euler x)
    rw [fderiv_const_add]

/-- Let `G`, `C` and `M` be matrices of smooth functions on a tube such that `E(G) + G C - M G` is
normally flat and `G` is invertible. Then there is an invertible matrix `T` with the same values as
`G` on the zero section and with `E(T) + T C = M T`. -/
private theorem exists_exact_gauge {ε : ℝ} (pos : 0 < ε)
    (hO : ∀ s ∈ V, (s, (0 : Coord c)) ∈ ballTube V c ε)
    {C G M : Matrix (Fin m) (Fin m) (smoothOn (ballTube V c ε))} (unit : IsUnit G.det)
    (flat : ∀ i j, (G.map (eulerOn _) + G * C - M * G) i j ∈ normallyFlat hO) :
    ∃ T : Matrix (Fin m) (Fin m) (smoothOn (ballTube V c ε)),
      (∀ s : V, T.map (evalAt ⟨((s : E), 0), hO s s.2⟩) =
        G.map (evalAt ⟨((s : E), 0), hO s s.2⟩)) ∧
      (∀ x, IsUnit (T.map (evalAt x))) ∧ T.map (eulerOn _) + T * C = M * T := by
  obtain ⟨K, flatK, unitK, eq⟩ := exists_flat_gauge_matrix pos hO (M := M)
    (R := (G.map (eulerOn _) + G * C - M * G) * G⁻¹) fun i j ↦ by
      rw [Matrix.mul_apply]
      exact Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_right _ _ (flat i l)
  have inv : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G unit
  refine ⟨(1 + K) * G, fun s ↦ ?_, fun x ↦ ?_, ?_⟩
  · have zero : K.map (evalAt ⟨((s : E), 0), hO s s.2⟩) = 0 :=
      Matrix.ext fun i j ↦ normallyFlat_apply_zero (flatK i j) s
    rw [Matrix.map_mul, Matrix.map_add _ (map_add _), zero, add_zero,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  · rw [Matrix.map_mul]
    refine (unitK x).mul ?_
    rw [Matrix.isUnit_iff_isUnit_det, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    exact unit.map _
  · have one : (1 : Matrix (Fin m) (Fin m) (smoothOn (ballTube V c ε))).map (eulerOn _) = 0 := by
      ext1 i j
      by_cases h : i = j
      · subst h
        simp
      · simp [h]
    have product : (M + (G.map (eulerOn _) + G * C - M * G) * G⁻¹) * G =
        G.map (eulerOn _) + G * C := by
      rw [Matrix.add_mul, Matrix.mul_assoc _ G⁻¹ G, inv, Matrix.mul_one, add_sub_cancel]
    rw [map_eulerOn_mul, Matrix.map_add _ (map_add _), one, zero_add, add_assoc, Matrix.mul_assoc,
      ← Matrix.mul_add, ← product, ← Matrix.mul_assoc, ← Matrix.add_mul, eq, Matrix.mul_assoc]

/-- The left side of the equation `E(G) + G C - M G = 0` is compatible with homomorphisms. -/
private theorem map_defect {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (A C G M : Matrix (Fin m) (Fin m) R) :
    (A + G * C - M * G).map f = A.map f + G.map f * C.map f - M.map f * G.map f := by
  rw [Matrix.map_sub f (map_sub f), Matrix.map_add f (map_add f), Matrix.map_mul, Matrix.map_mul]

/-- If `E(G) + G C - M G` is normally flat, then so is this matrix for the restrictions of `G`, `C`
and `M` to a smaller set. -/
private theorem restrict_defect_mem {V' : Opens E} {O' : Opens (E × Coord c)}
    {hO : ∀ s ∈ V, (s, (0 : Coord c)) ∈ O} {hO' : ∀ s ∈ V', (s, (0 : Coord c)) ∈ O'} (leV : V' ≤ V)
    (le : O' ≤ O) {C G M : Matrix (Fin m) (Fin m) (smoothOn O)}
    (flat : ∀ i j, (G.map (eulerOn O) + G * C - M * G) i j ∈ normallyFlat hO) (i j : Fin m) :
    ((G.map (restrict le)).map (eulerOn O') + G.map (restrict le) * C.map (restrict le) -
      M.map (restrict le) * G.map (restrict le)) i j ∈ normallyFlat hO' := by
  have derivative : (G.map (restrict le)).map (eulerOn O') =
      (G.map (eulerOn O)).map (restrict le) := Matrix.ext fun i j ↦ eulerOn_restrict le (G i j)
  have defect := map_defect (restrict le : smoothOn O →+* smoothOn O') (G.map (eulerOn O)) C G M
  rw [derivative]
  have entry := congrFun (congrFun defect i) j
  have h := restrict_mem_normallyFlat (hO' := hO') leV le (flat i j)
  exact entry ▸ h

/-- Let `G`, `C` and `M` be matrices of smooth functions on a tube such that `E(G) + G C - M G` is
normally flat and `G = 1` on the zero section. Then there is on a smaller tube around a given
parameter `s₀` an invertible matrix `T` with `T = 1` on the zero section and `E(T) + T C = M T`. -/
private theorem exists_gauge_near {ε : ℝ} (pos : 0 < ε)
    (hO : ∀ s ∈ V, (s, (0 : Coord c)) ∈ ballTube V c ε)
    {C G M : Matrix (Fin m) (Fin m) (smoothOn (ballTube V c ε))}
    (flat : ∀ i j, (G.map (eulerOn _) + G * C - M * G) i j ∈ normallyFlat hO)
    (one : ∀ s : V, G.map (evalAt ⟨((s : E), 0), hO s s.2⟩) = 1) {s₀ : E} (hs₀ : s₀ ∈ V) :
    ∃ (V' : Opens E) (ε' : ℝ) (le : ballTube V' c ε' ≤ ballTube V c ε)
      (T : Matrix (Fin m) (Fin m) (smoothOn (ballTube V' c ε'))),
      s₀ ∈ V' ∧ V' ≤ V ∧ 0 < ε' ∧ ε' ≤ ε ∧ (∀ s ∈ V', extendMatrix T (s, 0) = 1) ∧
        (∀ x, IsUnit (T.map (evalAt x))) ∧
          T.map (eulerOn _) + T * C.map (restrict le) = M.map (restrict le) * T := by
  have near : ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), (extendMatrix G x).det ≠ 0 := by
    refine (smoothMatrix_extendMatrix G (hO s₀ hs₀)).det.continuousAt.eventually_ne ?_
    rw [extendMatrix_coe G ⟨_, hO s₀ hs₀⟩, one ⟨s₀, hs₀⟩, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨V₁, r, hs, hr, sub⟩ := exists_tube_of_eventually near
  let V' : Opens E := V ⊓ V₁
  have leV : V' ≤ V := inf_le_left
  have pos' : 0 < min ε r := lt_min pos hr
  have le : ballTube V' c (min ε r) ≤ ballTube V c ε := fun x hx ↦
    ⟨leV hx.1, Metric.ball_subset_ball (min_le_left _ _) hx.2⟩
  have hO' : ∀ s ∈ V', (s, (0 : Coord c)) ∈ ballTube V' c (min ε r) :=
    zero_mem_productTube V' (Metric.mem_ball_self pos')
  have unit : IsUnit (G.map (restrict le)).det := isUnit_smoothOn fun x ↦ by
    have mem : (x : E × Coord c) ∈ (V₁ : Set E) ×ˢ Metric.ball 0 r :=
      ⟨x.2.1.2, Metric.ball_subset_ball (min_le_right _ _) x.2.2⟩
    have value : ((G.map (restrict le)).det).1 x = (extendMatrix G x).det := by
      rw [extendMatrix_coe G ⟨x, le x.2⟩]
      exact AlgHom.map_det (evalAt x) _
    rw [value]
    exact sub _ mem
  obtain ⟨T, hT, units, eq⟩ := exists_exact_gauge pos' hO' (C := C.map (restrict le))
    (M := M.map (restrict le)) unit (restrict_defect_mem leV le flat)
  refine ⟨V', _, le, T, ⟨hs₀, hs⟩, leV, pos', min_le_left _ _, fun s hs ↦ ?_, units, eq⟩
  rw [extendMatrix_coe T ⟨_, hO' s hs⟩, hT ⟨s, hs⟩]
  exact one ⟨s, leV hs⟩

end Matrices

/-! ### The normal form for a residue in block form -/

/-- The normal form of an Euler equation with a residue in block form. Let `C(s, y)` be a square
matrix that is smooth on the tube `V × B_ε`, and let its residue `C(s, 0)` be block diagonal for the
numbering `block` of the blocks by `Option ℤ`. Let the eigenvalues of the block `some n` of the
residue have a distance less than `δ` from the integer `n`, and those of the block `none` a distance
greater than `3 δ` from every integer, where `δ < 1 / 4`. Then on a smaller tube around a given
parameter `s₀` there are smooth matrices `G` and `M` with `E(G) + G C = M G`, where `G` is
invertible at every point of this tube, `G(s, 0) = 1` and `M(s, 0) = C(s, 0)`. The entries of `M`
outside of the block `(none, none)` are those of `C(s, 0) + N(s, y)`. Here the entry `(i, j)` of `N`
is a polynomial in `y` that is homogeneous of degree `l - n` if `block i = some l` and
`block j = some n` with `l > n`, and it vanishes in all other cases. This is the main part of
Lemma 3.3 of the paper. -/
theorem exists_normal_form_of_residue_blocks [FiniteDimensional ℝ E] {ε : ℝ} (pos : 0 < ε)
    {C : E × Coord c → Matrix (Fin m) (Fin m) ℝ}
    (hC : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ C x i j) ((V : Set E) ×ˢ Metric.ball 0 ε))
    {block : Fin m → Option ℤ} {δ : ℝ} (lt : δ < 1 / 4)
    (diag : ∀ s ∈ V, ∀ i j, block i ≠ block j → C (s, 0) i j = 0)
    (good : ∀ s ∈ V, ∀ n : ℤ, ∀ z ∈ blockSpectrum (C (s, 0)) block (some n), ‖z - n‖ < δ)
    (bad : ∀ s ∈ V, ∀ n : ℤ, ∀ z ∈ blockSpectrum (C (s, 0)) block none, 3 * δ < ‖z - n‖)
    {s₀ : E} (hs₀ : s₀ ∈ V) :
    ∃ (V' : Opens E) (ε' : ℝ) (N : Matrix (Fin m) (Fin m) (Poly V' c))
      (M G : E × Coord c → Matrix (Fin m) (Fin m) ℝ),
      s₀ ∈ V' ∧ V' ≤ V ∧ 0 < ε' ∧ ε' ≤ ε ∧
      (∀ i j k, (N i j).coeff k ≠ 0 →
        k ≠ 0 ∧ ∃ l n : ℤ, block i = some l ∧ block j = some n ∧ (k.degree : ℤ) = l - n) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) ((V' : Set E) ×ˢ Metric.ball 0 ε')) ∧
      (∀ s ∈ V', M (s, 0) = C (s, 0)) ∧
      (∀ x ∈ (V' : Set E) ×ˢ Metric.ball 0 ε', ∀ i j, ¬(block i = none ∧ block j = none) →
        M x i j = C (x.1, 0) i j + value (N i j) x) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) ((V' : Set E) ×ˢ Metric.ball 0 ε')) ∧
      (∀ s ∈ V', G (s, 0) = 1) ∧
      ∀ x ∈ (V' : Set E) ×ˢ Metric.ball 0 ε',
        IsUnit (G x) ∧ eulerDerivative G x + G x * C x = M x * G x := by
  have hO : ∀ s ∈ V, (s, (0 : Coord c)) ∈ ballTube V c ε :=
    zero_mem_productTube V (Metric.mem_ball_self pos)
  have hV : ∀ x ∈ ballTube V c ε, x.1 ∈ V := fun _ h ↦ h.1
  let C' : Matrix (Fin m) (Fin m) (smoothOn (ballTube V c ε)) :=
    Matrix.of fun i j ↦ ⟨fun x ↦ C x i j, fun x ↦ C x i j, hC i j, fun _ ↦ rfl⟩
  let D : Matrix (Fin m) (Fin m) (smoothOn V) :=
    Matrix.of fun i j ↦ MvPowerSeries.coeff 0 (taylor hO (C' i j))
  have hD (s : V) : D.map (evalAt s) = C ((s : E), 0) :=
    Matrix.ext fun i j ↦ coeff_zero_taylor hO (C' i j) s
  obtain ⟨N, G, M, hN, hG, hM, form, flat⟩ := exists_realization hO hV (C := C') (D := D)
    (fun _ _ ↦ rfl) lt (fun i j h ↦ Subtype.ext (funext fun s ↦
      (coeff_zero_taylor hO (C' i j) s).trans (diag s s.2 i j h)))
    (fun s ↦ hD s ▸ good s s.2) (fun s ↦ hD s ▸ bad s s.2)
  have valueG (s : V) : G.map (evalAt ⟨((s : E), 0), hO s s.2⟩) = 1 := by
    have one : (1 : Matrix (Fin m) (Fin m) (smoothOn V)).map (evalAt s) = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    rw [← one]
    refine Matrix.ext fun i j ↦ (coeff_zero_taylor hO (G i j) s).symm.trans ?_
    rw [hG]
    rfl
  have valueM (s : V) : M.map (evalAt ⟨((s : E), 0), hO s s.2⟩) = C ((s : E), 0) := by
    rw [← hD s]
    refine Matrix.ext fun i j ↦ (coeff_zero_taylor hO (M i j) s).symm.trans ?_
    rw [hM]
    rfl
  obtain ⟨V', ε', le, T, hs, leV, pos', leε, one, units, eq⟩ :=
    exists_gauge_near pos hO (C := C') (G := G) (M := M) flat valueG hs₀
  refine ⟨V', ε', N.map (shrink leV), extendMatrix (M.map (restrict le)), extendMatrix T, hs, leV,
    pos', leε, fun i j k h ↦ hN i j k fun h' ↦ h ?_, contDiffOn_extendMatrix _, fun s hs ↦ ?_,
    fun x hx i j h ↦ ?_, contDiffOn_extendMatrix _, one, fun x hx ↦ ⟨?_, ?_⟩⟩
  · rw [Matrix.map_apply, coeff_shrink, h', map_zero]
  · have mem : (s, (0 : Coord c)) ∈ ballTube V' c ε' :=
      zero_mem_productTube V' (Metric.mem_ball_self pos') s hs
    rw [extendMatrix_coe _ ⟨_, mem⟩]
    exact valueM ⟨s, leV hs⟩
  · have mem : x.1 ∈ V := leV hx.1
    have sum : value (MvPolynomial.C (D i j) + N i j) x =
        value (MvPolynomial.C (D i j)) x + value (N i j) x := by
      simp only [value_of_mem _ mem, map_add]
    have entry : value (N.map (shrink leV) i j) x = value (N i j) x := value_shrink leV _ hx.1
    have mem' : x ∈ ballTube V' c ε' := hx
    rw [extendMatrix_coe _ ⟨x, mem'⟩, entry]
    refine (congrArg (fun f ↦ f.1 ⟨x, le hx⟩) (form i j h)).trans (sum.trans ?_)
    rw [value_C _ mem]
    exact congrArg (· + _) (coeff_zero_taylor hO (C' i j) ⟨x.1, mem⟩)
  · rw [extendMatrix_coe T ⟨x, hx⟩]
    exact units ⟨x, hx⟩
  · have h := congrArg (fun A ↦ A.map (evalAt (⟨x, hx⟩ : ballTube V' c ε'))) eq
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul] at h
    rw [eulerDerivative_extendMatrix T ⟨x, hx⟩, extendMatrix_coe T ⟨x, hx⟩,
      extendMatrix_coe _ ⟨x, hx⟩]
    exact h

end Resolution
