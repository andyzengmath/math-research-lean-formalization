module

public import Resolution.Realization
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.LocalProperties.Projective
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Local freeness off the zero section

Theorem 6.4 of the paper asks for constant ranks of the internal differentials. This file replaces
that condition by an intrinsic one: the image of every real fibre is free after localization at
every nonzero real point of the normal space. The condition holds automatically in at most two
normal variables, and also when the first differential has constant rank on the unit normal sphere.

A splitting of the localized augmentation gives a scalar `t`, nonzero at the given point, and a
homotopy between `t` and zero on the terms from the second on. Hence the evaluated complex is exact
there, and the internal differentials attain their generic ranks.
-/

@[expose] public section

noncomputable section

open Filter Topology MvPolynomial TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

/-- Let a finitely generated torsion-free module be free after localization at a prime ideal `p`.
Then every surjection onto it has a section up to multiplication by an element outside `p`. -/
theorem exists_section_of_free {R M N : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R M]
    [Module.IsTorsionFree R M] (p : Ideal R) [p.IsPrime]
    [Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl M)]
    (f : N →ₗ[R] M) (surj : Function.Surjective f) :
    ∃ t ∉ p, ∃ h : M →ₗ[R] N, ∀ x, f (h x) = t • x := by
  let S := p.primeCompl
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  let F := IsLocalizedModule.mapExtendScalars S (LocalizedModule.mkLinearMap S N)
    (LocalizedModule.mkLinearMap S M) (Localization S) f
  have surj' : Function.Surjective F := IsLocalizedModule.map_surjective S _ _ f surj
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property F LinearMap.id surj'
  obtain ⟨h, s, hs⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule S
    (LocalizedModule.mkLinearMap S N) (σ.restrictScalars R ∘ₗ LocalizedModule.mkLinearMap S M)
  refine ⟨s, s.2, h, fun x ↦ ?_⟩
  have value : LocalizedModule.mkLinearMap S M (f (h x)) =
      LocalizedModule.mkLinearMap S M ((s : R) • x) := by
    have lift := LinearMap.congr_fun hs x
    have section_ := LinearMap.congr_fun hσ (LocalizedModule.mkLinearMap S M x)
    calc LocalizedModule.mkLinearMap S M (f (h x))
        = F (LocalizedModule.mkLinearMap S N (h x)) := (IsLocalizedModule.map_apply S _ _ f _).symm
      _ = F ((s : R) • σ (LocalizedModule.mkLinearMap S M x)) := congrArg F lift
      _ = (s : R) • F (σ (LocalizedModule.mkLinearMap S M x)) := by
          rw [← IsScalarTower.algebraMap_smul (Localization S) (s : R), map_smul,
            IsScalarTower.algebraMap_smul]
      _ = _ := by rw [map_smul]; exact congrArg _ section_
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists S _).mp value
  have ne : (c : R) ≠ 0 := fun zero ↦ c.2 (zero ▸ p.zero_mem)
  exact smul_right_injective M ne hc

/-! ### Homotopies from sections up to a scalar -/

section Homotopy

variable {R : Type} [CommRing R] {rank : ℕ → ℕ}
  {D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R}

/-- A matrix whose columns are annihilated by `D i` factors through `D (i + 1)`. -/
theorem exists_factor (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) {i l : ℕ}
    {N : Matrix (Fin (rank (i + 1))) (Fin l) R} (h : D i * N = 0) :
    ∃ H : Matrix (Fin (rank (i + 2))) (Fin l) R, D (i + 1) * H = N := by
  choose u hu using fun j ↦ (ex i (N.col j)).mp <| by
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  exact ⟨.of fun i j ↦ u j i, Matrix.ext fun i j ↦ congrFun (hu j) i⟩

/-- If the image of the first of a sequence of matrices with exact composites admits a section up
to the scalar `t`, then multiplication by `t` is homotopic to zero from the second matrix on. -/
theorem exists_homotopy (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) {t : R}
    (h : LinearMap.range (D 0).mulVecLin →ₗ[R] (Fin (rank 1) → R))
    (hh : ∀ x, D 0 *ᵥ h x = t • (x : Fin (rank 0) → R)) (i : ℕ) :
    ∃ H : Matrix (Fin (rank (i + 2))) (Fin (rank (i + 1))) R,
      (∀ v, D i *ᵥ v = 0 → D (i + 1) *ᵥ (H *ᵥ v) = t • v) ∧
      ∃ H' : Matrix (Fin (rank (i + 3))) (Fin (rank (i + 2))) R,
        H * D (i + 1) + D (i + 2) * H' = t • 1 := by
  -- The first property for one index gives the second one, by exactness.
  have next (i : ℕ) (H : Matrix (Fin (rank (i + 2))) (Fin (rank (i + 1))) R)
      (hH : ∀ v, D i *ᵥ v = 0 → D (i + 1) *ᵥ (H *ᵥ v) = t • v) :
      ∃ H' : Matrix (Fin (rank (i + 3))) (Fin (rank (i + 2))) R,
        H * D (i + 1) + D (i + 2) * H' = t • 1 := by
    obtain ⟨H', eq⟩ := exists_factor ex (i := i + 1) (N := t • 1 - H * D (i + 1)) <| by
      refine Matrix.ext_of_mulVec_single fun j ↦ ?_
      have zero : D i *ᵥ (D (i + 1) *ᵥ Pi.single j 1) = 0 := (ex i).apply_apply_eq_zero _
      rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, hH _ zero, sub_self,
        Matrix.zero_mulVec]
    exact ⟨H', by rw [eq, add_sub_cancel]⟩
  suffices ∃ H : Matrix (Fin (rank (i + 2))) (Fin (rank (i + 1))) R,
      ∀ v, D i *ᵥ v = 0 → D (i + 1) *ᵥ (H *ᵥ v) = t • v by
    obtain ⟨H, hH⟩ := this
    exact ⟨H, hH, next i H hH⟩
  induction i with
  | zero =>
    let G : Matrix (Fin (rank 1)) (Fin (rank 1)) R :=
      LinearMap.toMatrix' (h ∘ₗ (D 0).mulVecLin.rangeRestrict)
    have hG (v) : G *ᵥ v = h ((D 0).mulVecLin.rangeRestrict v) := by
      rw [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
      rfl
    obtain ⟨H, eq⟩ := exists_factor ex (i := 0) (N := t • 1 - G) <| by
      refine Matrix.ext_of_mulVec_single fun j ↦ ?_
      rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hG,
        Matrix.mulVec_sub, Matrix.mulVec_smul, hh, Matrix.zero_mulVec]
      exact sub_self _
    refine ⟨H, fun v hv ↦ ?_⟩
    have zero : (D 0).mulVecLin.rangeRestrict v = 0 := Subtype.ext hv
    rw [Matrix.mulVec_mulVec, eq, Matrix.sub_mulVec, hG, zero, map_zero, sub_zero,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  | succ i ih =>
    obtain ⟨H, hH⟩ := ih
    obtain ⟨H', eq⟩ := next i H hH
    refine ⟨H', fun v hv ↦ ?_⟩
    have := congrArg (· *ᵥ v) eq
    simpa only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, zero_add,
      Matrix.smul_mulVec, Matrix.one_mulVec] using this

/-- If the image of the first matrix admits a section up to a scalar that a homomorphism to a field
does not annihilate, then the images of all pairs of later matrices are exact over that field. -/
theorem exact_map_of_section {k : Type} [Field k] (φ : R →+* k)
    (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) {t : R} (ht : φ t ≠ 0)
    (h : LinearMap.range (D 0).mulVecLin →ₗ[R] (Fin (rank 1) → R))
    (hh : ∀ x, D 0 *ᵥ h x = t • (x : Fin (rank 0) → R)) (i : ℕ) :
    Function.Exact ((D (i + 2)).map φ).mulVec ((D (i + 1)).map φ).mulVec := by
  obtain ⟨H, -, H', eq⟩ := exists_homotopy ex h hh i
  have zero : D (i + 1) * D (i + 2) = 0 := by
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [← Matrix.mulVec_mulVec, (ex (i + 1)).apply_apply_eq_zero, Matrix.zero_mulVec]
  intro v
  constructor
  · intro hv
    have eq' := congrArg (fun M ↦ M.map φ *ᵥ v) eq
    simp only [Matrix.map_add φ (map_add φ), Matrix.map_mul, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, zero_add] at eq'
    refine ⟨(φ t)⁻¹ • (H'.map φ *ᵥ v), ?_⟩
    rw [Matrix.mulVec_smul, eq', inv_smul_eq_iff₀ ht]
    ext j
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply, Matrix.smul_apply, apply_ite φ]
  · rintro ⟨u, rfl⟩
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, zero, Matrix.map_zero _ (map_zero φ),
      Matrix.zero_mulVec]

end Homotopy

/-- If a surjection from a free module onto a finitely generated module has a section up to
multiplication by an element outside the prime ideal `p`, then the module is free after localization
at `p`. -/
theorem free_localization_of_section {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Free R N] (p : Ideal R) [p.IsPrime]
    (f : N →ₗ[R] M) (h : M →ₗ[R] N) {t : R} (ht : t ∉ p) (hh : ∀ x, f (h x) = t • x) :
    Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl M) := by
  let S := p.primeCompl
  have : Module.Free (Localization S) (LocalizedModule S N) :=
    Module.free_of_isLocalizedModule S (LocalizedModule.mkLinearMap S N)
  let u : Localization S := IsLocalization.mk' _ 1 (⟨t, ht⟩ : S)
  have hu : u * algebraMap R (Localization S) t = 1 := by
    rw [mul_comm]
    exact (IsLocalization.mul_mk'_eq_mk'_of_mul _ _ _).trans
      (by rw [mul_one]; exact IsLocalization.mk'_self _ ht)
  have : Module.Projective (Localization S) (LocalizedModule S M) := by
    refine .of_split (u • LocalizedModule.map S h) (LocalizedModule.map S f) ?_
    refine LinearMap.ext fun x ↦ ?_
    induction x using LocalizedModule.induction_on with
    | h m s =>
      have step : LocalizedModule.map S f (LocalizedModule.map S h (.mk m s)) =
          algebraMap R (Localization S) t • LocalizedModule.mk m s := by
        rw [LocalizedModule.map_mk, LocalizedModule.map_mk, hh, algebraMap_smul,
          LocalizedModule.smul'_mk]
      rw [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, step, smul_smul, hu, one_smul,
        LinearMap.id_apply]
  exact Module.free_of_flat_of_isLocalRing

/-! ### Local freeness at the nonzero points of the normal space -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V V' : Opens E} {a b c e m n : ℕ}
  {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ}

/-- The maximal ideal of a real point of the normal space. -/
def pointIdeal (y : Coord c) : Ideal (MvPolynomial (Fin c) ℝ) := RingHom.ker (eval y)

instance (y : Coord c) : (pointIdeal y).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun r ↦ ⟨C r, eval_C r⟩

/-- The images of the real fibres of `A` are free after localization at every nonzero real point of
the normal space. -/
def PuncturedFree (A : Matrix (Fin m) (Fin n) (Poly V c)) : Prop :=
  ∀ (s : V) (y : Coord c), y ≠ 0 → Module.Free (Localization.AtPrime (pointIdeal y))
    (LocalizedModule (pointIdeal y).primeCompl (LinearMap.range (A.map (fibre s)).mulVecLin))

/-- The image of a matrix of real polynomials is free near a point at which a matrix of generating
relations attains its generic rank. -/
theorem free_range_of_rank {M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin c) ℝ)}
    {N : Matrix (Fin b) (Fin e) (MvPolynomial (Fin c) ℝ)} (ex : Function.Exact N.mulVec M.mulVec)
    {r : ℕ} (small : ∀ (I : Fin (r + 1) → Fin b) (J : Fin (r + 1) → Fin e), minor N I J = 0)
    {y : Coord c} (hr : r ≤ (N.map (eval y)).rank) :
    Module.Free (Localization.AtPrime (pointIdeal y))
      (LocalizedModule (pointIdeal y).primeCompl (LinearMap.range M.mulVecLin)) := by
  obtain ⟨I, J, ne⟩ := exists_minor_ne_zero hr
  rw [minor_map] at ne
  let q : Matrix (Fin b) (Fin b) (MvPolynomial (Fin c) ℝ) :=
    minor N I J • 1 - N * minorInverse N I J
  have kill : LinearMap.ker M.mulVecLin ≤ LinearMap.ker q.mulVecLin := by
    intro v hv
    obtain ⟨u, rfl⟩ := (ex v).mp hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.sub_mul,
      mul_minorInverse_mul N I J small, Matrix.smul_mul, Matrix.one_mul, sub_self,
      Matrix.zero_mulVec]
  let h := (LinearMap.ker M.mulVecLin).liftQ q.mulVecLin kill ∘ₗ
    M.mulVecLin.quotKerEquivRange.symm.toLinearMap
  refine free_localization_of_section _ M.mulVecLin.rangeRestrict h (t := minor N I J) ne ?_
  rintro ⟨_, v, rfl⟩
  have value : h ⟨M.mulVecLin v, v, rfl⟩ = q *ᵥ v := by
    have symm := LinearMap.quotKerEquivRange_symm_apply_image M.mulVecLin v ⟨v, rfl⟩
    exact (congrArg ((LinearMap.ker M.mulVecLin).liftQ q.mulVecLin kill) symm).trans
      (Submodule.liftQ_apply _ _ _)
  have zero : M *ᵥ (N *ᵥ (minorInverse N I J *ᵥ v)) = 0 := ex.apply_apply_eq_zero _
  refine Subtype.ext ?_
  rw [value]
  change M *ᵥ (q *ᵥ v) = minor N I J • (M *ᵥ v)
  rw [Matrix.sub_mulVec, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec v N, zero, sub_zero,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul]

/-- Renumbering the rows and columns of a matrix does not change its image up to isomorphism. -/
def rangeSubmatrixEquiv {R : Type} [CommRing R] (M : Matrix (Fin a) (Fin b) R) (e₀ : Fin m ≃ Fin a)
    (e₁ : Fin n ≃ Fin b) :
    LinearMap.range M.mulVecLin ≃ₗ[R] LinearMap.range (M.submatrix e₀ e₁).mulVecLin :=
  ((LinearEquiv.funCongrLeft R R e₀).submoduleMap _).trans <| .ofEq _ _ <| by
    rw [Matrix.mulVecLin_submatrix, ← LinearMap.comp_assoc, LinearMap.range_comp_of_range_eq_top,
      LinearMap.range_comp]
    · rfl
    · exact (LinearEquiv.funCongrLeft R R e₁.symm).range

/-- Local freeness of the image does not depend on the numbering of the frames. -/
theorem GradedComplex.StartsWith.puncturedFree_iff {K : GradedComplex V c}
    {A : Matrix (Fin m) (Fin n) (Poly V c)} (st : K.StartsWith w₀ w₁ A) :
    PuncturedFree (K.d 0) ↔ PuncturedFree A := by
  obtain ⟨e₀, e₁, -, -, entry⟩ := st
  obtain rfl : A = (K.d 0).submatrix e₀ e₁ := Matrix.ext fun a b ↦ (entry a b).symm
  refine forall_congr' fun s ↦ forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  let S := (pointIdeal y).primeCompl
  let equiv := IsLocalizedModule.mapEquiv S (LocalizedModule.mkLinearMap S _)
    (LocalizedModule.mkLinearMap S _) (Localization S)
    (rangeSubmatrixEquiv ((K.d 0).map (fibre s)) e₀ e₁)
  exact ⟨fun free ↦ .of_equiv' free equiv, fun free ↦ .of_equiv' free equiv.symm⟩

/-- Exactness at the terms from the second on, after evaluation at the nonzero points of the normal
space, gives exactness on germs at all terms. -/
theorem GradedComplex.smoothExact_of_exact_eval [FiniteDimensional ℝ E] (K : GradedComplex V c)
    (ex : ∀ s, K.FibreExact s) (h : ∀ (s : V) (y : Coord c), y ≠ 0 → ∀ i,
      Function.Exact (valueMatrix (K.d (i + 2)) ((s : E), y)).mulVec
        (valueMatrix (K.d (i + 1)) ((s : E), y)).mulVec) (s : V) (y : Coord c) :
    K.SmoothExact s y := by
  intro i
  obtain ⟨r, hr⟩ := exists_eq_of_add_succ_eq K.rank_eq_zero (i + 1)
  refine K.exact_toGerm_of_off ex s (fun y hy ↦ K.exactNear_of_rank_eq ex (r := r) ?_ s hy) y
  refine fun s y hy ↦ hr (fun j ↦ (valueMatrix (K.d j) ((s : E), y)).rank) fun j hj ↦ ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left 1 i).trans hj)
  exact (rank_add_rank_of_exact (h s y hy j)).trans (Fintype.card_fin _)

/-- **Local freeness criterion** (Corollary 6.5). If the image of every real fibre of `A` is free
after localization at every nonzero real point of the normal space, then every fibrewise exact
complex that starts with `A` stays exact over smooth germs, with unchanged matrices. -/
theorem GradedComplex.smoothExact_of_puncturedFree [FiniteDimensional ℝ E] (K : GradedComplex V c)
    (ex : ∀ s, K.FibreExact s) {A : Matrix (Fin m) (Fin n) (Poly V c)}
    (st : K.StartsWith w₀ w₁ A) (free : PuncturedFree A) (s : V) (y : Coord c) :
    K.SmoothExact s y := by
  refine K.smoothExact_of_exact_eval ex (fun s y hy i ↦ ?_) s y
  have := st.puncturedFree_iff.mpr free s y hy
  obtain ⟨t, ht, h, hh⟩ := exists_section_of_free (pointIdeal y)
    ((K.d 0).map (fibre s)).mulVecLin.rangeRestrict (LinearMap.surjective_rangeRestrict _)
  simp only [valueMatrix_of_mem _ (x := ((s : E), y)) s.2]
  exact exact_map_of_section (D := fun i ↦ (K.d i).map (fibre s)) (eval y) (ex s) ht h
    (fun x ↦ congrArg Subtype.val (hh x)) i

/-! ### Cases in which the image is locally free -/

/-- A real polynomial that vanishes at every nonzero point of a normal space of positive dimension
is zero. -/
theorem eq_zero_of_eval_eq_zero (hc : 1 ≤ c) {P : MvPolynomial (Fin c) ℝ}
    (h : ∀ y : Coord c, y ≠ 0 → eval y P = 0) : P = 0 := by
  by_contra ne
  have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  obtain ⟨y, hy, hP⟩ := (dense_eval_ne_zero ne).inter_open_nonempty {y | y ≠ 0} isOpen_ne
    (exists_ne 0)
  exact hP (h y hy)

/-- A matrix of real polynomials whose rank is at most `r` at every nonzero point has no nonzero
minor of order `r + 1`. -/
theorem minor_eq_zero_of_rank_eval_le (hc : 1 ≤ c)
    {M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin c) ℝ)} {r : ℕ}
    (h : ∀ y : Coord c, y ≠ 0 → (M.map (eval y)).rank ≤ r) (I : Fin (r + 1) → Fin a)
    (J : Fin (r + 1) → Fin b) : minor M I J = 0 := by
  refine eq_zero_of_eval_eq_zero hc fun y hy ↦ ?_
  rw [← minor_map]
  exact minor_eq_zero_of_rank_lt (Nat.lt_succ_of_le (h y hy)) I J

/-- A homogeneous matrix of constant rank on the unit normal sphere has locally free real images off
the zero section. -/
theorem ConstantSphereRank.puncturedFree {A : Matrix (Fin m) (Fin n) (Poly V c)}
    (h : ConstantSphereRank A) (hA : Homogeneous w₀ w₁ A) : PuncturedFree A := by
  obtain ⟨r, hr⟩ := h.exists_rank_eq hA
  intro s y hy
  have hc : 1 ≤ c := by
    by_contra zero
    obtain rfl : c = 0 := by lia
    exact hy (Subsingleton.elim _ _)
  let M := A.map (fibre s)
  have rank (y : Coord c) (hy : y ≠ 0) : (M.map (eval y)).rank = r := by
    rw [← hr s y hy, valueMatrix_of_mem A (x := ((s : E), y)) s.2]
  have small := minor_eq_zero_of_rank_eval_le hc fun y hy ↦ (rank y hy).le
  obtain ⟨I, J, ne⟩ := exists_minor_ne_zero (rank y hy).ge
  rw [minor_map] at ne
  refine free_localization_of_section _ M.mulVecLin.rangeRestrict
    ((minorInverse M I J).mulVecLin ∘ₗ (LinearMap.range M.mulVecLin).subtype) (t := minor M I J)
    ne ?_
  rintro ⟨_, v, rfl⟩
  refine Subtype.ext ?_
  change M *ᵥ (minorInverse M I J *ᵥ (M *ᵥ v)) = minor M I J • (M *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_minorInverse_mul M I J small,
    Matrix.smul_mulVec]

/-- A matrix at the start of a graded complex is homogeneous. -/
theorem GradedComplex.StartsWith.homogeneous {K : GradedComplex V c}
    {A : Matrix (Fin m) (Fin n) (Poly V c)} (st : K.StartsWith w₀ w₁ A) : Homogeneous w₀ w₁ A := by
  obtain ⟨e₀, e₁, h₀, h₁, entry⟩ := st
  intro a b k ne
  rw [← entry] at ne
  rw [K.homogeneous 0 _ _ k ne, h₀, h₁]

/-- **Constant anchor rank** (Corollary 6.6). A fibrewise exact complex whose first differential has
constant rank on the unit normal sphere stays exact over smooth germs. -/
theorem GradedComplex.smoothExact_of_anchor [FiniteDimensional ℝ E] (K : GradedComplex V c)
    (ex : ∀ s, K.FibreExact s) {A : Matrix (Fin m) (Fin n) (Poly V c)}
    (st : K.StartsWith w₀ w₁ A) (rank : ConstantSphereRank A) (s : V) (y : Coord c) :
    K.SmoothExact s y :=
  K.smoothExact_of_puncturedFree ex st (rank.puncturedFree st.homogeneous) s y

/-- The real images of a homogeneous matrix in at most two normal variables are locally free off the
zero section. -/
theorem puncturedFree_of_le_two (hc : c ≤ 2) {A : Matrix (Fin m) (Fin n) (Poly V c)}
    (hA : Homogeneous w₀ w₁ A) : PuncturedFree A := by
  intro s y hy
  have pos : 1 ≤ c := by
    by_contra zero
    obtain rfl : c = 0 := by lia
    exact hy (Subsingleton.elim _ _)
  -- Resolve the fibre at `s` as a family with constant coefficients.
  let B : Matrix (Fin m) (Fin n) (Poly V c) := (A.map (fibre s)).map (constPoly V c)
  have fibre_B (t : V) : B.map (fibre t) = A.map (fibre s) := by
    ext1 i j
    exact fibre_constPoly t _
  have hB : Homogeneous w₀ w₁ B := (hA.map _).map _
  obtain ⟨V', le, hs, K, st, -, ex⟩ :=
    exists_relative_resolution pos hB (fun D t t' ↦ by rw [fibre_B, fibre_B]) s
  obtain ⟨r, hr⟩ := K.exists_rank_eq ex (i := 1) hc
  have free : PuncturedFree (K.d 0) := fun t z hz ↦ by
    have rank (z : Coord c) (hz : z ≠ 0) : (((K.d 1).map (fibre t)).map (eval z)).rank = r := by
      rw [← hr t z hz, valueMatrix_of_mem _ (x := ((t : E), z)) t.2]
    exact free_range_of_rank (ex t 0)
      (minor_eq_zero_of_rank_eval_le pos fun z hz ↦ (rank z hz).le) (rank z hz).ge
  have := st.puncturedFree_iff.mp free ⟨s, hs⟩ y hy
  rwa [map_fibre_shrink, fibre_B] at this

/-! ### The upper resolving degrees -/

/-- **Upper resolving degrees** (Proposition 6.7). Every fibrewise exact complex is exact over
smooth germs at the terms `Fᵢ₊₁` with `c ≤ i + 2`. -/
theorem GradedComplex.smoothExact_upper [FiniteDimensional ℝ E] (K : GradedComplex V c)
    (ex : ∀ s, K.FibreExact s) {i : ℕ} (hi : c ≤ i + 2) (s : V) (y : Coord c) :
    Function.Exact ((K.d (i + 1)).map (toGerm s y)).mulVec ((K.d i).map (toGerm s y)).mulVec := by
  obtain ⟨r, hr⟩ := K.exists_rank_eq ex hi
  exact K.exact_toGerm_of_off ex s (fun y hy ↦ K.exactNear_of_rank_eq ex hr s hy) y

end Resolution
