module

public import Resolution.Perfection.Basic
public import Resolution.Perfection.Cycles
public import Resolution.Perfection.Syzygies
public import Resolution.Perfection.Tor
public import Resolution.Main

/-!
# Perfection and exactness of the polynomial resolution

Let a complex of graded free modules over the polynomials with smooth coefficients be exact. Near a
point of the zero section the smooth image of its first matrix is locally perfect if and only if the
complex is exact over the smooth germs, with unchanged matrices (Theorem 5.3 of the paper). Then the
smooth germs are Tor-independent of the polynomial image.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Filter Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

/-! ### Matrices of germs and their representatives -/

section Representatives

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X} {l m n : Type}

/-- The matrix of the germs at `p` of a matrix of functions that are smooth near `p`. -/
private def germMatrix {M : X → Matrix m n ℝ} (h : SmoothMatrix M p) : Matrix m n (SmoothGerm p) :=
  Matrix.of fun i j ↦ germAt (h i j)

/-- A matrix that is smooth near `p` is smooth near all points near `p`. -/
private theorem smoothMatrix_eventually_near [Finite m] [Finite n] {M : X → Matrix m n ℝ}
    (h : SmoothMatrix M p) : ∀ᶠ q in 𝓝 p, SmoothMatrix M q := by
  simp only [SmoothMatrix, eventually_all]
  exact fun i j ↦ (h i j).eventually

/-- The matrix of germs applied to a vector of germs is computed with representatives. -/
private theorem germMatrix_mulVec [Finite m] [Fintype n] {M : X → Matrix m n ℝ}
    (h : SmoothMatrix M p) {f : X → n → ℝ} (hf : ∀ i, SmoothNear (fun x ↦ f x i) p)
    {g : X → m → ℝ} (hg : ∀ i, SmoothNear (fun x ↦ g x i) p) :
    (germMatrix h *ᵥ fun i ↦ germAt (hf i)) = (fun i ↦ germAt (hg i)) ↔
      ∀ᶠ x in 𝓝 p, M x *ᵥ f x = g x := by
  classical
  have entry (a : m) : (germMatrix h *ᵥ fun i ↦ germAt (hf i)) a =
      germAt (SmoothNear.sum fun b (_ : b ∈ Finset.univ) ↦ (h a b).mul (hf b)) := by
    have push : ∀ t : Finset n, (∑ b ∈ t, germAt (h a b) * germAt (hf b)) =
        germAt (SmoothNear.sum fun b (_ : b ∈ t) ↦ (h a b).mul (hf b)) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        exact (germAt_eq_iff (hf := .const 0)).mpr (.of_forall fun x ↦ Finset.sum_empty.symm)
      | insert b t hb ih =>
        rw [Finset.sum_insert hb, ih]
        refine (germAt_eq_iff (hf := ((h a b).mul (hf b)).add
          (SmoothNear.sum fun b (_ : b ∈ t) ↦ (h a b).mul (hf b)))).mpr (.of_forall fun x ↦ ?_)
        simp only [Finset.sum_insert hb]
    exact push Finset.univ
  simp only [funext_iff, eventually_all, entry]
  exact forall_congr' fun a ↦ germAt_eq_iff

/-- A vector of smooth germs has a representative that is smooth near the point. -/
private theorem exists_representative_vector [Fintype n] (z : n → SmoothGerm p) :
    ∃ (f : X → n → ℝ) (h : SmoothNear f p),
      (fun i ↦ germAt (SmoothNear.pi_iff.mp h i)) = z := by
  choose f h e using fun i ↦ exists_germAt (z i)
  exact ⟨fun x i ↦ f i x, SmoothNear.pi_iff.mpr h, funext e⟩

/-- A vector of germs is a relation if and only if its representative is one near `p`. -/
private theorem germMatrix_mulVec_eq_zero [Fintype n] [Finite m] {M : X → Matrix m n ℝ}
    (h : SmoothMatrix M p) {f : X → n → ℝ} (hf : ∀ i, SmoothNear (fun x ↦ f x i) p) :
    (germMatrix h *ᵥ fun i ↦ germAt (hf i)) = 0 ↔ ∀ᶠ x in 𝓝 p, M x *ᵥ f x = 0 :=
  germMatrix_mulVec h hf (g := fun _ _ ↦ 0) fun _ ↦ .const 0

/-- Exactness of matrices of germs, stated with representatives. -/
private theorem exact_germMatrix_iff [Finite l] [Fintype m] [Fintype n] {M : X → Matrix l m ℝ}
    {N : X → Matrix m n ℝ} (hM : SmoothMatrix M p) (hN : SmoothMatrix N p) :
    Function.Exact (germMatrix hN).mulVec (germMatrix hM).mulVec ↔
      (∀ᶠ x in 𝓝 p, M x * N x = 0) ∧
        ∀ z : X → m → ℝ, SmoothNear z p → (∀ᶠ x in 𝓝 p, M x *ᵥ z x = 0) →
          ∃ w : X → n → ℝ, SmoothNear w p ∧ ∀ᶠ x in 𝓝 p, N x *ᵥ w x = z x := by
  classical
  constructor
  · intro ex
    constructor
    · have column (j : n) : ∀ᶠ x in 𝓝 p, M x *ᵥ (N x).col j = 0 := by
        refine (germMatrix_mulVec_eq_zero hM (f := fun x i ↦ N x i j) fun i ↦ hN i j).mp ?_
        refine (ex _).mpr ⟨Pi.single j 1, ?_⟩
        rw [Matrix.mulVec_single_one]
        rfl
      filter_upwards [eventually_all.mpr column] with x hx
      ext i j
      exact congrFun (hx j) i
    · intro z hz cycle
      obtain ⟨w, hw⟩ := (ex _).mp
        ((germMatrix_mulVec_eq_zero hM (SmoothNear.pi_iff.mp hz)).mpr cycle)
      obtain ⟨w, sw, rfl⟩ := exists_representative_vector w
      exact ⟨w, sw, (germMatrix_mulVec hN _ _).mp hw⟩
  · rintro ⟨zero, ex⟩ z
    obtain ⟨z, hz, rfl⟩ := exists_representative_vector z
    rw [germMatrix_mulVec_eq_zero]
    constructor
    · intro cycle
      obtain ⟨w, sw, hw⟩ := ex z hz cycle
      exact ⟨_, (germMatrix_mulVec hN (SmoothNear.pi_iff.mp sw) (SmoothNear.pi_iff.mp hz)).mpr hw⟩
    · rintro ⟨w, hw⟩
      obtain ⟨w, sw, rfl⟩ := exists_representative_vector w
      filter_upwards [zero, (germMatrix_mulVec hN _ _).mp hw] with x hx ex
      rw [← ex, Matrix.mulVec_mulVec, hx, Matrix.zero_mulVec]

/-- If every column of `C` is a combination of the columns of `N` near `p`, then `C` is the product
of `N` and a matrix that is smooth near `p`. -/
private theorem exists_smooth_factor [Fintype m] [Fintype n] {k : Type} [Finite k]
    {N : X → Matrix m n ℝ} {C : X → Matrix m k ℝ}
    (h : ∀ j, ∃ w : X → n → ℝ, SmoothNear w p ∧ ∀ᶠ x in 𝓝 p, N x *ᵥ w x = (C x).col j) :
    ∃ A : X → Matrix n k ℝ, SmoothMatrix A p ∧ ∀ᶠ x in 𝓝 p, N x * A x = C x := by
  choose w sw hw using h
  refine ⟨fun x ↦ Matrix.of fun i j ↦ w j x i, fun i j ↦ SmoothNear.pi_iff.mp (sw j) i, ?_⟩
  filter_upwards [eventually_all.mpr hw] with x hx
  ext i j
  exact congrFun (hx j) i

/-- A matrix whose image over the germs at `p` is contained in the image of `N` is a multiple of `N`
near `p`. -/
private theorem exists_smooth_factor_of_range_le [Fintype m] [Fintype n] {k : Type} [Fintype k]
    {N : X → Matrix m n ℝ} {C : X → Matrix m k ℝ} (hN : SmoothMatrix N p) (hC : SmoothMatrix C p)
    (le : LinearMap.range (germMatrix hC).mulVecLin ≤ LinearMap.range (germMatrix hN).mulVecLin) :
    ∃ A : X → Matrix n k ℝ, SmoothMatrix A p ∧ ∀ᶠ x in 𝓝 p, N x * A x = C x := by
  classical
  refine exists_smooth_factor fun j ↦ ?_
  obtain ⟨w, hw⟩ := le ⟨Pi.single j 1, rfl⟩
  obtain ⟨w, sw, rfl⟩ := exists_representative_vector w
  refine ⟨w, sw, (germMatrix_mulVec hN _ fun i ↦ hC i j).mp (hw.trans ?_)⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

/-- Exactness of the matrices of germs at all points near `p` gives generators of the relations. -/
private theorem relations_of_exact [Finite l] [Fintype m] [Fintype n] {M : X → Matrix l m ℝ}
    {N : X → Matrix m n ℝ} (hN : SmoothMatrix N p)
    (ex : ∀ᶠ q in 𝓝 p, ∃ (hM : SmoothMatrix M q) (hN : SmoothMatrix N q),
      Function.Exact (germMatrix hN).mulVec (germMatrix hM).mulVec) : Relations M N p where
  smooth := hN
  mul_eq_zero := ex.mono fun _ ⟨hM, hN, h⟩ ↦
    ((exact_germMatrix_iff hM hN).mp h).1.self_of_nhds
  exists_eq := ex.mono fun _ ⟨hM, hN, h⟩ ↦ ((exact_germMatrix_iff hM hN).mp h).2

/-- The relations over the germs at `p` form a finitely generated module if they are generated by
the columns of a matrix of functions. -/
private theorem fg_ker_of_relations [Finite l] [Fintype m] [Fintype n] {M : X → Matrix l m ℝ}
    {N : X → Matrix m n ℝ} (h : Relations M N p) (hM : SmoothMatrix M p) :
    (LinearMap.ker (germMatrix hM).mulVecLin).FG := by
  have ex := (exact_germMatrix_iff hM h.smooth).mpr ⟨h.mul_eq_zero, h.exists_eq.self_of_nhds⟩
  have eq : LinearMap.ker (germMatrix hM).mulVecLin =
      LinearMap.range (germMatrix h.smooth).mulVecLin :=
    LinearMap.exact_iff.mp ex
  have finite : Module.Finite (SmoothGerm p) (n → SmoothGerm p) :=
    Module.Finite.pi (h := fun _ ↦ Module.Finite.self _)
  rw [eq, LinearMap.range_eq_map]
  exact finite.fg_top.map _

end Representatives

/-! ### Matrices of smooth functions on an open set -/

section Dictionary

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X} {U : Opens X} {m n : Type}

/-- A matrix of smooth functions on `U` as a matrix-valued function, extended by zero. -/
private def extendMatrix (P : Matrix m n (smoothOn U)) (x : X) : Matrix m n ℝ :=
  P.map fun f ↦ extend f x

/-- The extension of a matrix of smooth functions on `U` is smooth near the points of `U`. -/
private theorem smoothMatrix_extendMatrix (P : Matrix m n (smoothOn U)) (h : p ∈ U) :
    SmoothMatrix (extendMatrix P) p :=
  fun i j ↦ smoothNear_extend (P i j) ⟨p, h⟩

/-- Exactness of two matrices of smooth functions on `U` at all points of `U` near `p` gives
generators of the relations near `p`. -/
private theorem relations_extendMatrix [Finite m] [Fintype n] {k : Type} [Fintype k]
    {P : Matrix m n (smoothOn U)} {Q : Matrix n k (smoothOn U)} (hp : p ∈ U)
    (ex : ∀ᶠ q in 𝓝 p, ∀ h : q ∈ U,
      Function.Exact (Q.map (germOn ⟨q, h⟩)).mulVec (P.map (germOn ⟨q, h⟩)).mulVec) :
    Relations (extendMatrix P) (extendMatrix Q) p := by
  refine relations_of_exact (smoothMatrix_extendMatrix Q hp) ?_
  filter_upwards [ex, U.isOpen.mem_nhds hp] with q hq h
  exact ⟨smoothMatrix_extendMatrix P h, smoothMatrix_extendMatrix Q h, hq h⟩

/-- The matrices of a finite exact sequence of smooth matrices near `p` are resolvable at `p`. -/
private theorem resolvable_extendMatrix {rank : ℕ → ℕ} {length : ℕ}
    (hr : ∀ i, length ≤ i → rank i = 0)
    (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) (smoothOn U)) (hp : p ∈ U)
    (ex : ∀ᶠ q in 𝓝 p, ∀ (h : q ∈ U) (i : ℕ), Function.Exact
      ((D (i + 1)).map (germOn ⟨q, h⟩)).mulVec ((D i).map (germOn ⟨q, h⟩)).mulVec)
    (k i : ℕ) (hk : length ≤ i + k) : Resolvable k (extendMatrix (D i)) p := by
  induction k generalizing i with
  | zero =>
    have : IsEmpty (Fin (rank (i + 1))) := by
      rw [hr (i + 1) (by lia)]
      infer_instance
    refine ⟨.const _, .of_forall fun x ↦ Matrix.mul_zero _, .of_forall fun q z _ _ ↦ ?_⟩
    exact ⟨fun _ ↦ 0, .const 0, .of_forall fun x ↦ Subsingleton.elim _ _⟩
  | succ k ih =>
    exact ⟨_, _, extendMatrix (D (i + 1)),
      relations_extendMatrix hp (ex.mono fun q hq h ↦ hq h i), ih (i + 1) (by lia)⟩

/-- The image of `M'` near `p` is the image of a matrix whose relations have a finite free
resolution near `p`. -/
private def ImageResolvable {l m' : Type} [Fintype m'] (M' : X → Matrix l m' ℝ) (p : X) : Prop :=
  ∃ (m : Type) (_ : Fintype m) (M : X → Matrix l m ℝ) (k : ℕ), Resolvable k M p ∧
    ∃ (A : X → Matrix m m' ℝ) (B : X → Matrix m' m ℝ), SmoothMatrix A p ∧ SmoothMatrix B p ∧
      (∀ᶠ x in 𝓝 p, M x * A x = M' x) ∧ ∀ᶠ x in 𝓝 p, M' x * B x = M x

end Dictionary

/-! ### Homogeneous matrices on the tube -/

section Tube

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V V' : Opens E} {c a b e : ℕ}
  {w₀ : Fin a → ℤ} {w₁ : Fin b → ℤ} {w₂ : Fin e → ℤ}

/-- The germs of a polynomial matrix do not change under restriction of the parameters. -/
private theorem map_toGerm_shrink (le : V' ≤ V) (A : Matrix (Fin a) (Fin b) (Poly V c)) (s : V')
    (y : Coord c) :
    (A.map (Resolution.shrink le)).map (toGerm s y) = A.map (toGerm (⟨s, le s.2⟩ : V) y) := by
  ext1 i j
  refine (germAt_eq_iff (hf := smoothNear_value _ s y)
    (hg := smoothNear_value (A i j) (⟨s, le s.2⟩ : V) y)).mpr ?_
  filter_upwards [(isOpen_tube V' c).mem_nhds s.2] with x hx
  exact value_shrink le _ hx

/-- Exactness of the matrices of germs gives exactness of representatives. -/
private theorem exactNear_of_exact_toGerm {M : Matrix (Fin a) (Fin b) (Poly V c)}
    {N : Matrix (Fin b) (Fin e) (Poly V c)} {s : V} {y : Coord c}
    (h : Function.Exact (N.map (toGerm s y)).mulVec (M.map (toGerm s y)).mulVec) :
    ExactNear (valueMatrix M) (valueMatrix N) ((s : E), y) :=
  ((exact_germMatrix_iff (smoothMatrix_valueMatrix M s y)
    (smoothMatrix_valueMatrix N s y)).mp h).2

/-- The weights turn the value of a homogeneous matrix at a dilated point into its value at the
original point. -/
private theorem valueMatrix_dilate_mulVec {M : Matrix (Fin a) (Fin b) (Poly V c)}
    (hM : Homogeneous w₀ w₁ M) {t : ℝ} (ht : t ≠ 0) (s : E) (y : Coord c) (v : Fin b → ℝ) :
    (valueMatrix M (s, t • y) *ᵥ fun j ↦ t ^ (-w₁ j) * v j) =
      fun i ↦ t ^ (-w₀ i) * (valueMatrix M (s, y) *ᵥ v) i := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [valueMatrix_dilate hM, sub_eq_add_neg, zpow_add₀ ht, zpow_neg t (w₁ j)]
  field_simp

/-- **Dilation.** Exactness of homogeneous matrices at a dilated point gives exactness at the
original point. -/
private theorem exactNear_of_dilate {M : Matrix (Fin a) (Fin b) (Poly V c)}
    {N : Matrix (Fin b) (Fin e) (Poly V c)} (hM : Homogeneous w₀ w₁ M) (hN : Homogeneous w₁ w₂ N)
    {t : ℝ} (ht : t ≠ 0) {s : E} {y : Coord c}
    (h : ExactNear (valueMatrix M) (valueMatrix N) (s, t • y)) :
    ExactNear (valueMatrix M) (valueMatrix N) (s, y) := by
  intro z hz cycle
  have dilate (r : ℝ) (q : E × Coord c) :
      SmoothNear (fun x : E × Coord c ↦ (x.1, r • x.2)) q :=
    .of_contDiff (contDiff_fst.prodMk (contDiff_snd.const_smul r))
  have back : ((s, t • y).1, t⁻¹ • (s, t • y).2) = (s, y) := by simp [ht]
  have smooth₁ : SmoothNear (fun x : E × Coord c ↦ z (x.1, t⁻¹ • x.2)) (s, t • y) :=
    SmoothNear.comp (q := fun x : E × Coord c ↦ (x.1, t⁻¹ • x.2)) (by rwa [back])
      (dilate t⁻¹ (s, t • y))
  obtain ⟨w, sw, hw⟩ := h (fun x j ↦ t ^ (-w₁ j) * z (x.1, t⁻¹ • x.2) j)
    (SmoothNear.pi_iff.mpr fun j ↦
      (SmoothNear.const _).mul (SmoothNear.pi_iff.mp smooth₁ j)) <| by
    have tends := (dilate t⁻¹ (s, t • y)).continuousAt.tendsto
    rw [back] at tends
    filter_upwards [tends.eventually cycle] with x hx
    have := valueMatrix_dilate_mulVec hM ht x.1 (t⁻¹ • x.2) (z (x.1, t⁻¹ • x.2))
    rw [smul_inv_smul₀ ht, hx] at this
    exact this.trans (funext fun i ↦ mul_zero _)
  have smooth₂ : SmoothNear (fun x : E × Coord c ↦ w (x.1, t • x.2)) (s, y) :=
    SmoothNear.comp (q := fun x : E × Coord c ↦ (x.1, t • x.2)) sw (dilate t (s, y))
  refine ⟨fun x j ↦ t ^ w₂ j * w (x.1, t • x.2) j, SmoothNear.pi_iff.mpr fun j ↦
    (SmoothNear.const _).mul (SmoothNear.pi_iff.mp smooth₂ j), ?_⟩
  filter_upwards [(dilate t (s, y)).continuousAt.tendsto.eventually hw] with x hx
  have := valueMatrix_dilate_mulVec hN ht x.1 x.2 fun j ↦ t ^ w₂ j * w (x.1, t • x.2) j
  simp only [← mul_assoc, ← zpow_add₀ ht, neg_add_cancel, zpow_zero, one_mul] at this
  rw [hx] at this
  ext i
  have entry := congrFun this i
  simp only [inv_smul_smul₀ ht] at entry
  exact (mul_left_cancel₀ (zpow_ne_zero _ ht) entry).symm

end Tube

/-! ### Local perfection and exactness -/

section Induction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V V' : Opens E} {c : ℕ}

/-- Restriction to the same parameter set does not change a matrix. -/
private theorem map_shrink_refl {a b : ℕ} (A : Matrix (Fin a) (Fin b) (Poly V c)) :
    A.map (Resolution.shrink (le_refl V)) = A :=
  Matrix.ext fun i j ↦ fibre_ext fun s ↦ fibre_shrink le_rfl s (A i j)

/-- Successive differentials of a complex that is exact over the polynomials have product zero. -/
private theorem d_mul_d_of_polynomialExact {K : GradedComplex V c} (ex : K.PolynomialExact)
    (i : ℕ) : K.d i * K.d (i + 1) = 0 := by
  have h := ex V le_rfl i
  rw [map_shrink_refl, map_shrink_refl] at h
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  exact (h _).mpr ⟨_, rfl⟩

/-- **One step of the induction.** If the image of a differential is the image of a matrix whose
relations have a finite free resolution near `(s₀, 0)`, then the next differential has the same
property, and the complex is exact between the two at all points near `(s₀, 0)`. -/
private theorem imageResolvable_succ [FiniteDimensional ℝ E] {K : GradedComplex V c}
    (ex : K.PolynomialExact) (s₀ : V) {i : ℕ}
    (h : ImageResolvable (valueMatrix (K.d i)) ((s₀ : E), (0 : Coord c))) :
    ImageResolvable (valueMatrix (K.d (i + 1))) ((s₀ : E), (0 : Coord c)) ∧
      ∀ᶠ q in 𝓝 ((s₀ : E), (0 : Coord c)),
        ExactNear (valueMatrix (K.d i)) (valueMatrix (K.d (i + 1))) q := by
  classical
  obtain ⟨m, _, M, k, res, A, B, sA, sB, eqA, eqB⟩ := h
  obtain ⟨n, _, N, rel, k', res'⟩ := res.exists_relations sA sB eqA eqB
  have fg : (LinearMap.ker ((K.d i).map (toGerm s₀ 0)).mulVecLin).FG :=
    fg_ker_of_relations rel (smoothMatrix_valueMatrix (K.d i) s₀ 0)
  have exact := exactNear_of_exact_toGerm <| exact_toGerm_zero_of_fg (K.homogeneous i)
    (K.homogeneous (i + 1)) (fun V' le ↦ ex V' le i) s₀ fg
  obtain ⟨B', sB', eqB'⟩ : ∃ B' : E × Coord c → Matrix (Fin (K.rank (i + 1 + 1))) n ℝ,
      SmoothMatrix B' ((s₀ : E), 0) ∧
        ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)), valueMatrix (K.d (i + 1)) x * B' x = N x := by
    refine exists_smooth_factor fun j ↦ exact (fun x ↦ (N x).col j)
      (SmoothNear.pi_iff.mpr fun a ↦ rel.smooth a j) ?_
    filter_upwards [rel.mul_eq_zero] with x hx
    exact funext fun a ↦ congrFun (congrFun hx a) j
  obtain ⟨A', sA', eqA'⟩ : ∃ A' : E × Coord c → Matrix n (Fin (K.rank (i + 1 + 1))) ℝ,
      SmoothMatrix A' ((s₀ : E), 0) ∧
        ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)), N x * A' x = valueMatrix (K.d (i + 1)) x := by
    refine exists_smooth_factor fun j ↦ rel.exists_eq.self_of_nhds
      (fun x ↦ (valueMatrix (K.d (i + 1)) x).col j)
      (SmoothNear.pi_iff.mpr fun a ↦ smoothMatrix_valueMatrix (K.d (i + 1)) s₀ 0 a j) ?_
    filter_upwards [(isOpen_tube V c).mem_nhds s₀.2] with x hx
    have zero := valueMatrix_mul (K.d i) (K.d (i + 1)) hx
    rw [d_mul_d_of_polynomialExact ex i] at zero
    refine funext fun a ↦ (congrFun (congrFun zero.symm a) j).trans ?_
    exact (value_of_mem _ hx).trans (by simp)
  refine ⟨⟨n, _, N, k', res', A', B', sA', sB', eqA', eqB'⟩, ?_⟩
  filter_upwards [rel.exists_eq, eqB'.eventually_nhds, smoothMatrix_eventually_near sB'] with
    q hq eq sq z hz cycle
  obtain ⟨w, sw, hw⟩ := hq z hz cycle
  refine ⟨fun x ↦ B' x *ᵥ w x, sq.mulVec sw, ?_⟩
  filter_upwards [hw, eq] with x hx ex
  rw [Matrix.mulVec_mulVec, ex, hx]

/-- The first differential of a complex with locally perfect smooth image has the image of a matrix
whose relations have a finite free resolution. -/
private theorem imageResolvable_of_locallyPerfect {a b : ℕ} {A : Matrix (Fin a) (Fin b) (Poly V c)}
    {s₀ : V} {y₀ : Coord c} (h : LocallyPerfect A s₀ y₀) :
    ImageResolvable (valueMatrix A) ((s₀ : E), y₀) := by
  obtain ⟨U, rank, length, P, D, hp, hr, ex⟩ := h
  have near : ∀ᶠ q : E × Coord c in 𝓝 ((s₀ : E), y₀), q.1 ∈ V :=
    (isOpen_tube V c).mem_nhds s₀.2
  have res : Resolvable (length + 1) (extendMatrix P) ((s₀ : E), y₀) :=
    ⟨_, _, extendMatrix (D 0),
      relations_extendMatrix hp (near.mono fun q hq h ↦ (ex ⟨q.1, hq⟩ q.2 h).2.1),
      resolvable_extendMatrix hr D hp (near.mono fun q hq h ↦ (ex ⟨q.1, hq⟩ q.2 h).2.2)
        length 0 (by lia)⟩
  have range := (ex s₀ y₀ hp).1
  obtain ⟨F, sF, eqF⟩ := exists_smooth_factor_of_range_le (smoothMatrix_extendMatrix P hp)
    (smoothMatrix_valueMatrix A s₀ y₀) range.ge
  obtain ⟨G, sG, eqG⟩ := exists_smooth_factor_of_range_le (smoothMatrix_valueMatrix A s₀ y₀)
    (smoothMatrix_extendMatrix P hp) range.le
  exact ⟨_, _, _, _, res, F, G, sF, sG, eqF, eqG⟩

/-- Local perfection at a point of the zero section gives exactness over the smooth germs on a
product neighborhood of this point. -/
private theorem exists_smoothExact_of_locallyPerfect [FiniteDimensional ℝ E] {K : GradedComplex V c}
    (ex : K.PolynomialExact) {s₀ : V} (h : LocallyPerfect (K.d 0) s₀ 0) :
    ∃ (V' : Opens E) (ε : ℝ), (s₀ : E) ∈ V' ∧ 0 < ε ∧
      ∀ (s : V) (y : Coord c), (s : E) ∈ V' → ‖y‖ < ε → K.SmoothExact s y := by
  have image (i : ℕ) : ImageResolvable (valueMatrix (K.d i)) ((s₀ : E), (0 : Coord c)) := by
    induction i with
    | zero => exact imageResolvable_of_locallyPerfect h
    | succ i ih => exact (imageResolvable_succ ex s₀ ih).1
  have all : ∀ᶠ q in 𝓝 ((s₀ : E), (0 : Coord c)), ∀ i ∈ Finset.range K.length,
      ExactNear (valueMatrix (K.d i)) (valueMatrix (K.d (i + 1))) q :=
    (Finset.eventually_all _).mpr fun i _ ↦ (imageResolvable_succ ex s₀ (image i)).2
  obtain ⟨S, hS, T, hT, sub⟩ := mem_nhds_prod_iff.mp all
  obtain ⟨ε, pos, ball⟩ := Metric.mem_nhds_iff.mp hT
  refine ⟨⟨interior S, isOpen_interior⟩, ε, mem_interior_iff_mem_nhds.mpr hS, pos,
    fun s y hs hy i ↦ ?_⟩
  by_cases hi : i < K.length
  · refine exact_toGerm_of_exactNear (d_mul_d_of_polynomialExact ex i) ?_
    exact sub (Set.mk_mem_prod (interior_subset hs) (ball (mem_ball_zero_iff.mpr hy))) i
      (Finset.mem_range.mpr hi)
  · have : IsEmpty (Fin (K.rank (i + 1))) := by
      rw [K.rank_eq_zero (i + 1) (by lia)]
      infer_instance
    intro z
    rw [Subsingleton.elim z 0, Matrix.mulVec_zero]
    exact iff_of_true rfl ⟨0, Subsingleton.elim _ _⟩

/-- Exactness over the smooth germs on a product neighborhood extends to the whole tube over its
base by the dilations of the normal space. -/
private theorem smoothExact_of_forall_norm_lt {K : GradedComplex V c} (ex : K.PolynomialExact)
    {ε : ℝ} (pos : 0 < ε) {s : V} (h : ∀ y : Coord c, ‖y‖ < ε → K.SmoothExact s y) (y : Coord c) :
    K.SmoothExact s y := by
  obtain ⟨t, ht, small⟩ : ∃ t : ℝ, t ≠ 0 ∧ ‖t • y‖ < ε := by
    have pos' : 0 < ‖y‖ + 1 := by positivity
    refine ⟨ε / (‖y‖ + 1), (div_pos pos pos').ne', ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (div_pos pos pos').le, div_mul_eq_mul_div, div_lt_iff₀ pos']
    exact mul_lt_mul_of_pos_left (lt_add_one _) pos
  exact fun i ↦ exact_toGerm_of_exactNear (d_mul_d_of_polynomialExact ex i) <|
    exactNear_of_dilate (K.homogeneous i) (K.homogeneous (i + 1)) ht
      (exactNear_of_exact_toGerm (h _ small i))

/-- The function defined by a polynomial, as a smooth function on an open subset of the tube. -/
private def valueOn {U : Opens (E × Coord c)} (hU : ∀ x ∈ U, x.1 ∈ V) (P : Poly V c) :
    smoothOn U :=
  ⟨fun x ↦ value P x, value P, (contDiffOn_value P).mono hU, fun _ ↦ rfl⟩

/-- The functions defined by a polynomial matrix have the germs of this matrix. -/
private theorem map_valueOn {U : Opens (E × Coord c)} (hU : ∀ x ∈ U, x.1 ∈ V) {a b : ℕ}
    (A : Matrix (Fin a) (Fin b) (Poly V c)) {s : V} {y : Coord c} (h : ((s : E), y) ∈ U) :
    (A.map (valueOn hU)).map (germOn ⟨_, h⟩) = A.map (toGerm s y) := by
  ext1 i j
  refine (germAt_eq_iff (hf := smoothNear_extend _ ⟨((s : E), y), h⟩)
    (hg := smoothNear_value (A i j) s y)).mpr ?_
  filter_upwards [U.isOpen.mem_nhds h] with x hx
  exact extend_of_mem _ hx

/-- If the complex is exact over the smooth germs at all points of a neighborhood, then its values
are a finite free resolution, so the smooth image is locally perfect. -/
private theorem locallyPerfect_of_smoothExact {K : GradedComplex V c} {s₀ : V} {y₀ : Coord c}
    {V' : Opens E} (hs : (s₀ : E) ∈ V')
    (h : ∀ (s : V) (y : Coord c), (s : E) ∈ V' → K.SmoothExact s y) :
    LocallyPerfect (K.d 0) s₀ y₀ := by
  let U : Opens (E × Coord c) := ⟨{x | x.1 ∈ V' ⊓ V}, isOpen_tube (V' ⊓ V) c⟩
  have hU : ∀ x ∈ U, x.1 ∈ V := fun x hx ↦ hx.2
  refine ⟨U, fun i ↦ K.rank (i + 1), K.length, (K.d 0).map (valueOn hU),
    fun i ↦ (K.d (i + 1)).map (valueOn hU), ⟨hs, s₀.2⟩,
    fun i hi ↦ K.rank_eq_zero (i + 1) (by lia), fun s y hx ↦ ⟨?_, ?_, fun i ↦ ?_⟩⟩
  · rw [map_valueOn]
    rfl
  · rw [map_valueOn, map_valueOn]
    exact h s y hx.1 0
  · rw [map_valueOn, map_valueOn]
    exact h s y hx.1 (i + 1)

end Induction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V V' : Opens E} {c : ℕ}

/-- **Perfection and realization** (Theorem 5.3). Let `K` be a finite graded resolution over the
polynomials with smooth coefficients, and let `s₀` be a parameter. The following are equivalent:

* the smooth image of the first matrix is locally perfect at the point `(s₀, 0)`;
* over the smooth germs `K` is exact at all points of a product neighborhood of `(s₀, 0)`;
* over the smooth germs `K` is exact at all points of the tube over a neighborhood of `s₀`. -/
theorem GradedComplex.locallyPerfect_tfae [FiniteDimensional ℝ E] (K : GradedComplex V c)
    (ex : K.PolynomialExact) (s₀ : V) :
    [LocallyPerfect (K.d 0) s₀ 0,
      ∃ (V' : Opens E) (ε : ℝ), (s₀ : E) ∈ V' ∧ 0 < ε ∧
        ∀ (s : V) (y : Coord c), (s : E) ∈ V' → ‖y‖ < ε → K.SmoothExact s y,
      ∃ V' : Opens E, (s₀ : E) ∈ V' ∧
        ∀ (s : V) (y : Coord c), (s : E) ∈ V' → K.SmoothExact s y].TFAE := by
  tfae_have 1 → 2 := exists_smoothExact_of_locallyPerfect ex
  tfae_have 2 → 3 := fun ⟨V', _, hs, pos, h⟩ ↦
    ⟨V', hs, fun s y hy ↦ smoothExact_of_forall_norm_lt ex pos (fun y ↦ h s y hy) y⟩
  tfae_have 3 → 1 := fun ⟨_, hs, h⟩ ↦ locallyPerfect_of_smoothExact hs h
  tfae_finish

/-- **Tor-independence.** Let `K` be a finite graded resolution over the polynomials with smooth
coefficients that is exact over the smooth germs at the point `(s, y)`. Then, over every open set
`V'` that contains `s`, the smooth image is the base change of the polynomial image, and the
positive `Tor` groups of the smooth germs and the polynomial image vanish. -/
theorem GradedComplex.torIndependent_of_smoothExact (K : GradedComplex V c)
    (ex : K.PolynomialExact) (le : V' ≤ V) (s : V') (y : Coord c)
    (h : K.SmoothExact ⟨s, le s.2⟩ y) :
    letI := germAlgebra s y
    Function.Injective (comparison ((K.d 0).map (Resolution.shrink le)) s y) ∧
      LinearMap.range (comparison ((K.d 0).map (Resolution.shrink le)) s y) =
        imageAt ((K.d 0).map (Resolution.shrink le)) s y ∧
      ∀ i, IsZero (((Tor (ModuleCat (Poly V' c)) (i + 1)).obj
        (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj
          (ModuleCat.of _ (LinearMap.range ((K.d 0).map (Resolution.shrink le)).mulVecLin))) := by
  let := germAlgebra s y
  have exact (i : ℕ) : Function.Exact
      (((K.d (i + 1)).map (Resolution.shrink le)).map (toGerm s y)).mulVec
      (((K.d i).map (Resolution.shrink le)).map (toGerm s y)).mulVec := by
    rw [map_toGerm_shrink, map_toGerm_shrink]
    exact h i
  have zero : (K.d 0).map (Resolution.shrink le) * (K.d 1).map (Resolution.shrink le) = 0 := by
    rw [← Matrix.map_mul, d_mul_d_of_polynomialExact ex 0]
    exact Matrix.map_zero _ (map_zero _)
  exact ⟨comparison_injective zero (exact 0), range_comparison _ s y,
    isZero_tor_of_exact (fun i ↦ (K.d i).map (Resolution.shrink le)) (ex V' le)
      (SmoothGerm ((s : E), y)) exact⟩

end Resolution
