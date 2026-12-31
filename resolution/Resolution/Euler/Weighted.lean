module

public import Resolution.Analysis.Dilation
public import Resolution.Euler.Polynomial
public import Resolution.Euler.Suspension
public import Resolution.Main
public import Resolution.Perfection.Representatives
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Homogeneous generators of modules with weights

Let `F` be a locally finitely generated module of sections of a free smooth bundle on the tube,
whose frame has integral weights, and let `F` be stable under the Euler operator of these weights.
Near a point of the zero section `F` is the smooth image of a homogeneous matrix of polynomials in
the normal variables with smooth coefficients (Lemma 5.1 of the paper).

A homogeneous matrix commutes with the Euler operators of its source and its target
(`mulVec_weightedEuler`). So its kernel is stable under the Euler operator of the source, and the
theorem applies to it (see `Perfection/Kernels.lean`).
-/

@[expose] public section

noncomputable section

open Filter Topology MvPolynomial TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {b c m n : ℕ}
  {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ}

/-! ### Euler's equation -/

/-- A smooth function with `E h = -(n + 1) h` on a product tube vanishes, because
`t ^ (n + 1) h(s, t y)` is constant for `0 ≤ t ≤ 1`. -/
private theorem weighted_eq_zero {ε : ℝ} (pos : 0 < ε) (n : ℕ) {h : E × Coord c → ℝ}
    (sh : ContDiffOn ℝ ∞ h ((V : Set E) ×ˢ Metric.ball 0 ε))
    (euler_eq : ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε,
      fderiv ℝ h x (euler x) = -((n : ℝ) + 1) * h x)
    {x : E × Coord c} (hx : x ∈ (V : Set E) ×ˢ Metric.ball 0 ε) : h x = 0 := by
  have op : IsOpen ((V : Set E) ×ˢ Metric.ball (0 : Coord c) ε) := V.isOpen.prod Metric.isOpen_ball
  have deriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) * h (x.1, t • x.2)) 0 t := by
    have mem : (x.1, t • x.2) ∈ (V : Set E) ×ˢ Metric.ball (0 : Coord c) ε :=
      ⟨hx.1, (convex_ball 0 ε).smul_mem_of_zero_mem (Metric.mem_ball_self pos) hx.2 ht⟩
    have ray : HasDerivAt (fun t : ℝ ↦ (x.1, t • x.2)) ((0, x.2) : E × Coord c) t :=
      (hasDerivAt_const t x.1).prodMk (by simpa using (hasDerivAt_id t).smul_const x.2)
    have line := ((sh.contDiffAt (op.mem_nhds mem)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t ray
    have radial : t * fderiv ℝ h (x.1, t • x.2) (0, x.2) =
        -((n : ℝ) + 1) * h (x.1, t • x.2) := by
      rw [← euler_eq _ mem, ← smul_eq_mul, ← map_smul]
      simp [euler]
    refine ((hasDerivAt_pow (n + 1) t).fun_mul line).congr_deriv ?_
    simp only [Function.comp_apply, Nat.add_sub_cancel]
    push_cast
    linear_combination t ^ n * radial
  simpa using constant_of_has_deriv_right_zero
    (fun t ht ↦ (deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) 1
    (Set.right_mem_Icc.mpr zero_le_one)

/-- A smooth function with `E h = d h` on a product tube, where `d` is an integer, is a homogeneous
polynomial of degree `d` in the normal variables. It vanishes if `d` is negative. -/
theorem exists_polynomial_of_int {ε : ℝ} (pos : 0 < ε) (d : ℤ) {h : E × Coord c → ℝ}
    (sh : ContDiffOn ℝ ∞ h ((V : Set E) ×ˢ Metric.ball 0 ε))
    (euler_eq : ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, fderiv ℝ h x (euler x) = (d : ℝ) * h x) :
    ∃ P : Poly V c, (∀ k, P.coeff k ≠ 0 → (k.degree : ℤ) = d) ∧
      ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, h x = value P x := by
  obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, d = n ∨ d = Int.negSucc n := by
    cases d with
    | ofNat n => exact ⟨n, .inl rfl⟩
    | negSucc n => exact ⟨n, .inr rfl⟩
  · obtain ⟨P, hP, eq⟩ := exists_polynomial pos n sh (by simpa using euler_eq)
    exact ⟨P, fun k ne ↦ congrArg _ (not_imp_comm.mp hP.coeff_eq_zero ne), eq⟩
  · refine ⟨0, fun k ne ↦ absurd (by simp) ne, fun x hx ↦ ?_⟩
    rw [weighted_eq_zero pos n sh (fun x hx ↦ by simpa using euler_eq x hx) hx,
      value_of_mem _ hx.1, map_zero, map_zero]

/-- The entries of a homogeneous matrix are eigenvectors of the Euler field, with the degrees as
eigenvalues. -/
theorem Homogeneous.fderiv_value_euler {A : Matrix (Fin m) (Fin n) (Poly V c)}
    (hA : Homogeneous w₀ w₁ A) (i : Fin m) (j : Fin n) {x : E × Coord c} (hx : x.1 ∈ V) :
    fderiv ℝ (value (A i j)) x (euler x) = ((w₁ j - w₀ i : ℤ) : ℝ) * value (A i j) x := by
  have left := hasDerivAt_dilation
    ((smoothNear_value (A i j) ⟨x.1, hx⟩ x.2).contDiffAt.differentiableAt (by simp))
  have right := ((hasDerivAt_zpow (w₁ j - w₀ i) (1 : ℝ) (.inl one_ne_zero)).mul_const
    (value (A i j) x)).congr_of_eventuallyEq
      (.of_forall fun r ↦ valueMatrix_dilate hA r x.1 x.2 i j)
  simpa using left.unique right

/-- The columns of a homogeneous matrix are eigenvectors of the Euler operator of the weights of the
target. The eigenvalues are the weights of the source. -/
theorem weightedEuler_column {A : Matrix (Fin m) (Fin n) (Poly V c)} (hA : Homogeneous w₀ w₁ A)
    (j : Fin n) {x : E × Coord c} (hx : x.1 ∈ V) :
    weightedEuler w₀ (fun z i ↦ value (A i j) z) x = (w₁ j : ℝ) • fun i ↦ value (A i j) x := by
  funext i
  have eq := hA.fderiv_value_euler i j hx
  push_cast at eq
  simp only [weightedEuler, Pi.smul_apply, smul_eq_mul]
  linear_combination eq

/-- A homogeneous matrix commutes with the Euler operators of its source and its target. -/
theorem mulVec_weightedEuler {A : Matrix (Fin m) (Fin n) (Poly V c)} (hA : Homogeneous w₀ w₁ A)
    {u : E × Coord c → Fin n → ℝ} {x : E × Coord c} (hx : x.1 ∈ V) (hu : DifferentiableAt ℝ u x) :
    valueMatrix A x *ᵥ weightedEuler w₁ u x =
      weightedEuler w₀ (fun z ↦ valueMatrix A z *ᵥ u z) x := by
  funext i
  have dA (j : Fin n) : DifferentiableAt ℝ (value (A i j)) x :=
    (smoothNear_value (A i j) ⟨x.1, hx⟩ x.2).contDiffAt.differentiableAt (by simp)
  have du (j : Fin n) : DifferentiableAt ℝ (fun z ↦ u z j) x := differentiableAt_pi.mp hu j
  change ∑ j, value (A i j) x * (fderiv ℝ (fun z ↦ u z j) x (euler x) + (w₁ j : ℝ) * u x j) =
    fderiv ℝ (fun z ↦ ∑ j, value (A i j) z * u z j) x (euler x) +
      (w₀ i : ℝ) * ∑ j, value (A i j) x * u x j
  rw [fderiv_fun_sum fun j _ ↦ (dA j).fun_mul (du j), _root_.sum_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have eq := hA.fderiv_value_euler i j hx
  push_cast at eq
  rw [fderiv_fun_mul (dA j) (du j)]
  simp only [add_apply, smul_apply, smul_eq_mul, eq]
  ring

/-! ### Homogeneous generators -/

/-- Lemma 5.1 for matrices. Let the Euler operator of the weights `v` map the columns of a smooth
matrix `G` to combinations of these columns, near a point of the zero section. Then near this point
the columns of `G` and those of a homogeneous matrix `Y` generate each other. -/
theorem exists_homogeneous_matrix [FiniteDimensional ℝ E] (v : Fin b → ℤ) {s₀ : E} {ι : Type}
    [Fintype ι] {G : E × Coord c → Matrix (Fin b) ι ℝ} {C : E × Coord c → Matrix ι ι ℝ}
    (sG : SmoothMatrix G (s₀, 0)) (sC : SmoothMatrix C (s₀, 0))
    (eq : ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), ∀ j,
      weightedEuler v (fun z a ↦ G z a j) x = fun a ↦ (G x * C x) a j) :
    ∃ (V : Opens E) (n : ℕ) (w : Fin n → ℤ) (Y : Matrix (Fin b) (Fin n) (Poly V c))
      (S : E × Coord c → Matrix ι (Fin n) ℝ) (T : E × Coord c → Matrix (Fin n) ι ℝ),
      s₀ ∈ V ∧ Homogeneous v w Y ∧ SmoothMatrix S (s₀, 0) ∧ SmoothMatrix T (s₀, 0) ∧
        (∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), G x * S x = valueMatrix Y x) ∧
        ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), valueMatrix Y x * T x = G x := by
  let e := Fintype.equivFin ι
  obtain ⟨n, w, H, sH, eH, mem, gen⟩ := exists_weighted_generators v
    (G := fun j x a ↦ G x a (e.symm j)) (C := fun j l x ↦ C x (e.symm l) (e.symm j))
    (fun j ↦ SmoothNear.pi_iff.mpr fun a ↦ sG a (e.symm j)) (fun j l ↦ sC _ _) fun j ↦ by
      filter_upwards [eq] with x hx
      rw [hx (e.symm j)]
      funext a
      rw [Matrix.mul_apply, ← e.symm.sum_comp]
      simp [mul_comm]
  choose f sf ef using mem
  choose g sg eg using gen
  have good : ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), ∀ i,
      ContDiffAt ℝ ∞ (H i) x ∧ weightedEuler v (H i) x = (w i : ℝ) • H i x :=
    eventually_all.mpr fun i ↦ (sH i).and (eH i)
  obtain ⟨A, hA, B, hB, sub⟩ := mem_nhds_prod_iff.mp good
  obtain ⟨V, hV, op, hs⟩ := mem_nhds_iff.mp hA
  obtain ⟨ε, pos, hε⟩ := Metric.mem_nhds_iff.mp hB
  choose P hP eP using fun (a : Fin b) (i : Fin n) ↦
    exists_polynomial_of_int (V := ⟨V, op⟩) pos (w i - v a) (h := fun x ↦ H i x a)
      (fun x hx ↦ (contDiffAt_pi.mp (sub (Set.prod_mono hV hε hx) i).1 a).contDiffWithinAt)
      fun x hx ↦ by
        have entry := congrFun (sub (Set.prod_mono hV hε hx) i).2 a
        simp only [weightedEuler, Pi.smul_apply, smul_eq_mul] at entry
        push_cast
        linear_combination entry
  have tube : ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), x ∈ V ×ˢ Metric.ball (0 : Coord c) ε :=
    (op.prod Metric.isOpen_ball).mem_nhds ⟨hs, Metric.mem_ball_self pos⟩
  refine ⟨⟨V, op⟩, n, w, Matrix.of P, fun x ↦ Matrix.of fun j i ↦ f i (e j) x,
    fun x ↦ Matrix.of fun i j ↦ g (e j) i x, hs, hP, fun j i ↦ sf i (e j), fun i j ↦ sg (e j) i,
    ?_, ?_⟩
  · filter_upwards [tube, eventually_all.mpr ef] with x hx h
    ext a i
    change _ = value (P a i) x
    rw [← eP a i x hx, h i, Matrix.mul_apply, ← e.symm.sum_comp]
    simp [mul_comm]
  · filter_upwards [tube, eventually_all.mpr eg] with x hx h
    ext a j
    have entry := congrFun (h (e j)) a
    simp only [e.symm_apply_apply] at entry
    rw [entry, Matrix.mul_apply]
    simp [valueMatrix, ← eP a _ x hx, mul_comm]

/-! ### Modules of germs of sections -/

/-- A submodule of the free module of rank `b` over the smooth functions on the tube, given by its
stalks. The stalks at different points need not be related. -/
abbrev SectionModule (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (c b : ℕ) : Type :=
  ∀ p : E × Coord c, Submodule (SmoothGerm p) (Fin b → SmoothGerm p)

/-- The germs at `p` of the components of a vector function that is smooth near `p`. -/
def germVector {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X} {u : X → Fin b → ℝ}
    (hu : SmoothNear u p) : Fin b → SmoothGerm p :=
  fun a ↦ germAt (SmoothNear.pi_iff.mp hu a)

/-- On a neighborhood of `p` the module is generated by finitely many smooth sections, the columns
of a matrix of smooth functions. -/
def SectionModule.LocallyFinitelyGenerated (F : SectionModule E c b) (p : E × Coord c) : Prop :=
  ∃ (U : Opens (E × Coord c)) (m : ℕ) (G : Matrix (Fin b) (Fin m) (smoothOn U)), p ∈ U ∧
    ∀ q : U, F q = LinearMap.range (G.map (germOn q)).mulVecLin

/-- The stalk at `p` is stable under the Euler operator of the weights `v`. -/
def SectionModule.StableAt (v : Fin b → ℤ) (F : SectionModule E c b) (p : E × Coord c) : Prop :=
  ∀ (u : E × Coord c → Fin b → ℝ) (hu : SmoothNear u p),
    germVector hu ∈ F p → germVector (smoothNear_weightedEuler v hu) ∈ F p

/-- If the matrix `N` is a multiple `M S` of `M` near a point, then its image over the germs at this
point is contained in the image of `M`. -/
private theorem weighted_range_le {X l m n : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype l] [Fintype m] [Fintype n] {q : X} {M : X → Matrix l m ℝ} {N : X → Matrix l n ℝ}
    {S : X → Matrix m n ℝ} (hM : SmoothMatrix M q) (hN : SmoothMatrix N q) (hS : SmoothMatrix S q)
    (eq : ∀ᶠ x in 𝓝 q, M x * S x = N x) :
    LinearMap.range (germMatrix hN).mulVecLin ≤ LinearMap.range (germMatrix hM).mulVecLin := by
  rintro _ ⟨z, rfl⟩
  obtain ⟨f, sf, rfl⟩ := exists_representative z
  have sg := SmoothNear.pi_iff.mp (hN.mulVec sf)
  refine ⟨_, ((germMatrix_mulVec hM (SmoothNear.pi_iff.mp (hS.mulVec sf)) sg).mpr ?_).trans
    ((germMatrix_mulVec hN _ sg).mpr (.of_forall fun _ ↦ rfl)).symm⟩
  filter_upwards [eq] with x hx
  rw [Matrix.mulVec_mulVec, hx]

/-- **Homogenization of modules with weights** (Lemma 5.1). Let the frame of a free smooth bundle of
rank `b` on the tube have the integral weights `v`, and let `D` be the corresponding Euler operator.
Let `F` be a module of sections that is finitely generated near a point `(s₀, 0)` of the zero
section, and whose stalk at this point is stable under `D`. Then on a product neighborhood of this
point `F` is generated by the columns `Yᵢ` of a matrix of polynomials in the normal variables with
smooth coefficients:

* the entry of `Yᵢ` in the frame slot `a` is homogeneous of degree `wᵢ - vₐ`, and zero if this
  number is negative;
* `D Yᵢ = wᵢ Yᵢ` with an integer `wᵢ`;
* if `Yᵢ` is not zero, then `wᵢ` is at least the minimum of the weights `vₐ`. -/
theorem weighted_euler_homogenization [FiniteDimensional ℝ E] (v : Fin b → ℤ)
    {F : SectionModule E c b} {s₀ : E}
    (fg : SectionModule.LocallyFinitelyGenerated F (s₀, 0))
    (stable : SectionModule.StableAt v F (s₀, 0)) :
    ∃ (V : Opens E) (ε : ℝ) (n : ℕ) (w : Fin n → ℤ) (Y : Matrix (Fin b) (Fin n) (Poly V c)),
      s₀ ∈ V ∧ 0 < ε ∧ Homogeneous v w Y ∧
        (∀ (i : Fin n) (x : E × Coord c), x.1 ∈ V →
          weightedEuler v (fun z a ↦ value (Y a i) z) x = (w i : ℝ) • fun a ↦ value (Y a i) x) ∧
        (∀ i, (∃ a, Y a i ≠ 0) → ∃ a, v a ≤ w i) ∧
        ∀ (s : V), ∀ y ∈ Metric.ball (0 : Coord c) ε, F ((s : E), y) = imageAt Y s y := by
  obtain ⟨U, m, G, hp, gen⟩ := fg
  have range (q : E × Coord c) (h : q ∈ U) :
      F q = LinearMap.range (germMatrix (smoothMatrix_extendMatrix G h)).mulVecLin := gen ⟨q, h⟩
  have sG := smoothMatrix_extendMatrix G hp
  -- The operator maps the columns of `G` to combinations of these columns.
  obtain ⟨C, sC, eC⟩ := exists_smooth_factor (p := (s₀, (0 : Coord c))) (N := extendMatrix G)
    (C := fun x ↦ Matrix.of fun a j ↦ weightedEuler v (fun z a ↦ extendMatrix G z a j) x a)
    fun j ↦ by
      have su : SmoothNear (fun x a ↦ extendMatrix G x a j) (s₀, (0 : Coord c)) :=
        SmoothNear.pi_iff.mpr fun a ↦ sG a j
      have mem : germVector su ∈ F (s₀, 0) := by
        rw [range _ hp]
        refine ⟨Pi.single j 1, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
        rfl
      have image := stable _ su mem
      rw [range _ hp] at image
      obtain ⟨z, hz⟩ := image
      obtain ⟨f, sf, rfl⟩ := exists_representative z
      exact ⟨f, sf, (germMatrix_mulVec sG _ _).mp hz⟩
  obtain ⟨V₁, n, w, Y, S, T, hs₁, hY, sS, sT, eS, eT⟩ := exists_homogeneous_matrix v sG sC <| by
    filter_upwards [eC] with x hx j
    rw [hx]
    rfl
  have near : ∀ᶠ q in 𝓝 (s₀, (0 : Coord c)), ∃ h : q.1 ∈ V₁, F q = imageAt Y ⟨q.1, h⟩ q.2 := by
    filter_upwards [U.isOpen.mem_nhds hp, (isOpen_tube V₁ c).mem_nhds hs₁,
      sS.eventually, sT.eventually, eS.eventually_nhds,
      eT.eventually_nhds] with q hU hV sS sT eS eT
    have sG := smoothMatrix_extendMatrix G hU
    have sY := smoothMatrix_valueMatrix Y ⟨q.1, hV⟩ q.2
    exact ⟨hV, (range q hU).trans
      (le_antisymm (weighted_range_le sY sG sT eT) (weighted_range_le sG sY sS eS))⟩
  obtain ⟨A, hA, B, hB, sub⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨V, hV, op, hs⟩ := mem_nhds_iff.mp hA
  obtain ⟨ε, pos, hε⟩ := Metric.mem_nhds_iff.mp hB
  have le : (⟨V, op⟩ : Opens E) ≤ V₁ := fun s hs ↦
    (sub (Set.mk_mem_prod (hV hs) (mem_of_mem_nhds hB))).1
  refine ⟨⟨V, op⟩, ε, n, w, Y.map (shrink le), hs, pos, hY.shrink le,
    fun i x hx ↦ weightedEuler_column (hY.shrink le) i hx, fun i ⟨a, ne⟩ ↦ ⟨a, ?_⟩,
    fun s y hy ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_coeff_ne_zero ne
    have degree := hY.shrink le a i k hk
    lia
  · obtain ⟨h, eq⟩ := sub (Set.mk_mem_prod (hV s.2) (hε hy))
    rw [eq, imageAt, imageAt, map_toGerm_shrink]

end Resolution
