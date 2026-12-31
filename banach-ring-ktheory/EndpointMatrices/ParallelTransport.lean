module

public import EndpointMatrices.SmoothInterval
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.RingTheory.Derivation.Basic

/-!
# The differential equation `G' = [P', P] G` of an idempotent matrix

Let `P` be an idempotent matrix over `C^∞_ext([a, b]; ℂ)`. The paper proves the first part of
Lemma 5.1 with the solution `G` of the linear differential equation `G' = [P', P] G`, `G(x₀) = 1`.
`exists_parallelTransport` shows that there is a solution with entries in the same ring which is
invertible and for which `G⁻¹ P G` is the constant matrix `P(x₀)`. The other files do not use this
result: `EndpointMatrices.Idempotent` proves Lemma 5.1 without differential equations.

The theorem of Picard and Lindelöf in Mathlib gives solutions on short intervals. If the right-hand
side is continuous in time and Lipschitz continuous in the state, on the whole space and with one
constant for all times, then the length of these intervals depends only on this constant. A compact
interval is therefore halved until its parts are short enough, and the solutions on the parts are
joined (`exists_isIntegralCurveOn`).
-/

@[expose] public section

open Set
open scoped ContDiff

namespace EndpointMatrices

section GlobalSolution

open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {c d e : ℝ} {K : ℝ≥0}

/-- Two solutions on adjacent intervals which have the same value at the common endpoint form a
solution on the union of the intervals. -/
theorem exists_isIntegralCurveOn_union {x y : ℝ → E} (hce : c ≤ e) (hed : e ≤ d)
    (hx : IsIntegralCurveOn x f (Icc c e)) (hy : IsIntegralCurveOn y f (Icc e d))
    (hxy : x e = y e) :
    ∃ z : ℝ → E, EqOn z x (Icc c e) ∧ EqOn z y (Icc e d) ∧ IsIntegralCurveOn z f (Icc c d) := by
  classical
  have h₁ : EqOn ((Iic e).piecewise x y) x (Icc c e) :=
    (piecewise_eqOn _ _ _).mono Icc_subset_Iic_self
  have h₂ : EqOn ((Iic e).piecewise x y) y (Icc e d) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · exact (h₁ (right_mem_Icc.2 hce)).trans hxy
    · exact piecewise_eq_of_notMem _ _ _ h.not_ge
  refine ⟨_, h₁, h₂, fun t _ ↦ ?_⟩
  rw [← Icc_union_Icc_eq_Icc hce hed]
  refine HasDerivWithinAt.union ?_ ?_
  · by_cases h : t ∈ Icc c e
    · rw [h₁ h]
      exact (hx t h).congr h₁ (h₁ h)
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
  · by_cases h : t ∈ Icc e d
    · rw [h₂ h]
      exact (hy t h).congr h₂ (h₂ h)
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])

variable [CompleteSpace E]

/-- Let `f` be continuous in time and, on the whole space, Lipschitz continuous in the state with
the constant `K` for all times. Then the differential equation `x' = f(t, x)` has solutions with
arbitrary initial values on every interval `[c, d]` with `2 K (d - c) ≤ 1`. -/
theorem exists_isIntegralCurveOn_of_mul_le (hf : ∀ t ∈ Icc c d, LipschitzWith K (f t))
    (hc : ∀ x, ContinuousOn (f · x) (Icc c d)) (hK : 2 * K * (d - c) ≤ 1) (t₀ : Icc c d) (x₀ : E) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ IsIntegralCurveOn x f (Icc c d) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc x₀)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB t₀ t₀.2)
  have hcd : 0 ≤ d - c := sub_nonneg.2 (t₀.2.1.trans t₀.2.2)
  lift B to ℝ≥0 using hB₀
  have hP : IsPicardLindelof f t₀ x₀ ⟨2 * B * (d - c), by positivity⟩ 0 (2 * B) K := by
    refine ⟨fun t ht ↦ (hf t ht).lipschitzOnWith, fun x _ ↦ hc x, fun t ht x hx ↦ ?_, ?_⟩
    · have h₁ : ‖f t x - f t x₀‖ ≤ K * (2 * B * (d - c)) :=
        ((hf t ht).norm_sub_le x x₀).trans
          (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) K.2)
      have h₂ : K * (2 * B * (d - c)) ≤ (B : ℝ) := by
        calc K * (2 * B * (d - c)) = 2 * K * (d - c) * B := by ring
          _ ≤ B := mul_le_of_le_one_left B.2 hK
      have h₃ := norm_le_norm_sub_add (f t x) (f t x₀)
      have h₄ := hB t ht
      push_cast
      linarith
    · have h₁ : max (d - t₀) (t₀ - c) ≤ d - c :=
        max_le (by linarith [t₀.2.1]) (by linarith [t₀.2.2])
      push_cast
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  exact hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Let `f` be continuous in time and, on the whole space, Lipschitz continuous in the state with
the constant `K` for all times. Then the differential equation `x' = f(t, x)` has solutions with
arbitrary initial values on every compact interval. -/
theorem exists_isIntegralCurveOn (hf : ∀ t ∈ Icc c d, LipschitzWith K (f t))
    (hc : ∀ x, ContinuousOn (f · x) (Icc c d)) (t₀ : Icc c d) (x₀ : E) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ IsIntegralCurveOn x f (Icc c d) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * K * (d - c)) one_lt_two
  induction k generalizing c d x₀ with
  | zero => exact exists_isIntegralCurveOn_of_mul_le hf hc (by simpa using hk.le) t₀ x₀
  | succ k ih =>
    obtain ⟨e, he⟩ : ∃ e, e = (c + d) / 2 := ⟨_, rfl⟩
    have hcd : c ≤ d := t₀.2.1.trans t₀.2.2
    have hce : c ≤ e := by linarith
    have hed : e ≤ d := by linarith
    obtain ⟨hk₁, hk₂⟩ : 2 * K * (e - c) < 2 ^ k ∧ 2 * K * (d - e) < 2 ^ k := by
      rw [pow_succ] at hk
      rw [he]
      constructor <;> linarith
    have h₁ : Icc c e ⊆ Icc c d := Icc_subset_Icc_right hed
    have h₂ : Icc e d ⊆ Icc c d := Icc_subset_Icc_left hce
    replace h₁ := fun t₀ x₀ ↦ ih (fun t ht ↦ hf t (h₁ ht)) (fun x ↦ (hc x).mono h₁) t₀ x₀ hk₁
    replace h₂ := fun t₀ x₀ ↦ ih (fun t ht ↦ hf t (h₂ ht)) (fun x ↦ (hc x).mono h₂) t₀ x₀ hk₂
    rcases le_total t₀.1 e with h | h
    · obtain ⟨x, hx₀, hx⟩ := h₁ ⟨t₀, t₀.2.1, h⟩ x₀
      obtain ⟨y, hy₀, hy⟩ := h₂ ⟨e, left_mem_Icc.2 hed⟩ (x e)
      obtain ⟨z, hzx, -, hz⟩ := exists_isIntegralCurveOn_union hce hed hx hy hy₀.symm
      exact ⟨z, (hzx ⟨t₀.2.1, h⟩).trans hx₀, hz⟩
    · obtain ⟨y, hy₀, hy⟩ := h₂ ⟨t₀, h, t₀.2.2⟩ x₀
      obtain ⟨x, hx₀, hx⟩ := h₁ ⟨e, right_mem_Icc.2 hce⟩ (y e)
      obtain ⟨z, -, hzy, hz⟩ := exists_isIntegralCurveOn_union hce hed hx hy hx₀
      exact ⟨z, (hzy ⟨h, t₀.2.2⟩).trans hy₀, hz⟩

end GlobalSolution

section LinearSystem

variable {m : Type*} [Fintype m] {A : ℝ → Matrix m m ℂ} {c d : ℝ}

open scoped Matrix.Norms.Operator in
/-- A linear system `v' = A v` with smooth coefficients has solutions with arbitrary initial values
on every compact interval, and they are smooth. -/
theorem exists_isIntegralCurveOn_mulVec (hA : ∀ i j, ContDiff ℝ ∞ fun t ↦ A t i j)
    (t₀ : Icc c d) (v₀ : m → ℂ) :
    ∃ v : ℝ → m → ℂ, v t₀ = v₀ ∧ ContDiffOn ℝ ∞ v (Icc c d) ∧
      IsIntegralCurveOn v (fun t ↦ (A t).mulVec) (Icc c d) := by
  have hAc : Continuous A := continuous_matrix fun i j ↦ (hA i j).continuous
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hAc.continuousOn (s := Icc c d))
  have hLip : ∀ t ∈ Icc c d, LipschitzWith K.toNNReal (A t).mulVec := by
    refine fun t ht ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← Matrix.mulVec_sub]
    exact (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right ((hK t ht).trans K.le_coe_toNNReal) (norm_nonneg _))
  obtain ⟨v, hv₀, hv⟩ := exists_isIntegralCurveOn hLip
    (fun x ↦ (hAc.matrix_mulVec continuous_const).continuousOn) t₀ v₀
  refine ⟨v, hv₀, ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤) (u := univ) ?_ hv
    (mapsTo_univ _ _), hv⟩
  refine ContDiff.contDiffOn (contDiff_pi.2 fun i ↦ ContDiff.sum fun j _ ↦ ?_)
  have h : ContDiff ℝ ∞ fun p : ℝ × (m → ℂ) ↦ p.2 j := by fun_prop
  exact ((hA i j).comp contDiff_fst).mul h

end LinearSystem

variable {a b : ℝ} {n : ℕ}

/-- The derivative of an extendible smooth function on `[a, b]`; at the endpoints it is
one-sided. -/
noncomputable def smoothExt.deriv (h : a < b) (f : smoothExt a b) : smoothExt a b :=
  ⟨fun x ↦ derivWithin (IccExtend h.le f.1) (Icc a b) x, by
    obtain ⟨g, hg, hgf⟩ := smoothExt.exists_contDiff_eqOn f
    refine ⟨univ, isOpen_univ, subset_univ _, _root_.deriv g,
      (contDiff_infty_iff_deriv.1 hg).2.contDiffOn, fun x ↦ ?_⟩
    rw [← (hg.differentiable (by simp) x).derivWithin (uniqueDiffOn_Icc h x x.2)]
    exact derivWithin_congr (smoothExt.eqOn_IccExtend h.le hgf).symm
      ((hgf x).trans (IccExtend_val h.le f.1 x).symm)⟩

theorem smoothExt.hasDerivWithinAt (h : a < b) (f : smoothExt a b) (x : Icc a b) :
    HasDerivWithinAt (IccExtend h.le f.1) ((smoothExt.deriv h f).1 x) (Icc a b) x := by
  obtain ⟨g, hg, hgf⟩ := smoothExt.exists_contDiff_eqOn f
  have h₁ : HasDerivWithinAt g (_root_.deriv g x) (Icc a b) x :=
    (hg.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt
  exact (h₁.congr_of_mem (smoothExt.eqOn_IccExtend h.le hgf)
    x.2).differentiableWithinAt.hasDerivWithinAt

/-- The derivative of `f` can be computed with every function which extends `f`, as its derivative
within `[a, b]`. -/
theorem smoothExt.deriv_eq_of_hasDerivWithinAt (h : a < b) {f : smoothExt a b} {g : ℝ → ℂ} {g' : ℂ}
    {x : Icc a b} (hg : HasDerivWithinAt g g' (Icc a b) x) (hgf : ∀ y : Icc a b, g y = f.1 y) :
    (smoothExt.deriv h f).1 x = g' :=
  (hg.congr_of_mem (smoothExt.eqOn_IccExtend h.le hgf) x.2).derivWithin (uniqueDiffOn_Icc h x x.2)

/-- The derivative is a derivation of the ring `C^∞_ext([a, b]; ℂ)`. -/
noncomputable def smoothExt.derivation (h : a < b) :
    Derivation ℂ (smoothExt a b) (smoothExt a b) :=
  Derivation.mk'
    { toFun := smoothExt.deriv h
      map_add' := fun f g ↦ smoothExt.ext_eval fun x ↦ smoothExt.deriv_eq_of_hasDerivWithinAt h
        ((smoothExt.hasDerivWithinAt h f x).add (smoothExt.hasDerivWithinAt h g x)) fun y ↦ by
          simp
      map_smul' := fun z f ↦ smoothExt.ext_eval fun x ↦ smoothExt.deriv_eq_of_hasDerivWithinAt h
        ((smoothExt.hasDerivWithinAt h f x).const_smul z) fun y ↦ by simp }
    fun f g ↦ smoothExt.ext_eval fun x ↦ (smoothExt.deriv_eq_of_hasDerivWithinAt h
      ((smoothExt.hasDerivWithinAt h f x).mul (smoothExt.hasDerivWithinAt h g x)) fun y ↦ by
        simp).trans (by simp [mul_comm, add_comm])

/-- A function with derivative `0` is constant. -/
theorem smoothExt.eq_algebraMap_of_deriv_eq_zero (h : a < b) (x₀ : Icc a b) {f : smoothExt a b}
    (hf : smoothExt.deriv h f = 0) :
    f = algebraMap ℂ (smoothExt a b) (smoothExt.eval x₀ f) := by
  have hc (x : Icc a b) : f.1 x = f.1 ⟨a, left_mem_Icc.2 h.le⟩ := by
    have := constant_of_derivWithin_zero (f := IccExtend h.le f.1)
      (fun x hx ↦ (smoothExt.hasDerivWithinAt h f ⟨x, hx⟩).differentiableWithinAt)
      (fun x hx ↦ congrFun (congrArg Subtype.val hf) ⟨x, Ico_subset_Icc_self hx⟩) x x.2
    rwa [IccExtend_val, IccExtend_left] at this
  exact smoothExt.ext_eval fun x ↦ (hc x).trans (hc x₀).symm

section Matrix

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] {l m n : Type*} [Fintype m]

/-- The Leibniz rule for matrices. -/
theorem map_derivation_mul (D : Derivation R S S) (M : Matrix l m S) (N : Matrix m n S) :
    (M * N).map D = M.map D * N + M * N.map D := by
  ext i j
  simp [Matrix.mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]

end Matrix

/-- A matrix with derivative `0` is constant. -/
theorem eq_map_algebraMap_of_map_deriv_eq_zero (h : a < b) (x₀ : Icc a b)
    {M : Matrix (Fin n) (Fin n) (smoothExt a b)} (hM : M.map (smoothExt.deriv h) = 0) :
    M = (M.map (smoothExt.eval x₀)).map (algebraMap ℂ (smoothExt a b)) := by
  ext1 i j
  exact smoothExt.eq_algebraMap_of_deriv_eq_zero h x₀ (congrFun (congrFun hM i) j)

/-- A linear system `G' = H G` with coefficients in `C^∞_ext([a, b]; ℂ)` has a solution over the
same ring with `G(x₀) = 1`. -/
theorem exists_map_deriv_eq_mul (h : a < b) (x₀ : Icc a b)
    (H : Matrix (Fin n) (Fin n) (smoothExt a b)) :
    ∃ G : Matrix (Fin n) (Fin n) (smoothExt a b),
      G.map (smoothExt.deriv h) = H * G ∧ G.map (smoothExt.eval x₀) = 1 := by
  choose A hA hAH using fun i j ↦ smoothExt.exists_contDiff_eqOn (H i j)
  have hI : Icc a b ⊆ Ioo (a - 1) (b + 1) := Icc_subset_Ioo (by linarith) (by linarith)
  have hI' : Icc a b ⊆ Icc (a - 1) (b + 1) := hI.trans Ioo_subset_Icc_self
  choose v hv₀ hvs hv using fun k ↦ exists_isIntegralCurveOn_mulVec
    (A := fun t ↦ .of fun i j ↦ A i j t) hA ⟨x₀, hI' x₀.2⟩ (Pi.single k 1)
  refine ⟨.of fun i k ↦ ⟨fun x ↦ v k x i, Ioo (a - 1) (b + 1), isOpen_Ioo, hI, fun t ↦ v k t i,
    contDiffOn_pi.1 ((hvs k).mono Ioo_subset_Icc_self) i, fun _ ↦ rfl⟩, ?_, ?_⟩
  · ext1 i k
    refine smoothExt.ext_eval fun x ↦ (smoothExt.deriv_eq_of_hasDerivWithinAt h
      (hasDerivWithinAt_pi.1 ((hv k x (hI' x.2)).mono hI') i) fun _ ↦ rfl).trans ?_
    rw [Matrix.mul_apply, map_sum]
    exact Fintype.sum_congr _ _ fun j ↦ congrArg (· * v k x j) (hAH i j x)
  · ext i k
    exact (congrFun (hv₀ k) i).trans ((Pi.single_apply ..).trans (Matrix.one_apply ..).symm)

/-- An idempotent `p` and an element `q` with the property `q p + p q = q` of a derivative of `p`
satisfy `[[q, p], p] = q`. -/
theorem commutator_commutator_eq {R : Type*} [Ring R] {p q : R} (hp : IsIdempotentElem p)
    (hq : q * p + p * q = q) : (q * p - p * q) * p - p * (q * p - p * q) = q := by
  have h₁ : p * q * p = 0 := by
    have h₂ : p * q * p + p * q * p = p * q * p := by
      calc p * q * p + p * q * p = p * (q * p + p * q) * p := by
            rw [mul_add, add_mul, mul_assoc p (q * p), mul_assoc q, hp.eq, ← mul_assoc p p, hp.eq,
              mul_assoc]
        _ = p * q * p := by rw [hq]
    exact add_eq_left.1 h₂
  calc (q * p - p * q) * p - p * (q * p - p * q)
      = q * (p * p) + p * p * q - (p * q * p + p * q * p) := by noncomm_ring
    _ = q := by rw [hp.eq, hq, h₁, add_zero, sub_zero]

/-- If `p` and its derivative `q` are as in `commutator_commutator_eq` and `v`, `g` have the
derivatives `-v [q, p]` and `[q, p] g`, then the Leibniz rule gives the derivative `0` for
`v p g`. -/
theorem conjugate_derivative_eq_zero {R : Type*} [Ring R] {p q v g : R} (hp : IsIdempotentElem p)
    (hq : q * p + p * q = q) :
    (-(v * (q * p - p * q)) * p + v * q) * g + v * p * ((q * p - p * q) * g) = 0 := by
  calc (-(v * (q * p - p * q)) * p + v * q) * g + v * p * ((q * p - p * q) * g)
      = v * (q - ((q * p - p * q) * p - p * (q * p - p * q))) * g := by noncomm_ring
    _ = 0 := by rw [commutator_commutator_eq hp hq, sub_self, mul_zero, zero_mul]

/-- The differential equation in the paper's proof of Lemma 5.1. For an idempotent matrix `P` over
`C^∞_ext([a, b]; ℂ)` and a point `x₀`, the equation `G' = [P', P] G` with `G(x₀) = 1` has an
invertible solution over the same ring, and `G⁻¹ P G` is the constant matrix `P(x₀)`. -/
theorem exists_parallelTransport (h : a < b) (x₀ : Icc a b)
    {P : Matrix (Fin n) (Fin n) (smoothExt a b)} (hP : IsIdempotentElem P) :
    ∃ G : GL (Fin n) (smoothExt a b),
      G.1.map (smoothExt.deriv h) =
          (P.map (smoothExt.deriv h) * P - P * P.map (smoothExt.deriv h)) * G.1 ∧
        G.1.map (smoothExt.eval x₀) = 1 ∧
        (G⁻¹).1 * P * G.1 =
          (P.map (smoothExt.eval x₀)).map (algebraMap ℂ (smoothExt a b)) := by
  have hmul (M N : Matrix (Fin n) (Fin n) (smoothExt a b)) : (M * N).map (smoothExt.deriv h) =
      M.map (smoothExt.deriv h) * N + M * N.map (smoothExt.deriv h) :=
    map_derivation_mul (smoothExt.derivation h) M N
  set Q := P.map (smoothExt.deriv h) with hQ
  have hPQ : Q * P + P * Q = Q := by rw [hQ, ← hmul, hP.eq]
  obtain ⟨G, hG, hG₀⟩ := exists_map_deriv_eq_mul h x₀ (Q * P - P * Q)
  obtain ⟨W, hW, hW₀⟩ := exists_map_deriv_eq_mul h x₀ (-(Q * P - P * Q).transpose)
  have hV : W.transpose.map (smoothExt.deriv h) = -(W.transpose * (Q * P - P * Q)) := by
    rw [Matrix.transpose_map, hW, Matrix.transpose_mul, Matrix.transpose_neg,
      Matrix.transpose_transpose, Matrix.mul_neg]
  have hV₀ : W.transpose.map (smoothExt.eval x₀) = 1 := by
    rw [Matrix.transpose_map, hW₀, Matrix.transpose_one]
  have hVG : W.transpose * G = 1 := by
    refine (eq_map_algebraMap_of_map_deriv_eq_zero h x₀ ?_).trans ?_
    · rw [hmul, hV, hG, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
    · rw [Matrix.map_mul, hV₀, hG₀, one_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have hVPG : W.transpose * P * G =
      (P.map (smoothExt.eval x₀)).map (algebraMap ℂ (smoothExt a b)) := by
    refine (eq_map_algebraMap_of_map_deriv_eq_zero h x₀ ?_).trans ?_
    · rw [hmul, hmul, hV, hG]
      exact conjugate_derivative_eq_zero hP hPQ
    · congr 1
      rw [Matrix.map_mul, Matrix.map_mul, hV₀, hG₀, one_mul, mul_one]
  exact ⟨⟨G, W.transpose, mul_eq_one_comm.1 hVG, hVG⟩, hG, hG₀, hVPG⟩

end EndpointMatrices
