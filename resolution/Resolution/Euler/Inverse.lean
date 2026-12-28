module

public import Resolution.Euler.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Homogeneous components as combinations of the generators

If `G = ∑ⱼ (1 + qⱼ) Yⱼ` with `[E, Yⱼ] = j Yⱼ`, `[E, G] = C G` and `qⱼ` zero at the given point, then
repeated brackets with `E` give a square system for the `Yⱼ`. At the given point its matrix is a
Vandermonde matrix, so the system can be solved near this point.
-/

@[expose] public section

noncomputable section

open Filter Topology VectorField
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c m n : ℕ}

/-- Combining a family of vectors with the rows of `N` and then with those of `M` combines it with
the rows of `M * N`. -/
private theorem sum_smul_sum_smul {l ι κ V : Type} [Fintype ι] [Fintype κ] [AddCommGroup V]
    [Module ℝ V] (M : Matrix l ι ℝ) (N : Matrix ι κ ℝ) (v : κ → V) (a : l) :
    ∑ i, M a i • ∑ j, N i j • v j = ∑ j, (M * N) a j • v j := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

/-- The derivative along the Euler field of a function smooth near a point is smooth near it. -/
private theorem smoothNear_fderiv_euler {f : E × Coord c → ℝ} {p : E × Coord c}
    (hf : SmoothNear f p) : SmoothNear (fun x ↦ fderiv ℝ f x (euler x)) p := by
  filter_upwards [hf] with x hx
  have se : ContDiff ℝ ∞ (euler : E × Coord c → E × Coord c) := contDiff_const.prodMk contDiff_snd
  exact (hx.fderiv_right (m := ∞) (by simp)).clm_apply se.contDiffAt

/-- The rule `lieBracket_euler_sum` for combinations indexed by any finite type. -/
private theorem lieBracket_euler_fintype_sum {ι : Type} [Fintype ι] {f : ι → E × Coord c → ℝ}
    {Z : ι → E × Coord c → E × Coord c} {x : E × Coord c}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) (hZ : ∀ i, DifferentiableAt ℝ (Z i) x) :
    lieBracket ℝ euler (fun z ↦ ∑ i, f i z • Z i z) x =
      ∑ i, (fderiv ℝ (f i) x (euler x) • Z i x + f i x • lieBracket ℝ euler (Z i) x) := by
  let e := (Fintype.equivFin ι).symm
  have sum := lieBracket_euler_sum (fun i ↦ hf (e i)) (fun i ↦ hZ (e i))
  rw [← e.sum_comp, ← sum]
  exact congrArg (lieBracket ℝ euler · x) (funext fun z ↦ (e.sum_comp _).symm)

/-- Let the bracket with the Euler field act on the fields `Zᵢ` by a matrix `D`. Near a point of the
zero section it maps the combinations of the `Zᵢ` with a coefficient matrix `M` to combinations of
the `Zᵢ`, whose coefficient matrix at the point itself is `M * D`. -/
private theorem exists_lieBracket_euler {l ι : Type} [Fintype ι] {s₀ : E}
    {Z : ι → E × Coord c → E × Coord c} {D : E × Coord c → Matrix ι ι ℝ}
    {M : E × Coord c → Matrix l ι ℝ} (hZ : ∀ i, SmoothNear (Z i) (s₀, 0))
    (hD : SmoothMatrix D (s₀, 0)) (hM : SmoothMatrix M (s₀, 0))
    (act : ∀ i, lieBracket ℝ euler (Z i) =ᶠ[𝓝 (s₀, 0)] fun x ↦ ∑ j, D x i j • Z j x) :
    ∃ N : E × Coord c → Matrix l ι ℝ, SmoothMatrix N (s₀, 0) ∧
      N (s₀, 0) = M (s₀, 0) * D (s₀, 0) ∧
        ∀ a, lieBracket ℝ euler (fun x ↦ ∑ i, M x a i • Z i x) =ᶠ[𝓝 (s₀, 0)]
          fun x ↦ ∑ i, N x a i • Z i x := by
  refine ⟨fun x ↦ Matrix.of (fun a i ↦ fderiv ℝ (fun z ↦ M z a i) x (euler x)) + M x * D x,
    SmoothMatrix.add (fun a i ↦ smoothNear_fderiv_euler (hM a i)) (hM.mul hD), ?_, fun a ↦ ?_⟩
  · ext a i
    simp [euler_zero]
  · filter_upwards [eventually_all.mpr (hM a), eventually_all.mpr hZ, eventually_all.mpr act]
      with x h₁ h₂ h₃
    rw [lieBracket_euler_fintype_sum (fun i ↦ (h₁ i).differentiableAt (by simp))
      fun i ↦ (h₂ i).differentiableAt (by simp)]
    simp only [h₃, Finset.sum_add_distrib, Matrix.add_apply, Matrix.of_apply, add_smul,
      sum_smul_sum_smul]

/-- Let the bracket with the Euler field act on the fields `Zᵢ` and `Gⱼ` by matrices `D` and `C`,
and let combinations of the `Zᵢ` and of the `Gⱼ` with coefficient matrices `M` and `B` agree near a
point of the zero section. Taking the bracket `k` times gives such an identity whose coefficient
matrix for the `Zᵢ` at the point itself is `M * D ^ k`. -/
private theorem exists_iterate_lieBracket_euler {l ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {s₀ : E} {Z : ι → E × Coord c → E × Coord c} {G : κ → E × Coord c → E × Coord c}
    {D : E × Coord c → Matrix ι ι ℝ} {C : E × Coord c → Matrix κ κ ℝ}
    {M : E × Coord c → Matrix l ι ℝ} {B : E × Coord c → Matrix l κ ℝ}
    (hZ : ∀ i, SmoothNear (Z i) (s₀, 0)) (hG : ∀ b, SmoothNear (G b) (s₀, 0))
    (hD : SmoothMatrix D (s₀, 0)) (hC : SmoothMatrix C (s₀, 0))
    (hM : SmoothMatrix M (s₀, 0)) (hB : SmoothMatrix B (s₀, 0))
    (actZ : ∀ i, lieBracket ℝ euler (Z i) =ᶠ[𝓝 (s₀, 0)] fun x ↦ ∑ j, D x i j • Z j x)
    (actG : ∀ a, lieBracket ℝ euler (G a) =ᶠ[𝓝 (s₀, 0)] fun x ↦ ∑ b, C x a b • G b x)
    (eq : ∀ a, (fun x ↦ ∑ i, M x a i • Z i x) =ᶠ[𝓝 (s₀, 0)] fun x ↦ ∑ b, B x a b • G b x)
    (k : ℕ) :
    ∃ (N : E × Coord c → Matrix l ι ℝ) (A : E × Coord c → Matrix l κ ℝ),
      SmoothMatrix N (s₀, 0) ∧ SmoothMatrix A (s₀, 0) ∧
        N (s₀, 0) = M (s₀, 0) * D (s₀, 0) ^ k ∧
          ∀ a, (fun x ↦ ∑ i, N x a i • Z i x) =ᶠ[𝓝 (s₀, 0)] fun x ↦ ∑ b, A x a b • G b x := by
  induction k with
  | zero => exact ⟨M, B, hM, hB, by simp, eq⟩
  | succ k ih =>
    obtain ⟨N, A, hN, hA, at_point, same⟩ := ih
    obtain ⟨N', hN', at_point', left⟩ := exists_lieBracket_euler hZ hD hN actZ
    obtain ⟨A', hA', -, right⟩ := exists_lieBracket_euler hG hC hA actG
    refine ⟨N', A', hN', hA', ?_, fun a ↦ ?_⟩
    · rw [at_point', at_point, pow_succ, Matrix.mul_assoc]
    · exact (left a).symm.trans (((EventuallyEq.refl _ _).lieBracket_vectorField (same a)).trans
        (right a))

/-- A square system of linear equations with smooth coefficients whose matrix is invertible at a
point can be solved near this point by smooth coefficients. -/
private theorem exists_solution {X ι κ V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [AddCommGroup V] [Module ℝ V] {p : X}
    {Q : X → Matrix ι ι ℝ} {A : X → Matrix ι κ ℝ} {Z : ι → X → V} {G : κ → X → V}
    (hQ : SmoothMatrix Q p) (hA : SmoothMatrix A p) (det : (Q p).det ≠ 0)
    (eq : ∀ k, (fun x ↦ ∑ i, Q x k i • Z i x) =ᶠ[𝓝 p] fun x ↦ ∑ b, A x k b • G b x) (i : ι) :
    ∃ r : κ → X → ℝ, (∀ b, SmoothNear (r b) p) ∧ Z i =ᶠ[𝓝 p] fun x ↦ ∑ b, r b x • G b x := by
  refine ⟨fun b x ↦ ((Q x).det⁻¹ • ((Q x).adjugate * A x)) i b,
    fun b ↦ SmoothMatrix.smul (hQ.det.inv det) (hQ.adjugate.mul hA) i b, ?_⟩
  filter_upwards [hQ.det.continuousAt.eventually_ne det, eventually_all.mpr eq] with x ne h
  calc
    Z i x = (Q x).det⁻¹ • ∑ j, ((Q x).adjugate * Q x) i j • Z j x := by
      rw [Matrix.adjugate_mul]
      simp [Matrix.one_apply, smul_smul, ne]
    _ = (Q x).det⁻¹ • ∑ b, ((Q x).adjugate * A x) i b • G b x := by
      rw [← sum_smul_sum_smul, ← sum_smul_sum_smul]
      simp only [h]
    _ = ∑ b, ((Q x).det⁻¹ • ((Q x).adjugate * A x)) i b • G b x := by
      simp only [Finset.smul_sum, smul_smul, Matrix.smul_apply, smul_eq_mul]

open scoped Kronecker in
/-- The matrix with the entry `δ_ab * j ^ k` at the place `((k, a), (j, b))` is invertible, because
it is the Kronecker product of a transposed Vandermonde matrix and an identity matrix. -/
private theorem det_powers_ne_zero (n m : ℕ) :
    (Matrix.of fun k i : Fin n × Fin m ↦
      (1 : Matrix (Fin m) (Fin m) ℝ) k.2 i.2 * (i.1 : ℝ) ^ (k.1 : ℕ)).det ≠ 0 := by
  have eq : (Matrix.of fun k i : Fin n × Fin m ↦
      (1 : Matrix (Fin m) (Fin m) ℝ) k.2 i.2 * (i.1 : ℝ) ^ (k.1 : ℕ)) =
        (Matrix.vandermonde fun j : Fin n ↦ (j : ℝ))ᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext k i
    simp [Matrix.vandermonde_apply, mul_comm]
  rw [eq, Matrix.det_kronecker, Matrix.det_transpose, Matrix.det_one, one_pow, mul_one]
  refine pow_ne_zero _ (Matrix.det_vandermonde_ne_zero_iff.mpr fun i j h ↦ ?_)
  exact Fin.ext (Nat.cast_injective h)

/-- The homogeneous components of Euler-invariant fields are combinations of these fields near the
zero section. -/
theorem homogeneous_component_mem {G : Fin m → E × Coord c → E × Coord c}
    {C : E × Coord c → Matrix (Fin m) (Fin m) ℝ} {s₀ : E} (hG : ∀ a, ContDiff ℝ ∞ (G a))
    (hC : ∀ a b, ContDiff ℝ ∞ fun x ↦ C x a b)
    (bracket : ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), ∀ a,
      lieBracket ℝ euler (G a) x = ∑ b, C x a b • G b x)
    {Y : Fin n → Fin m → E × Coord c → E × Coord c}
    {q : Fin n → E × Coord c → Matrix (Fin m) (Fin m) ℝ} (hY : ∀ j a, ContDiff ℝ ∞ (Y j a))
    (hom : ∀ (j : Fin n) a, HomogeneousField j (Y j a)) (hq : ∀ j, SmoothMatrix (q j) (s₀, 0))
    (zero : ∀ j, q j (s₀, 0) = 0)
    (split : ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), ∀ a,
      G a x = ∑ j, (Y j a x + ∑ b, q j x a b • Y j b x)) (j : Fin n) (a : Fin m) :
    ∃ r : Fin m → E × Coord c → ℝ, (∀ b, SmoothNear (r b) (s₀, 0)) ∧
      Y j a =ᶠ[𝓝 (s₀, 0)] fun x ↦ ∑ b, r b x • G b x := by
  have actY (i : Fin n × Fin m) : lieBracket ℝ euler (Y i.1 i.2) =ᶠ[𝓝 (s₀, 0)] fun x ↦
      ∑ j, Matrix.diagonal (fun i : Fin n × Fin m ↦ (i.1 : ℝ)) i j • Y j.1 j.2 x := by
    refine .of_forall fun x ↦ ?_
    simp [(hom i.1 i.2).lieBracket_euler ((hY i.1 i.2).differentiable (by simp) x),
      Matrix.diagonal_apply]
  have start (a : Fin m) :
      (fun x ↦ ∑ i, Matrix.of (fun a (i : Fin n × Fin m) ↦ (1 + q i.1 x) a i.2) a i •
        Y i.1 i.2 x) =ᶠ[𝓝 (s₀, 0)] fun x ↦ ∑ b, (1 : Matrix (Fin m) (Fin m) ℝ) a b • G b x := by
    filter_upwards [split] with x hx
    simp [Fintype.sum_prod_type, Matrix.one_apply, add_smul, Finset.sum_add_distrib, hx a]
  choose P B hP hB at_point system using exists_iterate_lieBracket_euler
    (Z := fun i : Fin n × Fin m ↦ Y i.1 i.2)
    (M := fun x ↦ Matrix.of fun a (i : Fin n × Fin m) ↦ (1 + q i.1 x) a i.2)
    (fun i ↦ .of_contDiff (hY i.1 i.2)) (fun b ↦ .of_contDiff (hG b)) (.const _)
    (fun a b ↦ .of_contDiff (hC a b)) (fun a i ↦ (SmoothNear.const _).add (hq i.1 a i.2))
    (.const 1) actY (fun a ↦ bracket.mono fun x hx ↦ hx a) start
  have entries (k i : Fin n × Fin m) : P k.1 (s₀, 0) k.2 i =
      (1 : Matrix (Fin m) (Fin m) ℝ) k.2 i.2 * (i.1 : ℝ) ^ (k.1 : ℕ) := by
    simp [at_point, zero, Matrix.diagonal_pow, Matrix.mul_diagonal]
  have det : (Matrix.of fun k i : Fin n × Fin m ↦ P k.1 (s₀, 0) k.2 i).det ≠ 0 := by
    simpa only [entries] using det_powers_ne_zero n m
  exact exists_solution (Q := fun x ↦ Matrix.of fun k i : Fin n × Fin m ↦ P k.1 x k.2 i)
    (A := fun x ↦ Matrix.of fun (k : Fin n × Fin m) b ↦ B k.1 x k.2 b)
    (Z := fun i : Fin n × Fin m ↦ Y i.1 i.2) (fun k i ↦ hP k.1 k.2 i) (fun k b ↦ hB k.1 k.2 b) det
    (fun k ↦ system k.1 k.2) (j, a)

end Resolution
