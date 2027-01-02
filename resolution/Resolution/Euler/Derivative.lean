module

public import Resolution.Euler.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Derivatives along the Euler field and changes of the generators

Let `E` be the radial Euler field of a tube. In the code this field is called `euler`, and `E` is
the space of the parameters. For a matrix `G` of functions let `E(G)` be the matrix of the
derivatives of its entries along this field (`eulerDerivative`). It vanishes on the zero section
(`eulerDerivative_zero`), and `E(G H) = E(G) H + G E(H)` (`eulerDerivative_mul`).

Let `Y₁, …, Yₖ` be vector fields with `[E, Yᵢ] = ∑ⱼ Mᵢⱼ Yⱼ`. Then the fields `Xᵢ = ∑ⱼ Gᵢⱼ Yⱼ`
satisfy `[E, Xᵢ] = ∑ⱼ (E(G) + G M)ᵢⱼ Yⱼ` (`lieBracket_euler_sum_smul`). If the matrix `G` is
invertible, this is `∑ⱼ Cᵢⱼ Xⱼ` with the coefficient matrix `C = (E(G) + G M) G⁻¹`
(`lieBracket_euler_gauge`).

The derivatives of a function on the rays `t ↦ (s, t y)` at `t = 0` are given by its derivatives in
the normal directions (`smoothNear_slice` and `iteratedDeriv_line`).
-/

@[expose] public section

noncomputable section

open Filter Topology VectorField
open scoped ContDiff Matrix

namespace Resolution

/-! ### Derivatives on the rays -/

section Rays

variable {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The restriction to a normal fibre of a function that is smooth near the zero section. -/
theorem smoothNear_slice {c : ℕ} {f : X × Coord c → F} {s : X} (sf : SmoothNear f (s, 0)) :
    SmoothNear (fun y ↦ f (s, y)) 0 :=
  SmoothNear.comp (q := fun y : Coord c ↦ (s, y)) sf
    (.of_contDiff (contDiff_const.prodMk contDiff_id))

/-- The derivatives at the origin along a line through the origin. -/
theorem iteratedDeriv_line {f : X → F} (sf : SmoothNear f 0) (k : ℕ) (y : X) :
    iteratedDeriv k (fun t : ℝ ↦ f (t • y)) 0 = iteratedFDeriv ℝ k f 0 fun _ ↦ y := by
  obtain ⟨U, op, mem, smooth⟩ := sf.exists_isOpen
  let L : ℝ →L[ℝ] X := ContinuousLinearMap.toSpanSingleton ℝ y
  have op' : IsOpen (L ⁻¹' U) := op.preimage L.continuous
  have mem' : L 0 ∈ U := by rwa [map_zero]
  have chain := L.iteratedFDerivWithin_comp_right smooth op.uniqueDiffOn op'.uniqueDiffOn mem'
    (i := k) (by simp)
  rw [iteratedFDerivWithin_of_isOpen k op' mem', iteratedFDerivWithin_of_isOpen k op mem',
    map_zero] at chain
  have value := congrArg (fun M ↦ M fun _ ↦ (1 : ℝ)) chain
  simpa [L, iteratedDeriv_eq_iteratedFDeriv, Function.comp_def] using value

end Rays

/-! ### Combinations with a matrix of coefficients -/

section Coefficients

variable {l ι κ : Type} [Fintype ι]

/-- Combining a family of vectors with the rows of `N` and then with those of `M` combines it with
the rows of `M * N`. -/
theorem sum_smul_sum_smul {V : Type} [AddCommGroup V] [Module ℝ V] [Fintype κ] (M : Matrix l ι ℝ)
    (N : Matrix ι κ ℝ) (v : κ → V) (a : l) :
    ∑ i, M a i • ∑ j, N i j • v j = ∑ j, (M * N) a j • v j := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

/-- If the matrix `A` is invertible, every vector is recovered from the combinations whose
coefficients are the rows of `A`. -/
theorem eq_sum_inv_smul {V : Type} [AddCommGroup V] [Module ℝ V] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (ne : A.det ≠ 0) (v : ι → V) (i : ι) :
    v i = ∑ j, A⁻¹ i j • ∑ k, A j k • v k := by
  rw [sum_smul_sum_smul, Matrix.nonsing_inv_mul _ ne.isUnit]
  simp [Matrix.one_apply]

end Coefficients

/-! ### The derivative of a matrix along the Euler field -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℕ} {l ι κ : Type}

/-- The derivative `E(G)` of a matrix `G` of functions along the Euler field: its entries are the
derivatives of the entries of `G`. -/
def eulerDerivative (G : E × Coord c → Matrix ι κ ℝ) (x : E × Coord c) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun z ↦ G z i j) x (euler x)

/-- The derivative of a matrix along the Euler field vanishes on the zero section. -/
theorem eulerDerivative_zero (G : E × Coord c → Matrix ι κ ℝ) (s : E) :
    eulerDerivative G (s, 0) = 0 := by
  ext i j
  exact map_zero (fderiv ℝ (fun z ↦ G z i j) (s, 0))

/-- The product rule for the derivative of matrices along the Euler field. -/
theorem eulerDerivative_mul [Fintype ι] {G : E × Coord c → Matrix l ι ℝ}
    {H : E × Coord c → Matrix ι κ ℝ} {x : E × Coord c}
    (dG : ∀ i j, DifferentiableAt ℝ (fun z ↦ G z i j) x)
    (dH : ∀ i j, DifferentiableAt ℝ (fun z ↦ H z i j) x) :
    eulerDerivative (fun z ↦ G z * H z) x =
      eulerDerivative G x * H x + G x * eulerDerivative H x := by
  ext i j
  simp only [eulerDerivative, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [fderiv_fun_sum fun a _ ↦ (dG i a).fun_mul (dH a j), _root_.sum_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [fderiv_fun_mul (dG i a) (dH a j)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-! ### Changes of the generators -/

/-- The bracket with the radial Euler field `E` for combinations of fields. At the point `x` let
`[E, Yᵢ] = ∑ⱼ Mᵢⱼ Yⱼ`. Then the combination `∑ᵢ Gₐᵢ Yᵢ` of these fields, whose coefficients are
differentiable at `x`, satisfies `[E, ∑ᵢ Gₐᵢ Yᵢ] = ∑ᵢ (E(G) + G M)ₐᵢ Yᵢ` at `x`. -/
theorem lieBracket_euler_sum_smul [Fintype ι] {Y : ι → E × Coord c → E × Coord c}
    {G : E × Coord c → Matrix l ι ℝ} {M : Matrix ι ι ℝ} {x : E × Coord c} {a : l}
    (dY : ∀ i, DifferentiableAt ℝ (Y i) x) (dG : ∀ i, DifferentiableAt ℝ (fun z ↦ G z a i) x)
    (bracket : ∀ i, lieBracket ℝ euler (Y i) x = ∑ j, M i j • Y j x) :
    lieBracket ℝ euler (fun z ↦ ∑ i, G z a i • Y i z) x =
      ∑ i, (eulerDerivative G x + G x * M) a i • Y i x := by
  rw [lieBracket_sum_right _ dG dY]
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, bracket, sum_smul_sum_smul]
  rfl

/-- **The coefficient matrix after a change of the generators.** At the point `x` let
`[E, Yᵢ] = ∑ⱼ Mᵢⱼ Yⱼ`, where `E` is the radial Euler field. Let `G` be a matrix of functions that is
differentiable and invertible at `x`. Then the fields `Xᵢ = ∑ⱼ Gᵢⱼ Yⱼ` satisfy
`[E, Xᵢ] = ∑ⱼ Cᵢⱼ Xⱼ` at `x` with the matrix `C = (E(G) + G M) G⁻¹`. -/
theorem lieBracket_euler_gauge [Fintype ι] [DecidableEq ι] {Y : ι → E × Coord c → E × Coord c}
    {G : E × Coord c → Matrix ι ι ℝ} {M : Matrix ι ι ℝ} {x : E × Coord c}
    (dY : ∀ i, DifferentiableAt ℝ (Y i) x) (dG : ∀ i j, DifferentiableAt ℝ (fun z ↦ G z i j) x)
    (unit : IsUnit (G x).det) (bracket : ∀ i, lieBracket ℝ euler (Y i) x = ∑ j, M i j • Y j x)
    (i : ι) :
    lieBracket ℝ euler (fun z ↦ ∑ j, G z i j • Y j z) x =
      ∑ j, ((eulerDerivative G x + G x * M) * (G x)⁻¹) i j • ∑ a, G x j a • Y a x := by
  rw [lieBracket_euler_sum_smul dY (dG i) bracket, sum_smul_sum_smul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ unit, Matrix.mul_one]

end Resolution
