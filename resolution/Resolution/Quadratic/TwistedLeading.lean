module

public import Resolution.Quadratic.TwistedBasic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# The first derivatives of a resolution at the zero section

Let bundles with the holonomies `g i`, maps `D i` and fields `P j` be a resolution on a neighborhood
of the zero section. This file defines the matrices `leading P θ` and `secondary P (D 0) θ` by the
derivatives of the `P j` and of `D 0` at `(θ, 0)` in the normal directions `y₁`, `y₂`. They depend
continuously on `θ`, and an increase of `θ` by one changes them by the holonomies of the bundles.

In `TwistedZero.lean` they are identified with the components of the comparison with the resolution
by exterior powers, which is a chain map: in degree zero, and on the kernel of `D 0` also in degree
one.
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

variable {F : FieldModule ℝ 3} {U : Opens (ℝ × Coord 3)} {rank : ℕ → ℕ}
  {g : ∀ i, Matrix (Fin (rank i)) (Fin (rank i)) ℝ} {P : Fin (rank 0) → ℝ × Coord 3 → ℝ × Coord 3}
  {D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) (smoothOn U)}

/-- The normal part of the derivative of a field at the point `(θ, 0)` in the direction of the
coordinate with the index `i`. The indices of `y₁`, `y₂`, `y₃` are `0`, `1`, `2`. -/
def normalDeriv (Y : ℝ × Coord 3 → ℝ × Coord 3) (i : Fin 3) (θ : ℝ) : Coord 3 :=
  (fderiv ℝ Y (θ, 0) (0, Pi.single i 1)).2

/-- The component in degree zero of the comparison on the zero section. Its rows are `∂₂ (P j)₃`,
`-∂₁ (P j)₃` and `∂₁ (P j)₂`, where `∂ᵢ` is the derivative at `(θ, 0)` in the direction `yᵢ` and
`(P j)ᵢ` is the component of `P j` in this direction. If `P j = w₁ X₂₃ + w₂ X₃₁ + w₃ X₁₂` for the
form `y₁² + y₂² + a(θ) y₃²`, then the entries of the column `j` are the values of `w₁`, `w₂`, `w₃`
at `(θ, 0)`; see `map_germEval_eq_leading`. -/
def leading {k : ℕ} (P : Fin k → ℝ × Coord 3 → ℝ × Coord 3) (θ : ℝ) : Matrix (Fin 3) (Fin k) ℝ :=
  Matrix.of ![fun j ↦ normalDeriv (P j) 1 θ 2, fun j ↦ -normalDeriv (P j) 0 θ 2,
    fun j ↦ normalDeriv (P j) 0 θ 1]

/-- The product of the first row of `leading P θ` with the derivative of the matrix `M` at `(θ, 0)`
in the direction `y₁`. For `M = D 0` it is the component in degree one of the comparison, but only
on the kernel of `D 0` at `(θ, 0)`; see `map_germEval_eq_secondary`. -/
def secondary {k l : ℕ} (P : Fin k → ℝ × Coord 3 → ℝ × Coord 3)
    (M : Matrix (Fin k) (Fin l) (smoothOn U)) (θ : ℝ) : Matrix (Fin 1) (Fin l) ℝ :=
  Matrix.of fun _ b ↦ ∑ j, leading P θ 0 j * fderiv ℝ (extend (M j b).1) (θ, 0) (0, Pi.single 0 1)

/-- The values at the points of the zero section of a matrix of smooth functions. -/
def alongZero {m n : Type} (zero : ∀ θ : ℝ, ((θ, 0) : ℝ × Coord 3) ∈ U)
    (M : Matrix m n (smoothOn U)) (θ : ℝ) : Matrix m n ℝ :=
  M.map (evalAt (⟨(θ, 0), zero θ⟩ : U))

/-- The derivative of a function that is smooth near a point of the zero section along a line in the
normal space. -/
theorem hasDerivAt_normalLine {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Y : ℝ × Coord 3 → G} {θ : ℝ} (h : SmoothNear Y (θ, 0)) (η : Coord 3) :
    HasDerivAt (fun t : ℝ ↦ Y (θ, t • η)) (fderiv ℝ Y (θ, 0) (0, η)) 0 := by
  simpa [HasLineDerivAt] using
    (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt (0, η)

/-- A property of the points near a point of the zero section holds on a segment of every line in
the normal space. -/
theorem eventually_normalLine {p : ℝ × Coord 3 → Prop} {θ : ℝ}
    (h : ∀ᶠ x in 𝓝 ((θ, 0) : ℝ × Coord 3), p x) (η : Coord 3) :
    ∀ᶠ t : ℝ in 𝓝 0, p (θ, t • η) := by
  have cont : Continuous fun t : ℝ ↦ (θ, t • η) := by fun_prop
  exact (cont.tendsto' 0 (θ, 0) (by simp)).eventually h

/-- The vector `normalDeriv Y i θ` consists of the derivatives of the normal components of the field
along the line in the direction of the coordinate with the index `i`. -/
theorem hasDerivAt_normalDeriv {Y : ℝ × Coord 3 → ℝ × Coord 3} {θ : ℝ}
    (h : SmoothNear Y (θ, 0)) (i c : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ (Y (θ, t • Pi.single i 1)).2 c) (normalDeriv Y i θ c) 0 :=
  ((ContinuousLinearMap.proj c).comp (ContinuousLinearMap.snd ℝ ℝ (Coord 3))).hasFDerivAt
    |>.comp_hasDerivAt (0 : ℝ) (hasDerivAt_normalLine h _)

/-- The derivative in a normal direction depends continuously on the point of the zero section. -/
private theorem twistedLeading_continuous {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Y : ℝ × Coord 3 → G} (h : ∀ θ : ℝ, SmoothNear Y (θ, 0)) (η : Coord 3) :
    Continuous fun θ : ℝ ↦ fderiv ℝ Y (θ, 0) (0, η) :=
  continuous_iff_continuousAt.mpr fun θ ↦
    ((h θ).fderiv_apply (.const (0, η))).contDiffAt.continuousAt.comp
      (f := fun θ : ℝ ↦ (θ, (0 : Coord 3))) (Continuous.prodMk_left 0).continuousAt

theorem continuous_alongZero {m n : Type} (zero : ∀ θ : ℝ, ((θ, 0) : ℝ × Coord 3) ∈ U)
    (M : Matrix m n (smoothOn U)) : Continuous (alongZero zero M) := by
  refine continuous_matrix fun i j ↦ ?_
  obtain ⟨f, hf, e⟩ := (M i j).2
  exact (hf.continuousOn.comp_continuous (Continuous.prodMk_left 0) zero).congr fun θ ↦
    e ⟨_, zero θ⟩

theorem continuous_leading {k : ℕ} {P : Fin k → ℝ × Coord 3 → ℝ × Coord 3}
    (smooth : ∀ j θ, SmoothNear (P j) (θ, 0)) : Continuous (leading P) := by
  have entry (i c : Fin 3) (j : Fin k) : Continuous fun θ ↦ normalDeriv (P j) i θ c :=
    (continuous_apply c).comp (continuous_snd.comp (twistedLeading_continuous (smooth j) _))
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i
  · exact entry 1 2 j
  · exact (entry 0 2 j).neg
  · exact entry 0 1 j

theorem continuous_secondary {k l : ℕ} {P : Fin k → ℝ × Coord 3 → ℝ × Coord 3}
    (smooth : ∀ j θ, SmoothNear (P j) (θ, 0)) (zero : ∀ θ : ℝ, ((θ, 0) : ℝ × Coord 3) ∈ U)
    (M : Matrix (Fin k) (Fin l) (smoothOn U)) : Continuous (secondary P M) := by
  refine continuous_matrix fun _ b ↦ ?_
  simp only [secondary, Matrix.of_apply]
  exact continuous_finsetSum _ fun j _ ↦ ((continuous_leading smooth).matrix_elem 0 j).mul
    (twistedLeading_continuous (fun θ ↦ smoothNear_extend (M j b) ⟨_, zero θ⟩) _)

/-- The deck transformation fixes the directions `y₁` and `y₂`. -/
private theorem twistedLeading_deck {i : Fin 3} (hi : i ≠ 2) (θ t : ℝ) :
    deck (θ, t • Pi.single i 1) = (θ + 1, t • Pi.single i 1) := by
  refine Prod.ext rfl ?_
  change twist *ᵥ (t • Pi.single i 1) = _
  rw [Matrix.mulVec_smul, twist, Matrix.diagonal_mulVec_single]
  fin_cases i <;> simp at hi ⊢

/-- The derivatives of the fields in the directions `y₁` and `y₂` at the points `(θ, 0)` and
`(θ + 1, 0)` are related in the same way as the values of the fields. -/
private theorem twistedLeading_normalDeriv (h : IsTwistedResolution F U g P D)
    (zero : ∀ θ : ℝ, ((θ, 0) : ℝ × Coord 3) ∈ U) (θ : ℝ) {i : Fin 3} (hi : i ≠ 2) (c : Fin 3)
    (k : Fin (rank 0)) :
    ∑ j, normalDeriv (P j) i (θ + 1) c * g 0 j k =
      (![1, 1, -1] : Fin 3 → ℝ) c * normalDeriv (P k) i θ c := by
  have left := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (hasDerivAt_normalDeriv (h.smooth j _ (zero (θ + 1))) i c).mul_const (g 0 j k)
  have right := (hasDerivAt_normalDeriv (h.smooth k _ (zero θ)) i c).const_mul
    ((![1, 1, -1] : Fin 3 → ℝ) c)
  refine left.unique (right.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_normalLine (U.isOpen.mem_nhds (zero θ)) (Pi.single i 1)] with t ht
  have := congrFun (congrArg Prod.snd (h.anchor_deck _ ht k)) c
  rw [twistedLeading_deck hi] at this
  simpa [deckVector, twist, Matrix.mulVec_diagonal, Prod.snd_sum, mul_comm] using this

namespace IsTwistedResolution

/-- On the zero section the differentials are maps of bundles over the circle. -/
theorem alongZero_add_one (h : IsTwistedResolution F U g P D)
    (zero : ∀ θ : ℝ, ((θ, 0) : ℝ × Coord 3) ∈ U) (i : ℕ) (θ : ℝ) :
    alongZero zero (D i) (θ + 1) * g (i + 1) = g i * alongZero zero (D i) θ := by
  have h' : deck (θ, 0) ∈ U := (h.deck_mem _).mpr (zero θ)
  have e : (⟨deck (θ, 0), h'⟩ : U) = ⟨(θ + 1, 0), zero (θ + 1)⟩ := Subtype.ext (deck_zero θ)
  have map := h.map_deck i (θ, 0) (zero θ) h'
  rwa [e] at map

/-- The matrix `leading P` is a map of bundles over the circle to the bundle with the holonomy
`diag(-1, -1, 1)`, which is `⋀² (ℝ² ⊕ L)`. -/
theorem leading_add_one (h : IsTwistedResolution F U g P D)
    (zero : ∀ θ : ℝ, ((θ, 0) : ℝ × Coord 3) ∈ U) (θ : ℝ) :
    leading P (θ + 1) * g 0 =
      (Matrix.diagonal ![-1, -1, 1] : Matrix (Fin 3) (Fin 3) ℝ) * leading P θ := by
  ext r k
  rw [Matrix.diagonal_mul, Matrix.mul_apply]
  fin_cases r
  · simpa [leading] using twistedLeading_normalDeriv h zero θ (i := 1) (by decide) 2 k
  · simpa [leading] using congrArg Neg.neg
      (twistedLeading_normalDeriv h zero θ (i := 0) (by decide) 2 k)
  · simpa [leading] using twistedLeading_normalDeriv h zero θ (i := 0) (by decide) 1 k

/-- The matrix `secondary P (D 0)` is a map of bundles over the circle to the bundle with the
holonomy `-1`, which is `⋀³ (ℝ² ⊕ L)`. -/
theorem secondary_add_one (h : IsTwistedResolution F U g P D)
    (zero : ∀ θ : ℝ, ((θ, 0) : ℝ × Coord 3) ∈ U) (θ : ℝ) :
    secondary P (D 0) (θ + 1) * g (0 + 1) = -secondary P (D 0) θ := by
  let M (θ : ℝ) : Matrix (Fin (rank 0)) (Fin (rank (0 + 1))) ℝ :=
    Matrix.of fun j b ↦ fderiv ℝ (extend (D 0 j b).1) (θ, 0) (0, Pi.single 0 1)
  have deriv : M (θ + 1) * g (0 + 1) = g 0 * M θ := by
    ext j b
    have line (j b) (θ : ℝ) :=
      hasDerivAt_normalLine (smoothNear_extend (D 0 j b) ⟨_, zero θ⟩) (Pi.single 0 1)
    have left := HasDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) ↦
      (line j c (θ + 1)).mul_const (g (0 + 1) c b)
    have right := HasDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) ↦
      (line c b θ).const_mul (g 0 j c)
    refine left.unique (right.congr_of_eventuallyEq ?_)
    filter_upwards [eventually_normalLine (U.isOpen.mem_nhds (zero θ)) (Pi.single 0 1)] with t ht
    have ht' := (h.deck_mem _).mpr ht
    simp only [← twistedLeading_deck (i := 0) (by decide), extend_of_mem _ ht, extend_of_mem _ ht']
    exact congrFun (congrFun (h.map_deck 0 _ ht ht') j) b
  have row (b) : (leading P (θ + 1) * M (θ + 1) * g (0 + 1)) 0 b = -(leading P θ * M θ) 0 b := by
    rw [Matrix.mul_assoc, deriv, ← Matrix.mul_assoc, h.leading_add_one zero, Matrix.mul_assoc,
      Matrix.diagonal_mul]
    simp
  exact Matrix.ext fun _ b ↦ row b

end IsTwistedResolution

end Resolution
