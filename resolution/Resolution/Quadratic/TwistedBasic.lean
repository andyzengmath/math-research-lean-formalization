module

public import Resolution.Perfection.Basic
public import Resolution.Quadratic.Foliation

/-!
# Resolutions over the total space of a twisted bundle

Let `L` be the Möbius line bundle over the circle `S¹ = ℝ / ℤ`, and let `N` be the total space of
the bundle `ℝ² ⊕ L`. The universal covering of `N` is `ℝ × ℝ³`. Its deck transformations are the
powers of `deck : (θ, y₁, y₂, y₃) ↦ (θ + 1, y₁, y₂, -y₃)`, and `N` is the quotient. In
`TwistedBundle.lean` this quotient is identified with an explicit subset of `ℂ × ℝ × ℝ × ℂ`.

All objects on an open subset of `N` are described on its preimage `U` in the covering, which is an
open set with `deck x ∈ U ↔ x ∈ U`.

* Smooth functions are the smooth functions on `U` that are invariant under `deck`; see
  `smooth_and_invariant_iff`.
* A vector field is a field `Y` on `U` with `Y (deck x) = deckVector (Y x)`, where `deckVector` is
  the derivative of `deck`.
* An orthogonal matrix `g` defines the vector bundle whose sections are the functions `v` on `U`
  with `v (deck x) = g v(x)`. The matrix is called the holonomy of the bundle. For `g = 1` the
  sections are the vectors of invariant functions. So a global frame of a trivial bundle identifies
  it with the bundle of `g = 1`. The pullback of `ℝ² ⊕ L` has the holonomy `twist = diag(1, 1, -1)`.
* A map from the bundle of `g'` to the bundle of `g` is a matrix `D` of smooth functions on `U` with
  `D (deck x) * g' = g * D x`. Between trivial bundles it is a matrix of invariant functions.
* The covering is a local diffeomorphism, so the stalks of the sheaves on `N` are those at the
  points of `U`.

`IsTwistedResolution` expresses in these terms that a sequence of bundles resolves a module of
vector fields.
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

/-! ### The covering -/

/-- The holonomy `diag(1, 1, -1)` of the bundle `ℝ² ⊕ L` over the circle. -/
def twist : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]

/-- The deck transformation `(θ, y₁, y₂, y₃) ↦ (θ + 1, y₁, y₂, -y₃)`. -/
def deck (x : ℝ × Coord 3) : ℝ × Coord 3 := (x.1 + 1, twist *ᵥ x.2)

/-- The derivative of the deck transformation. -/
def deckVector (v : ℝ × Coord 3) : ℝ × Coord 3 := (v.1, twist *ᵥ v.2)

theorem twist_mulVec (y : Coord 3) : twist *ᵥ y = ![y 0, y 1, -y 2] := by
  ext i
  fin_cases i <;> simp [twist, Matrix.mulVec_diagonal]

theorem twist_mul_twist : twist * twist = 1 := by
  rw [twist, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp

theorem deck_zero (θ : ℝ) : deck (θ, 0) = (θ + 1, 0) := by
  simp [deck]

/-- `deckVector` is the derivative of the deck transformation at every point. -/
theorem fderiv_deck (x v : ℝ × Coord 3) : fderiv ℝ deck x v = deckVector v := by
  have h : HasFDerivAt deck ((ContinuousLinearMap.fst ℝ ℝ (Coord 3)).prod
      ((LinearMap.toContinuousLinearMap twist.mulVecLin).comp
        (ContinuousLinearMap.snd ℝ ℝ (Coord 3)))) x :=
    (hasFDerivAt_fst.add_const 1).prodMk
      ((LinearMap.toContinuousLinearMap twist.mulVecLin).hasFDerivAt.comp x hasFDerivAt_snd)
  rw [h.fderiv]
  rfl

/-! ### The family of quadratic forms -/

/-- The forms `y₁² + y₂² + a(θ) y₃²`. If `a` has the period one, they define the quadratic form
`g ⊕ a g_L` on the bundle `ℝ² ⊕ L`, where `g` and `g_L` are the metrics in which the standard frame
of the covering is orthonormal. -/
def twistedForm (a : smoothOn (⊤ : Opens ℝ)) : Matrix (Fin 3) (Fin 3) (smoothOn (⊤ : Opens ℝ)) :=
  Matrix.diagonal ![1, 1, a]

/-- The forms are symmetric. So their module is a foliation, by `involutiveAt_quadraticModule`. -/
theorem isSymm_twistedForm (a : smoothOn (⊤ : Opens ℝ)) : (twistedForm a).IsSymm :=
  Matrix.isSymm_diagonal _

theorem corankLEOne_twistedForm (a : smoothOn (⊤ : Opens ℝ)) : CorankLEOne (twistedForm a) :=
  corankLEOne_diagonal fun s ↦ ⟨2, fun j hj ↦ by fin_cases j <;> simp at hj ⊢⟩

/-- The components of the covector of the form are `y₁`, `y₂` and `a(θ) y₃`. -/
theorem value_gradient_twistedForm (a : smoothOn (⊤ : Opens ℝ)) (x : ℝ × Coord 3) (i : Fin 3) :
    value (gradient (twistedForm a) i) x =
      (![x.2 0, x.2 1, a.1 ⟨x.1, trivial⟩ * x.2 2] : Fin 3 → ℝ) i := by
  rw [value_gradient _ _ (x := x) trivial]
  fin_cases i <;> simp [Fin.sum_univ_three, twistedForm, Matrix.diagonal]

/-! ### Resolutions -/

/-- The bundles with the holonomies `g i` on the quotient of `U` by the deck transformation,
together with the maps `D i` from the bundle `i + 1` to the bundle `i` and the fields `P`, are a
resolution of the module `F` of vector fields:

* `U` is the preimage of an open subset of the quotient, and the matrices `g i` are orthogonal;
* the fields `P` are smooth on `U`, their combinations with the components of a section are vector
  fields on the quotient, and the matrices `D i` are maps of bundles;
* at every point of `U` the fields `P` generate the stalk of `F`, and the sequence
  `⋯ → F₂ → F₁ → F₀ → F → 0` of the stalks is exact.

The resolution is finite if the ranks vanish from some index on. -/
structure IsTwistedResolution (F : FieldModule ℝ 3) (U : Opens (ℝ × Coord 3)) {rank : ℕ → ℕ}
    (g : ∀ i, Matrix (Fin (rank i)) (Fin (rank i)) ℝ)
    (P : Fin (rank 0) → ℝ × Coord 3 → ℝ × Coord 3)
    (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) (smoothOn U)) : Prop where
  deck_mem : ∀ x, deck x ∈ U ↔ x ∈ U
  orthogonal : ∀ i, g i * (g i)ᵀ = 1
  smooth : ∀ j, ∀ x ∈ U, SmoothNear (P j) x
  anchor_deck : ∀ x ∈ U, ∀ k, ∑ j, g 0 j k • P j (deck x) = deckVector (P k x)
  map_deck : ∀ (i : ℕ) (x : ℝ × Coord 3) (h : x ∈ U) (h' : deck x ∈ U),
    (D i).map (evalAt (⟨deck x, h'⟩ : U)) * g (i + 1) = g i * (D i).map (evalAt (⟨x, h⟩ : U))
  generates : ∀ p ∈ U, generated P p = F p
  exact_anchor : ∀ (p : ℝ × Coord 3) (h : p ∈ U),
    Function.Exact ((D 0).map (germOn (⟨p, h⟩ : U))).mulVec
      (Fintype.linearCombination (SmoothGerm p) fun j ↦ (P j : Germ (𝓝 p) (ℝ × Coord 3)))
  exact_map : ∀ (i : ℕ) (p : ℝ × Coord 3) (h : p ∈ U),
    Function.Exact ((D (i + 1)).map (germOn (⟨p, h⟩ : U))).mulVec
      ((D i).map (germOn (⟨p, h⟩ : U))).mulVec

end Resolution
