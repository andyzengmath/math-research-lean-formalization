module

public import Resolution.Quadratic.Foliation
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.FiniteType

/-!
# The exterior complex of a family of forms in three variables

For `n = 3` the exterior powers have the bases `e₂ ∧ e₃`, `e₃ ∧ e₁`, `e₁ ∧ e₂` of `⋀²` and
`e₁ ∧ e₂ ∧ e₃` of `⋀³`. In these bases the contraction `⋀³ → ⋀²` with a covector `f` is the column
`(f₁, f₂, f₃)`, and the anchor sends the three basis elements to the fields `X₂₃`, `X₃₁`, `X₁₂`. So
the resolution of the module `𝓕` of a family of corank at most one is a short exact sequence
`0 → R → R³ → 𝓕 → 0` over the ring `R` of smooth germs.

In Lean the subscripts `1`, `2`, `3` are the indices `0`, `1`, `2` in `Fin 3`. The sums `i + 1` and
`i + 2` of indices are computed modulo three. So `(i, i + 1, i + 2)` are the cyclic permutations of
`(0, 1, 2)`.
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

/-! ### Bases of the exterior powers -/

section Bases

variable (R : Type) [CommRing R]

/-- The linear map that sends `w` to the bivector `w₁ e₂ ∧ e₃ + w₂ e₃ ∧ e₁ + w₃ e₁ ∧ e₂`. -/
def bivector : (Fin 3 → R) →ₗ[R] ⋀[R]^2 (Fin 3 → R) :=
  Fintype.linearCombination R fun i : Fin 3 ↦
    exteriorPower.ιMulti R 2 (fun t ↦ Pi.single ((![i + 1, i + 2] : Fin 2 → Fin 3) t) 1 :
      Fin 2 → Fin 3 → R)

/-- The linear map that sends `t` to the trivector `t e₁ ∧ e₂ ∧ e₃`. -/
def trivector : (Fin 1 → R) →ₗ[R] ⋀[R]^3 (Fin 3 → R) :=
  Fintype.linearCombination R fun _ : Fin 1 ↦
    exteriorPower.ιMulti R 3 (fun t ↦ Pi.single t 1 : Fin 3 → Fin 3 → R)

/-- Two different indices are the last two members of a cyclic permutation, in some order. -/
private theorem twistedExterior_cyclic :
    ∀ i j : Fin 3, i ≠ j → ∃ k, i = k + 1 ∧ j = k + 2 ∨ i = k + 2 ∧ j = k + 1 := by
  decide

/-- The exterior product of two standard basis vectors changes the sign if they are exchanged. -/
private theorem twistedExterior_swap (i j : Fin 3) :
    exteriorPower.ιMulti R 2 (fun t ↦ Pi.single ((![i, j] : Fin 2 → Fin 3) t) 1 :
      Fin 2 → Fin 3 → R) =
      -exteriorPower.ιMulti R 2 (fun t ↦ Pi.single ((![j, i] : Fin 2 → Fin 3) t) 1) := by
  rw [← AlternatingMap.map_swap _ _ (i := 0) (j := 1) (by decide)]
  exact congrArg _ (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

/-- A linear map from `Rᵐ` to an exterior power of `R³` of rank `m` is bijective if the exterior
products of increasing families of standard basis vectors are in its image. -/
private theorem twistedExterior_bijective {k m : ℕ} (φ : (Fin m → R) →ₗ[R] ⋀[R]^k (Fin 3 → R))
    (hm : m = Nat.choose 3 k)
    (h : ∀ v : Fin k ↪o Fin 3, exteriorPower.ιMulti R k (fun t ↦ Pi.single (v t) 1 :
      Fin k → Fin 3 → R) ∈ LinearMap.range φ) : Function.Bijective φ := by
  have surjective : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← exteriorPower.ιMulti_family_span_of_span R
      (Pi.basisFun R (Fin 3)).span_eq, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    simpa only [exteriorPower.ιMulti_family, Function.comp_def, Pi.basisFun_apply] using! h _
  cases subsingleton_or_nontrivial R
  · exact ⟨Function.injective_of_subsingleton _, surjective⟩
  · refine OrzechProperty.bijective_of_surjective_of_finrank_le φ surjective ?_
    rw [Module.finrank_fin_fun, exteriorPower.finrank_eq, Module.finrank_fin_fun, hm]

theorem bivector_bijective : Function.Bijective (bivector R) := by
  refine twistedExterior_bijective R _ rfl fun v ↦ ?_
  have pair : (v : Fin 2 → Fin 3) = ![v 0, v 1] := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  obtain ⟨k, ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩⟩ :=
    twistedExterior_cyclic (v 0) (v 1) (v.injective.ne (by decide))
  · refine ⟨Pi.single k 1, ?_⟩
    rw [bivector, Fintype.linearCombination_apply_single, one_smul, pair, h₀, h₁]
  · refine ⟨-Pi.single k 1, ?_⟩
    rw [map_neg, bivector, Fintype.linearCombination_apply_single, one_smul, pair, h₀, h₁,
      ← twistedExterior_swap]

theorem trivector_bijective : Function.Bijective (trivector R) := by
  refine twistedExterior_bijective R _ rfl fun v ↦ ⟨Pi.single 0 1, ?_⟩
  rw [trivector, Fintype.linearCombination_apply_single, one_smul, v.strictMono.eq_id]
  rfl

variable {R}

/-- In the bases of the exterior powers the contraction `⋀³ → ⋀²` with a covector is the column of
its components. -/
theorem contract_trivector (f : Fin 3 → R) (t : Fin 1 → R) :
    contract (covector f) 2 (trivector R t) = bivector R fun i ↦ f i * t 0 := by
  have component (i : Fin 3) : covector f (Pi.single i 1) = f i := by
    simp [Pi.single_apply]
  have face (i : Fin 3) (v : Fin 2 → Fin 3) (h : ∀ t, i.succAbove t = v t) :
      i.removeNth (fun t ↦ Pi.single t 1 : Fin 3 → Fin 3 → R) = fun t ↦ Pi.single (v t) 1 :=
    funext fun t ↦ congrArg (Pi.single · 1) (h t)
  rw [trivector, bivector, Fintype.linearCombination_apply, Fintype.linearCombination_apply,
    Fin.sum_univ_one, map_smul, contract_ιMulti, Fin.sum_univ_three, Fin.sum_univ_three,
    face 0 ![0 + 1, 0 + 2] (by decide), face 1 ![1 + 2, 1 + 1] (by decide),
    face 2 ![2 + 1, 2 + 2] (by decide), twistedExterior_swap R (1 + 2) (1 + 1), component,
    component, component]
  simp [smul_smul, mul_comm]

/-- A diagonal matrix multiplies an exterior product of standard basis vectors by the product of the
corresponding entries. -/
private theorem twistedExterior_map {k : ℕ} (c : Fin 3 → R) (v : Fin k → Fin 3) :
    exteriorPower.map k (Matrix.toLin' (Matrix.diagonal c))
        (exteriorPower.ιMulti R k fun t ↦ Pi.single (v t) 1) =
      (∏ t, c (v t)) • exteriorPower.ιMulti R k fun t ↦ Pi.single (v t) 1 := by
  rw [exteriorPower.map_apply_ιMulti, ← AlternatingMap.map_smul_univ]
  congr 1
  funext t
  simp [← Pi.single_smul]

/-- The action of a diagonal matrix on the second exterior power. -/
theorem map_bivector (c w : Fin 3 → R) :
    exteriorPower.map 2 (Matrix.toLin' (Matrix.diagonal c)) (bivector R w) =
      bivector R fun i ↦ c (i + 1) * c (i + 2) * w i := by
  simp only [bivector, Fintype.linearCombination_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [twistedExterior_map, smul_smul, Fin.prod_univ_two, mul_comm]
  rfl

/-- The action of a diagonal matrix on the third exterior power. -/
theorem map_trivector (c : Fin 3 → R) (t : Fin 1 → R) :
    exteriorPower.map 3 (Matrix.toLin' (Matrix.diagonal c)) (trivector R t) =
      trivector R fun i ↦ c 0 * c 1 * c 2 * t i := by
  simp only [trivector, Fintype.linearCombination_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [twistedExterior_map c fun t ↦ t, smul_smul, Fin.prod_univ_three, mul_comm]

end Bases

/-! ### The resolution in coordinates -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E}

/-- The vector fields `X₂₃`, `X₃₁`, `X₁₂` of a family of forms in three variables. -/
def exteriorField (B : Matrix (Fin 3) (Fin 3) (smoothOn V)) (i : Fin 3) :
    E × Coord 3 → E × Coord 3 :=
  quadraticField B (i + 1) (i + 2)

/-- The column of the germs of the components of the covector `B(ξ, ·)`. -/
def gradientColumn (B : Matrix (Fin 3) (Fin 3) (smoothOn V)) (s : V) (y : Coord 3) :
    Matrix (Fin 3) (Fin 1) (SmoothGerm ((s : E), y)) :=
  Matrix.of fun i _ ↦ toGerm s y (gradient B i)

/-- In the basis of the second exterior power the anchor is given by the fields `X₂₃`, `X₃₁`, `X₁₂`.
-/
theorem quadraticAnchor_bivector (B : Matrix (Fin 3) (Fin 3) (smoothOn V)) (s : V) (y : Coord 3)
    (w : Fin 3 → SmoothGerm ((s : E), y)) :
    quadraticAnchor B s y (bivector (SmoothGerm ((s : E), y)) w) =
      Fintype.linearCombination (SmoothGerm ((s : E), y))
        (fun i ↦ (exteriorField B i : Germ (𝓝 ((s : E), y)) (E × Coord 3))) w := by
  simp only [bivector, Fintype.linearCombination_apply, map_sum, map_smul, quadraticAnchor_ιMulti]
  rfl

/-- The three fields generate the module of all fields `Xᵢⱼ`. -/
theorem generated_exteriorField (B : Matrix (Fin 3) (Fin 3) (smoothOn V)) (s : V) (y : Coord 3) :
    generated (exteriorField B) ((s : E), y) = quadraticModule B ((s : E), y) := by
  rw [← range_quadraticAnchor, generated, ← Fintype.range_linearCombination,
    ← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (bivector_bijective _).2)]
  exact congrArg LinearMap.range (LinearMap.ext (quadraticAnchor_bivector B s y)).symm

/-- In the bases of the exterior powers the contraction with the covector `B(ξ, ·)` is given by the
column of its components. -/
private theorem twistedExterior_contract (B : Matrix (Fin 3) (Fin 3) (smoothOn V)) (s : V)
    (y : Coord 3) (t : Fin 1 → SmoothGerm ((s : E), y)) :
    contract (germCovector B s y) 2 (trivector _ t) = bivector _ (gradientColumn B s y *ᵥ t) := by
  rw [germCovector, contract_trivector]
  congr 1
  funext i
  simp [gradientColumn, Matrix.mulVec, dotProduct]

/-- If the forms have corank at most one, the relations of the three fields are the multiples of the
covector `B(ξ, ·)`. -/
theorem exteriorField_exact [FiniteDimensional ℝ E] {B : Matrix (Fin 3) (Fin 3) (smoothOn V)}
    (hB : CorankLEOne B) (s : V) (y : Coord 3) :
    Function.Exact (gradientColumn B s y).mulVec
      (Fintype.linearCombination (SmoothGerm ((s : E), y))
        fun i ↦ (exteriorField B i : Germ (𝓝 ((s : E), y)) (E × Coord 3))) := by
  intro w
  rw [← quadraticAnchor_bivector, quadraticAnchor_exact hB s y]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨t, rfl⟩ := (trivector_bijective _).2 z
    exact ⟨t, (bivector_bijective _).1 ((twistedExterior_contract B s y t).symm.trans hz)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, twistedExterior_contract B s y t⟩

/-- If the forms have corank at most one, no germ except zero annihilates the covector `B(ξ, ·)`. -/
theorem gradientColumn_injective [FiniteDimensional ℝ E]
    {B : Matrix (Fin 3) (Fin 3) (smoothOn V)} (hB : CorankLEOne B) (s : V) (y : Coord 3) :
    Function.Injective (gradientColumn B s y).mulVec := by
  have : Subsingleton (⋀[SmoothGerm ((s : E), y)]^4 (Fin 3 → SmoothGerm ((s : E), y))) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt _ (Pi.basisFun _ (Fin 3)).span_eq 4
      (by simp)
  refine (injective_iff_map_eq_zero (gradientColumn B s y).mulVecLin).mpr fun t ht ↦ ?_
  obtain ⟨u, hu⟩ := (germ_contract_exact hB s y 1 (trivector _ t)).mp <| by
    rw [twistedExterior_contract]
    exact (congrArg _ ht).trans (map_zero _)
  exact (trivector_bijective _).1 (by rw [← hu, Subsingleton.elim u 0, map_zero, map_zero])

end Resolution
