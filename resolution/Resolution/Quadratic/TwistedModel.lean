module

public import Resolution.Algebra.Splice
public import Resolution.Quadratic.TwistedBasic
public import Resolution.Quadratic.TwistedExterior

/-!
# The resolution of the twisted family by exterior powers

Let `V = ℝ² ⊕ L` over the circle, with the form `g ⊕ a g_L`. The bundles `⋀² V` and `⋀³ V` have the
holonomies `⋀² diag(1, 1, -1)` and `⋀³ diag(1, 1, -1)`. In the bases `e₂ ∧ e₃`, `e₃ ∧ e₁`, `e₁ ∧ e₂`
and `e₁ ∧ e₂ ∧ e₃` these are the matrices `diag(-1, -1, 1)` and `-1`, so `⋀² V = L ⊕ L ⊕ ℝ` and
`⋀³ V = L`. The contraction with the covector `B(ξ, ·)` and the anchor are maps of bundles, and on
every open subset of the total space `0 → ⋀³ V → ⋀² V → 𝓕 → 0` is a resolution.
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

/-- The ranks of the bundles of the resolution: `3` for `⋀² V`, `1` for `⋀³ V`, then `0`. -/
abbrev exteriorRank : ℕ → ℕ
  | 0 => 3
  | 1 => 1
  | _ + 2 => 0

/-- The holonomies `diag(-1, -1, 1)` of `⋀² (ℝ² ⊕ L)` and `-1` of `⋀³ (ℝ² ⊕ L)`. -/
def exteriorHolonomy : ∀ i, Matrix (Fin (exteriorRank i)) (Fin (exteriorRank i)) ℝ
  | 0 => (Matrix.diagonal ![-1, -1, 1] : Matrix (Fin 3) (Fin 3) ℝ)
  | 1 => (-1 : Matrix (Fin 1) (Fin 1) ℝ)
  | _ + 2 => 1

/-- The contraction `⋀³ → ⋀²` with the covector `B(ξ, ·)`: the column of its components. The
following maps are zero. -/
def exteriorMap (a : smoothOn (⊤ : Opens ℝ)) (U : Opens (ℝ × Coord 3)) :
    ∀ i, Matrix (Fin (exteriorRank i)) (Fin (exteriorRank (i + 1))) (smoothOn U)
  | 0 => ((Matrix.of fun j _ ↦ gradient (twistedForm a) j).map
      (toSmooth fun _ _ ↦ Opens.mem_top _) : Matrix (Fin 3) (Fin 1) (smoothOn U))
  | _ + 1 => 0

/-- `exteriorHolonomy 0` is the matrix of the second exterior power of the holonomy of `ℝ² ⊕ L`. -/
theorem map_twist_bivector (w : Fin 3 → ℝ) :
    exteriorPower.map 2 (Matrix.toLin' twist) (bivector ℝ w) =
      bivector ℝ ((exteriorHolonomy 0 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ w) := by
  rw [twist, map_bivector]
  congr 1
  funext i
  fin_cases i <;> simp [exteriorHolonomy, Matrix.mulVec_diagonal]

/-- `exteriorHolonomy 1` is the matrix of the third exterior power of the holonomy of `ℝ² ⊕ L`. -/
theorem map_twist_trivector (t : Fin 1 → ℝ) :
    exteriorPower.map 3 (Matrix.toLin' twist) (trivector ℝ t) =
      trivector ℝ ((exteriorHolonomy 1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ t) := by
  rw [twist, map_trivector]
  congr 1
  funext i
  simp [exteriorHolonomy, Matrix.neg_mulVec]

/-- At every point `exteriorMap a U 0` is the matrix of the contraction `⋀³ → ⋀²` with the covector
`B(ξ, ·)`. -/
theorem contract_exteriorMap (a : smoothOn (⊤ : Opens ℝ)) {U : Opens (ℝ × Coord 3)} (x : U)
    (t : Fin 1 → ℝ) :
    contract (covector fun i ↦ value (gradient (twistedForm a) i) (x : ℝ × Coord 3)) 2
        (trivector ℝ t) =
      bivector ℝ (((exteriorMap a U 0).map (evalAt x) : Matrix (Fin 3) (Fin 1) ℝ) *ᵥ t) := by
  rw [contract_trivector]
  congr 1
  funext i
  simp [exteriorMap, Matrix.mulVec, dotProduct]

/-- The germs of the entries of `exteriorMap a U 0` are the germs of the components of the covector.
-/
theorem exteriorMap_map_germOn (a : smoothOn (⊤ : Opens ℝ)) {U : Opens (ℝ × Coord 3)}
    {p : ℝ × Coord 3} (h : p ∈ U) :
    (exteriorMap a U 0).map (germOn (⟨p, h⟩ : U)) =
      gradientColumn (twistedForm a) ⟨p.1, trivial⟩ p.2 :=
  map_germOn_toSmooth (s := ⟨p.1, trivial⟩) (y := p.2) (fun _ _ ↦ Opens.mem_top _)
    (Matrix.of fun j _ ↦ gradient (twistedForm a) j) h

/-- The components of the fields `X₂₃`, `X₃₁`, `X₁₂` of the form `y₁² + y₂² + a(θ) y₃²`. -/
private theorem twistedModel_exteriorField (a : smoothOn (⊤ : Opens ℝ)) (x : ℝ × Coord 3)
    (i : Fin 3) : exteriorField (twistedForm a) i x =
      (0, (![![0, -(a.1 ⟨x.1, trivial⟩ * x.2 2), x.2 1], ![a.1 ⟨x.1, trivial⟩ * x.2 2, 0, -x.2 0],
        ![-x.2 1, x.2 0, 0]] : Fin 3 → Coord 3) i) := by
  refine Prod.ext rfl ?_
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [exteriorField, quadraticField, value_gradient_twistedForm]

/-- The anchor is a map from the bundle with the holonomy `diag(-1, -1, 1)` to vector fields. -/
private theorem twistedModel_anchor_deck {a : smoothOn (⊤ : Opens ℝ)}
    (ha : ∀ θ : ℝ, a.1 ⟨θ + 1, trivial⟩ = a.1 ⟨θ, trivial⟩) (x : ℝ × Coord 3) (k : Fin 3) :
    ∑ j, (Matrix.diagonal ![-1, -1, 1] : Matrix (Fin 3) (Fin 3) ℝ) j k •
        exteriorField (twistedForm a) j (deck x) =
      deckVector (exteriorField (twistedForm a) k x) := by
  rw [Finset.sum_eq_single k (fun j _ ne ↦ by rw [Matrix.diagonal_apply_ne _ ne, zero_smul])
    (by simp), Matrix.diagonal_apply_eq]
  simp only [twistedModel_exteriorField, deck, deckVector, twist_mulVec, ha]
  refine Prod.ext (by simp) ?_
  ext c
  fin_cases k <;> fin_cases c <;> simp

/-- The components of the covector are those of a map from the bundle with the holonomy `-1` to the
bundle with the holonomy `diag(-1, -1, 1)`. -/
private theorem twistedModel_map_deck {a : smoothOn (⊤ : Opens ℝ)}
    (ha : ∀ θ : ℝ, a.1 ⟨θ + 1, trivial⟩ = a.1 ⟨θ, trivial⟩) (x : ℝ × Coord 3) (j : Fin 3) :
    -value (gradient (twistedForm a) j) (deck x) =
      (![-1, -1, 1] : Fin 3 → ℝ) j * value (gradient (twistedForm a) j) x := by
  rw [value_gradient_twistedForm, value_gradient_twistedForm]
  simp only [deck, twist_mulVec, ha]
  fin_cases j <;> simp

/-- **The resolution by exterior powers** (Proposition 9.5, existence). Let `a` have the period one,
and let `U` be the preimage of an open subset of the total space of `ℝ² ⊕ L`. Then
`0 → ⋀³ (ℝ² ⊕ L) → ⋀² (ℝ² ⊕ L) → 𝓕 → 0` is a resolution on this open subset. -/
theorem isTwistedResolution_exterior {a : smoothOn (⊤ : Opens ℝ)}
    (ha : ∀ θ : ℝ, a.1 ⟨θ + 1, trivial⟩ = a.1 ⟨θ, trivial⟩) {U : Opens (ℝ × Coord 3)}
    (hU : ∀ x, deck x ∈ U ↔ x ∈ U) :
    IsTwistedResolution (rank := exteriorRank) (quadraticModule (twistedForm a)) U exteriorHolonomy
      (exteriorField (twistedForm a)) (exteriorMap a U) where
  deck_mem := hU
  orthogonal := by
    rintro (_ | _ | i) <;> ext j k <;> fin_cases j <;> fin_cases k <;> simp [exteriorHolonomy]
  smooth j x _ := smoothNear_quadraticField _ _ ⟨x.1, trivial⟩ x.2
  anchor_deck x _ k := twistedModel_anchor_deck ha x k
  map_deck := by
    rintro (_ | i) x h h'
    · change ((exteriorMap a U 0).map (evalAt (⟨deck x, h'⟩ : U)) : Matrix (Fin 3) (Fin 1) ℝ) * -1 =
        (Matrix.diagonal ![-1, -1, 1] : Matrix (Fin 3) (Fin 3) ℝ) *
          ((exteriorMap a U 0).map (evalAt (⟨x, h⟩ : U)) : Matrix (Fin 3) (Fin 1) ℝ)
      ext j b
      rw [Matrix.mul_neg, Matrix.mul_one, Matrix.diagonal_mul]
      exact twistedModel_map_deck ha x j
    · ext j b
      exact b.elim0
  generates p _ := generated_exteriorField _ ⟨p.1, trivial⟩ p.2
  exact_anchor p h := by
    rw [exteriorMap_map_germOn]
    exact exteriorField_exact (corankLEOne_twistedForm a) ⟨p.1, trivial⟩ p.2
  exact_map := by
    rintro (_ | i) p h
    · refine exact_of_injective ?_ _
      rw [exteriorMap_map_germOn]
      exact gradientColumn_injective (corankLEOne_twistedForm a) ⟨p.1, trivial⟩ p.2
    · exact exact_of_injective (Function.injective_of_subsingleton _) _

end Resolution
