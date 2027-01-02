module

public import Resolution.Examples.Poisson
public import Resolution.Quadratic.Corank

/-!
# The isotropy of a degenerate family

Consider the forms `x² + a(s) y²` on `ℝ³`, where the smooth function `a` vanishes exactly for
`s ≤ 0`. The quadratic-orbit module of this family has no finite presentation at the points
`(0, (0, 0, z₀))` (Proposition 9.6 of the paper). Its isotropy at these points is the Heisenberg
algebra, of dimension three. For `s < 0`, where `a` is the zero germ, the isotropy at the points
with `x = 0` is abelian of dimension two, and so is the isotropy of the module that is obtained by
the restriction of the family to `s = 0`. On the other hand, the isotropy of the cotangent Lie
algebroid of the fibre over `s` at its origin is `e(2)` if `a(s) > 0`, and the Heisenberg algebra if
`a(s) = 0` (`degenerateForm_fibre_cotangentIsotropy`). So these three notions of isotropy have to be
distinguished.

The coordinates `x`, `y`, `z` are the variables with the numbers `0`, `1`, `2`.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial Topology TopologicalSpace VectorField
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E}

/-- The covector `B ξ` is `(x, a y, 0)`. -/
theorem gradientVector_degenerateForm (a : smoothOn V) (s : V) (y : Coord 3) :
    gradientVector (degenerateForm a) ((s : E), y) = ![y 0, a.1 s * y 1, 0] :=
  funext (value_gradient_degenerateForm a s y)

/-- The brackets of the coordinates: `{x, y} = 0`, `{y, z} = x` and `{z, x} = a y`. -/
theorem poissonBracket_degenerateForm (a : smoothOn V) (s : V) (y : Coord 3) :
    poissonBracket (degenerateForm a) (fun z ↦ z.2 0) (fun z ↦ z.2 1) ((s : E), y) = 0 ∧
      poissonBracket (degenerateForm a) (fun z ↦ z.2 1) (fun z ↦ z.2 2) ((s : E), y) = y 0 ∧
      poissonBracket (degenerateForm a) (fun z ↦ z.2 2) (fun z ↦ z.2 0) ((s : E), y) =
        a.1 s * y 1 := by
  have component (i : Fin 3) := congrFun (gradientVector_degenerateForm a s y) i
  exact ⟨(poissonBracket_coordinate 0 _).trans (component 2),
    (poissonBracket_coordinate 1 _).trans (component 0),
    (poissonBracket_coordinate 2 _).trans (component 1)⟩

/-- The brackets of the three generators `X₀₁`, `X₀₂` and `X₁₂`. -/
theorem lieBracket_quadraticField_degenerateForm (a : smoothOn V) (s : V) (y : Coord 3) :
    lieBracket ℝ (quadraticField (degenerateForm a) 0 1) (quadraticField (degenerateForm a) 0 2)
        ((s : E), y) = -quadraticField (degenerateForm a) 1 2 ((s : E), y) ∧
      lieBracket ℝ (quadraticField (degenerateForm a) 0 1) (quadraticField (degenerateForm a) 1 2)
        ((s : E), y) = a.1 s • quadraticField (degenerateForm a) 0 2 ((s : E), y) ∧
      lieBracket ℝ (quadraticField (degenerateForm a) 0 2) (quadraticField (degenerateForm a) 1 2)
        ((s : E), y) = 0 := by
  simp only [lieBracket_quadraticField (isSymm_degenerateForm a)]
  simp [degenerateForm]

/-! ### The linear part of the Poisson bracket at the origin of a fibre -/

/-- **The linear part of the bracket.** The differential of `{g, h}` at `(s, 0)` is given by the
bracket of the Lie algebra with the basis `u₁`, `u₂`, `u₃` and the brackets `[u₂, u₃] = u₁`,
`[u₃, u₁] = a(s) u₂` and `[u₁, u₂] = 0`, evaluated at the vertical gradients of `g` and `h`. -/
theorem fderiv_poissonBracket_degenerateForm (a : smoothOn V) {s : V} {g h : E × Coord 3 → ℝ}
    (hg : SmoothNear g ((s : E), 0)) (hh : SmoothNear h ((s : E), 0)) (v : E × Coord 3) :
    fderiv ℝ (poissonBracket (degenerateForm a) g h) ((s : E), 0) v =
      v.2 ⬝ᵥ scaledCross ![1, a.1 s, 0] (verticalGradient g ((s : E), 0))
        (verticalGradient h ((s : E), 0)) := by
  have entries : (fun i ↦ ((![1, a, 0] : Fin 3 → smoothOn V) i).1 s) = ![1, a.1 s, 0] := by
    funext i
    fin_cases i <;> rfl
  rw [degenerateForm, fderiv_poissonBracket_diagonal hg hh, entries]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie algebra of `fderiv_poissonBracket_degenerateForm` is `e(2)` if `a(s) > 0` and the
Heisenberg algebra if `a(s) = 0`. It is the isotropy of the cotangent Lie algebroid of the fibre
over `s` at its origin (`degenerateForm_fibre_cotangentIsotropy`). -/
theorem degenerateForm_cotangent (a : smoothOn V) (s : V) :
    (0 < a.1 s → Nonempty (ScaledCross ![1, a.1 s, 0] ≃ₗ⁅ℝ⁆ planeMotions)) ∧
      (a.1 s = 0 → Nonempty (ScaledCross ![1, a.1 s, 0] ≃ₗ⁅ℝ⁆ heisenberg)) := by
  refine ⟨ScaledCross.nonempty_lieEquiv_planeMotions_of_pos, fun h ↦ ?_⟩
  rw [h]
  exact ScaledCross.nonempty_lieEquiv_heisenberg

/-! ### The isotropy of the module -/

/-- **The isotropy at the transition points.** If `a` vanishes exactly for `s ≤ 0`, the isotropy at
the points `(0, (0, 0, z₀))` is the Heisenberg algebra. In the proof, the coefficients of every
relation between the three generators are shown to vanish at the point. -/
theorem hasIsotropy_degenerateForm {a : smoothOn (⊤ : Opens ℝ)}
    (ha : ∀ s, a.1 s = 0 ↔ (s : ℝ) ≤ 0) (z₀ : ℝ) :
    HasIsotropy (quadraticModule (degenerateForm a)) ((0 : ℝ), (![0, 0, z₀] : Coord 3))
      heisenberg := by
  have entries : (fun i ↦ ((![1, a, 0] : Fin 3 → smoothOn (⊤ : Opens ℝ)) i).1 ⟨0, trivial⟩) =
      ![1, 0, 0] := by
    funext i
    fin_cases i
    exacts [rfl, (ha _).mpr le_rfl, rfl]
  have iso := hasIsotropy_diagonal (s := ⟨0, trivial⟩) (y := ![0, 0, z₀])
    (![1, a, 0] : Fin 3 → smoothOn (⊤ : Opens ℝ)) (fun i ↦ by fin_cases i <;> simp)
    fun c sc rel ↦ ?_
  · rw [entries] at iso
    obtain ⟨e⟩ := ScaledCross.nonempty_lieEquiv_heisenberg
    exact iso.of_lieEquiv e
  have relation : ∀ᶠ x in 𝓝 ((0 : ℝ), (![0, 0, z₀] : Coord 3)), c 2 x * x.2 0 = 0 ∧
      c 0 x * (a.1 ⟨x.1, trivial⟩ * x.2 1) = c 1 x * x.2 0 := by
    filter_upwards [rel] with x hx
    rw [← degenerateForm, gradientVector_degenerateForm a ⟨x.1, trivial⟩ x.2] at hx
    exact ⟨by simpa [cross_apply] using congrFun hx 1,
      sub_eq_zero.mp (by simpa [cross_apply] using congrFun hx 2)⟩
  have cont (i : Fin 3) : ContinuousAt (c i) (0, ![0, 0, z₀]) := (sc i).contDiffAt.continuousAt
  -- the relations along the curves `(t, (0, t, z₀))` and `(0, (t, 0, z₀))`
  have first : Continuous fun t : ℝ ↦ (t, (![0, t, z₀] : Coord 3)) := by fun_prop
  have second : Continuous fun t : ℝ ↦ ((0 : ℝ), (![t, 0, z₀] : Coord 3)) := by fun_prop
  intro i
  fin_cases i
  · refine eq_zero_of_curve (cont 0) relation first rfl fun t pos ht ↦ ?_
    have ne : a.1 ⟨t, trivial⟩ ≠ 0 := fun h ↦ pos.not_ge ((ha _).mp h)
    simpa [ne, pos.ne'] using ht.2
  · exact eq_zero_of_curve (cont 1) relation second rfl fun t pos ht ↦ by
      simpa [pos.ne'] using ht.2.symm
  · exact eq_zero_of_curve (cont 2) relation second rfl fun t pos ht ↦ by
      simpa [pos.ne'] using ht.1

/-- Where `a` vanishes, the Hamiltonian field of `x` is zero, and those of `y` and `z` are the
fields `x ∂_z` and `-x ∂_y`. -/
private theorem heisenbergIsotropy_field {a : smoothOn V} {s : V} (ha : a.1 s = 0) (y : Coord 3) :
    hamiltonianField (degenerateForm a) (fun z ↦ z.2 0) ((s : E), y) = 0 ∧
      hamiltonianField (degenerateForm a) (fun z ↦ z.2 1) ((s : E), y) = (0, Pi.single 2 (y 0)) ∧
      hamiltonianField (degenerateForm a) (fun z ↦ z.2 2) ((s : E), y) =
        (0, Pi.single 1 (-y 0)) := by
  simp only [hamiltonianField, verticalGradient_coordinate, gradientVector_degenerateForm, ha,
    cross_apply]
  refine ⟨Prod.ext rfl ?_, Prod.ext rfl ?_, Prod.ext rfl ?_⟩ <;> funext i <;> fin_cases i <;> simp

/-- **The isotropy where `a` vanishes identically.** If `a` vanishes near `s`, then the isotropy at
the points over `s` with `x = 0` is abelian of dimension two. This applies at the parameters `s < 0`
if `a` vanishes for `s ≤ 0`, and to the restriction of such a family to one parameter `s ≤ 0`, that
is to the function `a = 0` over a point. -/
theorem hasIsotropy_degenerateForm_of_eventually_zero {a : smoothOn V} {s : V}
    (ha : ∀ᶠ t in 𝓝 s, a.1 t = 0) {y : Coord 3} (hy : y 0 = 0) :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℝ L), IsLieAbelian L ∧ Module.finrank ℝ L = 2 ∧
      HasIsotropy (quadraticModule (degenerateForm a)) ((s : E), y) L := by
  let H (i : Fin 3) : E × Coord 3 → E × Coord 3 :=
    hamiltonianField (degenerateForm a) fun z ↦ z.2 i
  have near : ∀ᶠ x in 𝓝 ((s : E), y),
      H 0 x = 0 ∧ H 1 x = (0, Pi.single 2 (x.2 0)) ∧ H 2 x = (0, Pi.single 1 (-x.2 0)) := by
    obtain ⟨W, hW, sub⟩ := (mem_nhds_subtype _ _ _).mp ha
    filter_upwards [continuousAt_fst.preimage_mem_nhds hW, (isOpen_tube V 3).mem_nhds s.2]
      with x hx mem
    exact heisenbergIsotropy_field (s := ⟨x.1, mem⟩) (sub hx) x.2
  have smooth (i : Fin 3) : SmoothNear (H i) ((s : E), y) :=
    (smoothNear_quadraticField _ _ s y).congr (.of_eq (hamiltonianField_coordinate _ i))
  have gen : quadraticModule (degenerateForm a) ((s : E), y) =
      generated (fun i : Fin 2 ↦ H i.succ) ((s : E), y) := by
    have zero : (H 0 : Germ (𝓝 ((s : E), y)) (E × Coord 3)) = 0 :=
      Germ.coe_eq.mpr (near.mono fun x hx ↦ hx.1)
    rw [quadraticModule_eq_generated_hamiltonianField, generated, Fin.range_fin_succ]
    exact (congrArg _ (congrArg (insert · _) zero)).trans Submodule.span_insert_zero
  have abelian : IsLieAbelian (Fin 2 → ℝ) := isMulCommutative_iff_isLieAbelian.mp inferInstance
  refine ⟨Fin 2 → ℝ, inferInstance, inferInstance, abelian, by simp,
    hasIsotropy_of_frame (γ := fun _ _ _ _ ↦ 0) (fun i ↦ smooth i.succ) gen (fun i ↦ ?_)
      (fun f sf rel ↦ ?_) (fun _ _ _ ↦ .const 0) (fun i j ↦ ?_) (Pi.basisFun ℝ (Fin 2))
      fun i j ↦ by simp [trivial_lie_zero]⟩
  · obtain ⟨-, h₁, h₂⟩ := near.self_of_nhds
    simp only [hy, neg_zero, Pi.single_zero] at h₁ h₂
    fin_cases i
    exacts [h₁, h₂]
  · -- the relations along the line in the direction of the coordinate `x`
    refine fun i ↦ eq_zero_of_curve (sf i).contDiffAt.continuousAt (near.and rel)
      (γ := fun t ↦ ((s : E), y + t • (Pi.single 0 1 : Coord 3))) (by fun_prop) (by simp) ?_
    rintro t pos ⟨⟨-, h₁, h₂⟩, h⟩
    rw [Fin.sum_univ_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h₁, h₂] at h
    have component (j : Fin 3) := congrFun (congrArg Prod.snd h) j
    fin_cases i
    · simpa [hy, pos.ne'] using component 2
    · simpa [hy, pos.ne'] using component 1
  · filter_upwards [near, (isOpen_tube V 3).mem_nhds s.2] with x hx mem
    refine (lieBracket_hamiltonianField_diagonal i.succ j.succ ⟨x.1, mem⟩ x.2).trans ?_
    have zero : hamiltonianField (Matrix.diagonal ![1, a, 0]) (fun z ↦ z.2 0) x = 0 := hx.1
    simp only [Fin.sum_univ_three, zero, scaledCross_apply]
    fin_cases i <;> fin_cases j <;> simp

/-- The isotropy of the family at the parameters `s < 0` and the points with `x = 0` is abelian of
dimension two. -/
theorem hasIsotropy_degenerateForm_of_neg {a : smoothOn (⊤ : Opens ℝ)}
    (ha : ∀ s, a.1 s = 0 ↔ (s : ℝ) ≤ 0) {s : ℝ} (hs : s < 0) {y : Coord 3} (hy : y 0 = 0) :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℝ L), IsLieAbelian L ∧ Module.finrank ℝ L = 2 ∧
      HasIsotropy (quadraticModule (degenerateForm a)) (s, y) L := by
  refine hasIsotropy_degenerateForm_of_eventually_zero (s := ⟨s, trivial⟩) ?_ hy
  filter_upwards [continuous_subtypeVal.continuousAt.eventually_lt_const hs] with t ht
  exact (ha t).mpr ht.le

/-- After the restriction to the parameter zero, that is for the single form `x²`, the isotropy at
the points with `x = 0` is abelian of dimension two, and not the Heisenberg algebra. -/
theorem hasIsotropy_degenerateForm_zero {y : Coord 3} (hy : y 0 = 0) :
    (∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℝ L), IsLieAbelian L ∧
      Module.finrank ℝ L = 2 ∧ HasIsotropy (quadraticModule
        (degenerateForm (0 : smoothOn (⊤ : Opens (Coord 0))))) ((0 : Coord 0), y) L) ∧
      ¬ HasIsotropy (quadraticModule (degenerateForm (0 : smoothOn (⊤ : Opens (Coord 0)))))
        ((0 : Coord 0), y) heisenberg := by
  obtain ⟨L, ring, algebra, abelian, dim, iso⟩ := hasIsotropy_degenerateForm_of_eventually_zero
    (a := (0 : smoothOn (⊤ : Opens (Coord 0)))) (s := ⟨0, trivial⟩) (.of_forall fun _ ↦ rfl) hy
  refine ⟨⟨L, ring, algebra, abelian, dim, iso⟩, fun h ↦ ?_⟩
  obtain ⟨e⟩ := iso.nonempty_lieEquiv h
  obtain ⟨e'⟩ := ScaledCross.nonempty_lieEquiv_heisenberg
  have rank := (e.trans e'.symm).toLinearEquiv.finrank_eq
  rw [dim, Module.finrank_eq_card_basis (ScaledCross.basis _), Fintype.card_fin] at rank
  exact absurd rank (by decide)

end Resolution
