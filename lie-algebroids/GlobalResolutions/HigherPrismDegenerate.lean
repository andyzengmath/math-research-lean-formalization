module

public import GlobalResolutions.HigherPrismEdge
public import GlobalResolutions.Degeneracy
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

@[expose] public section

/-!
# Higher prisms on degenerate simplices

A shuffle path changes only one coordinate at each step. If `σ` or `τ` is a degeneracy `s_j` of
another simplex, then its vertices `j` and `j + 1` are two copies of one vertex, and the step of
the path from the first to the second copy leaves the other coordinate fixed. Hence every simplex
`(b_γ^* σ, a_γ^* τ)` in the formula for the higher prism operator of `τ` on `σ` is degenerate.
This gives the normalization statements in the proof of the higher coefficient naturality.

* `Raw.shuffle_degenerate_base` and `Raw.shuffle_degenerate_parameter` are the two statements about
  the simplices of `S ⊗ X`.
* `Raw.higherPrism_normalized` says that the operators preserve normalized cochains. In positive
  parameter dimension, `Raw.higherPrism_normalized_of_higher` needs only that the components of
  simplicial degree at least two are normalized. This holds for strictly unital cochains.
* `Raw.higherPrism_degenerate` says that the operator of a degenerate simplex vanishes on
  normalized cochains. From parameter dimension two on, `Raw.higherPrism_degenerate_of_higher`
  again needs only the components of simplicial degree at least two.
* `Raw.higherPrism_degenerate_edge_val` computes the operator of a degenerate edge. Over a vertex
  of `S` it has the value of the cochain on the degenerate edge, and all other values vanish.
* `Raw.higherPrism_degenerate_edge` says that the operator of a degenerate edge sends a strictly
  unital cochain to the unit. This is the unit of the ring `R`, so that the statement is for
  coefficients with the same fiber at all vertices.
* `Raw.higherPrism_vertex_strictUnit` says that the operator of a vertex preserves strictly unital
  cochains.
-/

open CategoryTheory MonoidalCategory
open scoped Simplicial

universe u

namespace GlobalResolutions

/-- A cochain of positive degree is normalized if and only if it vanishes on the set of
degenerate simplices. -/
theorem Prism.normalized_iff {Y : SSet.{u}} {A : Type*} [AddCommGroup A] {n : ℕ}
    (α : Y _⦋n + 1⦌ → A) : Prism.Normalized α ↔ ∀ y ∈ Y.degenerate (n + 1), α y = 0 := by
  constructor
  · intro h y hy
    rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hy
    obtain ⟨j, x, rfl⟩ := hy
    exact h j x
  · exact fun h j x => h _ (Y.σ_mem_degenerate j x)

namespace Raw

variable {S X : SSet.{u}} {R : Type*} [Ring R] {q p n : ℕ}

/-! ## Shuffles of degenerate simplices -/

/-- Two order-preserving maps which repeat their values at the same step give a degenerate
simplex of the product. -/
private theorem pair_degenerate {a : ⦋n⦌ ⟶ ⦋q⦌} {b : ⦋n⦌ ⟶ ⦋p⦌} (i : Fin n)
    (ha : a.toOrderHom i.castSucc = a.toOrderHom i.succ)
    (hb : b.toOrderHom i.castSucc = b.toOrderHom i.succ) (σ : S _⦋p⦌) (τ : X _⦋q⦌) :
    (S.map b.op σ, X.map a.op τ) ∈ (S ⊗ X).degenerate n := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨a', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective' a i ha
    obtain ⟨b', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective' b i hb
    have h := (S ⊗ X).σ_mem_degenerate i (S.map b'.op σ, X.map a'.op τ)
    simp only [op_comp, Functor.map_comp, types_comp_apply]
    exact h

private theorem σ_eq {j : Fin (n + 1)} {x y : Fin (n + 2)} (hx : x.val = j.val)
    (hy : y.val = j.val + 1) :
    (SimplexCategory.σ j).toOrderHom x = (SimplexCategory.σ j).toOrderHom y := by
  obtain rfl : x = j.castSucc := Fin.ext hx
  obtain rfl : y = j.succ := Fin.ext hy
  exact (Fin.predAbove_castSucc_self j).trans (Fin.predAbove_succ_self j).symm

/-- All shuffles of a degenerate simplex of `S` with a simplex of `X` are degenerate. -/
theorem shuffle_degenerate_base (γ : ShufflePath q p) {σ : S _⦋p⦌} (hσ : σ ∈ S.degenerate p)
    (τ : X _⦋q⦌) : (S.map γ.base.op σ, X.map γ.param.op τ) ∈ (S ⊗ X).degenerate (p + q) := by
  cases p with
  | zero => simp at hσ
  | succ p =>
    rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hσ
    obtain ⟨j, σ, rfl⟩ := hσ
    obtain ⟨i, h, h', ha⟩ := γ.exists_base_step j.isLt
    have hd := pair_degenerate (b := γ.base ≫ SimplexCategory.σ j) i ha (σ_eq h h') σ τ
    simp only [op_comp, Functor.map_comp, types_comp_apply] at hd
    exact hd

/-- All shuffles of a simplex of `S` with a degenerate simplex of `X` are degenerate. -/
theorem shuffle_degenerate_parameter (γ : ShufflePath q p) (σ : S _⦋p⦌) {τ : X _⦋q⦌}
    (hτ : τ ∈ X.degenerate q) :
    (S.map γ.base.op σ, X.map γ.param.op τ) ∈ (S ⊗ X).degenerate (p + q) := by
  cases q with
  | zero => simp at hτ
  | succ q =>
    rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hτ
    obtain ⟨j, τ, rfl⟩ := hτ
    obtain ⟨i, h, h', hb⟩ := γ.exists_param_step j.isLt
    have hd := pair_degenerate (a := γ.param ≫ SimplexCategory.σ j) i (σ_eq h h') hb σ τ
    simp only [op_comp, Functor.map_comp, types_comp_apply] at hd
    exact hd

/-! ## Values of the operators -/

variable {c : Cochain (S ⊗ X) R}

/-- The value on a degenerate `p`-simplex of `S` is zero if `c` vanishes on the degenerate simplices
of dimension `p + q`. -/
theorem higherPrism_val_degenerate_base
    (hc : ∀ y ∈ (S ⊗ X).degenerate (p + q), c.val (p + q) y = 0) {σ : S _⦋p⦌}
    (hσ : σ ∈ S.degenerate p) (τ : X _⦋q⦌) : (higherPrism S R τ c).val p σ = 0 := by
  rw [higherPrism_val]
  refine Fintype.sum_eq_zero _ fun γ => ?_
  rw [hc _ (shuffle_degenerate_base γ hσ τ), smul_zero]

/-- The operator of a degenerate `q`-simplex of `X` has the value zero on all `p`-simplices of `S`
if `c` vanishes on the degenerate simplices of dimension `p + q`. -/
theorem higherPrism_val_degenerate_parameter
    (hc : ∀ y ∈ (S ⊗ X).degenerate (p + q), c.val (p + q) y = 0) (σ : S _⦋p⦌) {τ : X _⦋q⦌}
    (hτ : τ ∈ X.degenerate q) : (higherPrism S R τ c).val p σ = 0 := by
  rw [higherPrism_val]
  refine Fintype.sum_eq_zero _ fun γ => ?_
  rw [hc _ (shuffle_degenerate_parameter γ σ hτ), smul_zero]

private theorem normalized_degenerate {Y : SSet.{u}} {c : Cochain Y R} (hc : c.Normalized) :
    ∀ y ∈ Y.degenerate n, c.val n y = 0 := by
  cases n with
  | zero => simp
  | succ n => exact (Prism.normalized_iff _).mp (hc n)

private theorem higher_degenerate {Y : SSet.{u}} {c : Cochain Y R}
    (hc : ∀ n, Prism.Normalized (c.val (n + 2))) (hn : 2 ≤ n) :
    ∀ y ∈ Y.degenerate n, c.val n y = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (Prism.normalized_iff _).mp (hc n)

/-- The operators preserve normalized cochains. -/
theorem higherPrism_normalized (τ : X _⦋q⦌) (hc : c.Normalized) :
    (higherPrism S R τ c).Normalized := fun _ =>
  (Prism.normalized_iff _).mpr fun _ hσ =>
    higherPrism_val_degenerate_base (normalized_degenerate hc) hσ τ

/-- In positive parameter dimension the image is normalized as soon as the components of `c` of
simplicial degree at least two are normalized. In particular the image of a strictly unital cochain
is normalized. -/
theorem higherPrism_normalized_of_higher (τ : X _⦋q + 1⦌)
    (hc : ∀ n, Prism.Normalized (c.val (n + 2))) : (higherPrism S R τ c).Normalized := fun _ =>
  (Prism.normalized_iff _).mpr fun _ hσ =>
    higherPrism_val_degenerate_base (higher_degenerate hc (by omega)) hσ τ

/-- The operator of a degenerate simplex vanishes on normalized cochains. -/
theorem higherPrism_degenerate {τ : X _⦋q⦌} (hτ : τ ∈ X.degenerate q) (hc : c.Normalized) :
    higherPrism S R τ c = 0 := by
  ext p σ
  exact higherPrism_val_degenerate_parameter (normalized_degenerate hc) σ hτ

/-- The operator of a degenerate simplex of dimension at least two vanishes as soon as the
components of `c` of simplicial degree at least two are normalized. -/
theorem higherPrism_degenerate_of_higher (hq : 2 ≤ q) {τ : X _⦋q⦌} (hτ : τ ∈ X.degenerate q)
    (hc : ∀ n, Prism.Normalized (c.val (n + 2))) : higherPrism S R τ c = 0 := by
  ext p σ
  exact higherPrism_val_degenerate_parameter (higher_degenerate hc (by omega)) σ hτ

/-- The operator of a degenerate edge. Over a vertex `a` of `S` the only shuffle is the degenerate
edge over `(a, v)`. All other shuffles are degenerate of dimension at least two, so that the values
in positive degrees vanish. -/
theorem higherPrism_degenerate_edge_val (v : X _⦋0⦌)
    (hc : ∀ n, Prism.Normalized (c.val (n + 2))) :
    (∀ a : S _⦋0⦌, (higherPrism S R (X.σ 0 v) c).val 0 a = c.val 1 ((S ⊗ X).σ 0 (a, v))) ∧
      ∀ p, (higherPrism S R (X.σ 0 v) c).val (p + 1) = 0 :=
  ⟨fun a => higherPrism_edge_val_zero _ c a, fun _ => funext fun σ =>
    higherPrism_val_degenerate_parameter (higher_degenerate hc (by omega)) σ
      (X.σ_mem_degenerate 0 v)⟩

/-- The operator of a degenerate edge sends a strictly unital cochain to the unit. -/
theorem higherPrism_degenerate_edge (v : X _⦋0⦌) (hc : c.StrictUnit) :
    higherPrism S R (X.σ 0 v) c = 1 := by
  obtain ⟨zero, succ⟩ := higherPrism_degenerate_edge_val v hc.2
  ext p σ
  cases p with
  | zero => exact (zero σ).trans (hc.1 (σ, v))
  | succ p => exact congrFun (succ p) σ

/-- The operator of a vertex preserves strictly unital cochains. -/
theorem higherPrism_vertex_strictUnit [Coeff R] (v : X _⦋0⦌) (hc : c.StrictUnit) :
    (higherPrism S R v c).StrictUnit := by
  rw [higherPrism_vertex]
  refine ⟨fun a => ?_, fun n i a => ?_⟩
  · change c.val 1 ((atVertex S v).app _ (S.σ 0 a)) = 1
    rw [SSet.σ_naturality_apply]
    exact hc.1 _
  · change c.val (n + 2) ((atVertex S v).app _ (S.σ i a)) = 0
    rw [SSet.σ_naturality_apply]
    exact hc.2 n i _

end Raw

end GlobalResolutions
