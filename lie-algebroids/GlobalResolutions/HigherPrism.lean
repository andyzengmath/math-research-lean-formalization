module

public import GlobalResolutions.HigherCoherence
public import GlobalResolutions.RawPrism
public import GlobalResolutions.ShuffleSums
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The higher inner prism identities

Let `S` and `X` be simplicial sets and let `R` be a ring of coefficients with an internal grading
(`Raw.Coeff`). A `q`-simplex `τ` of `X` defines an operator from the total cochains of `S ⊗ X` to
the total cochains of `S`. Its value on a cochain `c` and a `p`-simplex `σ` is
`∑ γ, (-1) ^ inv γ • c (b_γ^* σ, a_γ^* τ)`.
Here `γ` runs over the `(q, p)`-shuffle paths, `a_γ : [p + q] ⟶ [q]` and
`b_γ : [p + q] ⟶ [p]` are the coordinates of its vertices, and `inv γ` is the number of pairs of
a base step and a later parameter step. This file proves the identities of Lemma 9.8 for
unnormalized cochains with values in `R`, for all simplices `σ` and `τ` including the degenerate
ones.

In the paper `X` is a standard simplex and the coefficients are graded bundles over the vertices.
There the value of a cochain on a simplex is a map from the fiber over the last vertex to the fiber
over the first vertex. Here `X` is an arbitrary simplicial set, but all values lie in the fixed
ring `R`. The identities for bundles follow from this version at each point of a plot. For given
`σ` and `τ` only the fibers over the pairs of a vertex of `σ` and a vertex of `τ` occur, and one
can take for `R` the endomorphism ring of their direct sum. All shuffles of `σ` and `τ` have the
same first vertex and the same last vertex, so that the operators respect the fibers
(`Raw.higherPrism_endpoints`). This reduction is not formalized, and the smoothness of cochains
on plots is not treated here.

* `Raw.higherPrism` is the operator, and `Raw.higherPrism_val` is the displayed formula.
* `Raw.higherPrism_mem` says that it lowers the total degree by `q`.
* `Raw.higherPrism_endpoints` says that the operators respect the first and the last vertex.
* `Raw.higherPrism_vertex` identifies the operator of a vertex with the restriction of cochains
  to this vertex. It is multiplicative and commutes with the inner differentials.
* `Raw.higherPrism_differential` computes the composition with the inner differential, in which
  only the inner faces of `τ` occur.
* `Raw.higherPrism_mul` is the product rule. The two faces of `τ` meet at the vertex of the cut.
* `Raw.higherPrisms` collects these results in the structure `HigherCoherence.Prisms`, which is
  the input of the higher coherence theorem.
* `Raw.higherPrism_pullback_base` and `Raw.higherPrism_pullback_parameter` give the
  compatibility with simplicial maps in both variables.

For the proof a cochain is evaluated on sequences of points of the grid `[q] × [p]`, and the
identities for sums over shuffles of `GlobalResolutions.ShuffleSums` are applied.
-/

open CategoryTheory MonoidalCategory
open scoped Simplicial

universe u

namespace GlobalResolutions.Raw

open GlobalResolutions.Prism GlobalResolutions.Shuffle

variable {S X : SSet.{u}} {R : Type*} [Ring R] {q p n : ℕ}

private theorem map_id_apply (Y : SSet.{u}) (y : Y _⦋n⦌) : Y.map (𝟙 ⦋n⦌).op y = y := by simp

/-! ## The operator -/

/-- The higher prism operator of a `q`-simplex `τ`. The value of the image of `c` on `σ` is the
signed sum over the `(q, p)`-shuffle paths of the values of `c` on the simplices of `S ⊗ X`
which are obtained from `σ` and `τ` along the two coordinates of the path. -/
def higherPrism (S : SSet.{u}) (R : Type*) [Ring R] (τ : X _⦋q⦌) :
    Cochain (S ⊗ X) R →+ Cochain S R where
  toFun c := ⟨fun p σ => ∑ γ : ShufflePath q p,
    (-1 : ℤ) ^ γ.inv • c.val (p + q) (S.map γ.base.op σ, X.map γ.param.op τ)⟩
  map_zero' := by
    ext p σ
    simp
  map_add' c d := by
    ext p σ
    simp only [Cochain.add_val, smul_add, Finset.sum_add_distrib]

/-- The explicit formula for the higher prism operator. Only the components of `c` of simplicial
degree at least `q` occur. -/
theorem higherPrism_val (τ : X _⦋q⦌) (c : Cochain (S ⊗ X) R) (p : ℕ) (σ : S _⦋p⦌) :
    (higherPrism S R τ c).val p σ = ∑ γ : ShufflePath q p,
      (-1 : ℤ) ^ γ.inv • c.val (p + q) (S.map γ.base.op σ, X.map γ.param.op τ) := rfl

/-- The operator lowers the total degree by the dimension of `τ` and preserves the internal
degree. -/
theorem higherPrism_mem [Coeff R] {m : ℤ} {c : Cochain (S ⊗ X) R} (τ : X _⦋q⦌)
    (hc : c ∈ grade (S ⊗ X) R m) : higherPrism S R τ c ∈ grade S R (m - q) := by
  intro p σ
  rw [higherPrism_val, show m - q - p = m - ↑(p + q) by omega]
  exact AddSubgroup.sum_mem _ fun γ _ => (Coeff.grade _).zsmul_mem (hc (p + q) _) _

private theorem slice_map_zero {Y : SSet.{u}} (f : ⦋n⦌ ⟶ ⦋q⦌) (y : Y _⦋q⦌) (i : Fin (n + 1))
    (j : Fin (q + 1)) (h : f.toOrderHom i = j) :
    slice i.val 0 (Nat.le_of_lt_succ i.isLt) (Y.map f.op y) =
      slice j.val 0 (Nat.le_of_lt_succ j.isLt) y := by
  subst h
  refine Eq.trans (ConcreteCategory.congr_hom (Y.map_comp _ _) y).symm ?_
  refine congrArg (fun g : ⦋0⦌ ⟶ ⦋q⦌ => Y.map g.op y) ?_
  ext k
  obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- The operators respect the endpoints. For two vertices `x` and `y` of `S ⊗ X` let `H x y` be a
group of coefficients, for example the maps from the fiber of a bundle over `y` to the fiber of a
second bundle over `x`. Suppose that the value of `c` on every simplex lies in the group of its
first and its last vertex. Then the value of the image on `σ` lies in the group of the first
vertices and of the last vertices of `σ` and `τ`. -/
theorem higherPrism_endpoints (H : (S ⊗ X) _⦋0⦌ → (S ⊗ X) _⦋0⦌ → AddSubgroup R)
    {c : Cochain (S ⊗ X) R}
    (hc : ∀ n z, c.val n z ∈ H (slice 0 0 (by omega) z) (slice n 0 (by omega) z))
    (τ : X _⦋q⦌) (p : ℕ) (σ : S _⦋p⦌) :
    (higherPrism S R τ c).val p σ ∈ H (slice 0 0 (by omega) σ, slice 0 0 (by omega) τ)
      (slice p 0 (by omega) σ, slice q 0 (by omega) τ) := by
  refine AddSubgroup.sum_mem _ fun γ _ => AddSubgroup.zsmul_mem _ ?_ _
  refine (congrArg₂ (fun x y => c.val _ _ ∈ H x y) ?_ ?_).mp (hc (p + q) _)
  · exact Prod.ext (slice_map_zero γ.base σ 0 0 γ.base_zero)
      (slice_map_zero γ.param τ 0 0 γ.param_zero)
  · exact Prod.ext (slice_map_zero γ.base σ (Fin.last _) (Fin.last _) γ.base_last)
      (slice_map_zero γ.param τ (Fin.last _) (Fin.last _) γ.param_last)

/-- The operators are compatible with a simplicial map in the base direction. -/
theorem higherPrism_pullback_base [Coeff R] {S' : SSet.{u}} (f : S' ⟶ S) (τ : X _⦋q⦌)
    (c : Cochain (S ⊗ X) R) :
    higherPrism S' R τ (pullback R (f ▷ X) c) = pullback R f (higherPrism S R τ c) := by
  ext p σ
  refine Fintype.sum_congr _ _ fun γ => congrArg ((-1 : ℤ) ^ γ.inv • ·) ?_
  exact congrArg (fun s => c.val (p + q) (s, X.map γ.param.op τ)) (f.naturality_apply γ.base.op σ)

/-- The operators are compatible with a simplicial map in the parameter direction. In
particular the operator of `τ` is the operator of the top simplex of a standard simplex, applied
to the restriction of the cochain along the map classifying `τ`. -/
theorem higherPrism_pullback_parameter [Coeff R] {X' : SSet.{u}} (f : X ⟶ X') (τ : X _⦋q⦌)
    (c : Cochain (S ⊗ X') R) :
    higherPrism S R τ (pullback R (S ◁ f) c) = higherPrism S R (f.app _ τ) c := by
  ext p σ
  refine Fintype.sum_congr _ _ fun γ => congrArg ((-1 : ℤ) ^ γ.inv • ·) ?_
  exact congrArg (fun t => c.val (p + q) (S.map γ.base.op σ, t)) (f.naturality_apply γ.param.op τ)

/-! ## Restriction to a vertex -/

/-- The inclusion of `S` into the product `S ⊗ X` over a vertex of `X`. -/
def atVertex (S : SSet.{u}) (v : X _⦋0⦌) : S ⟶ S ⊗ X :=
  CartesianMonoidalCategory.lift (𝟙 S) (SSet.const v)

/-- In parameter dimension zero the operator is the restriction to the vertex. -/
theorem higherPrism_vertex [Coeff R] (v : X _⦋0⦌) (c : Cochain (S ⊗ X) R) :
    higherPrism S R v c = pullback R (atVertex S v) c := by
  ext p σ
  rw [higherPrism_val, Fintype.sum_unique, ShufflePath.inv_of_zero, pow_zero, one_smul,
    ShufflePath.base_of_zero, SimplexCategory.isTerminalZero.hom_ext
      (ShufflePath.param _) (SimplexCategory.const ⦋p⦌ ⦋0⦌ 0)]
  exact congrArg (fun s => c.val p (s, X.map (SimplexCategory.const ⦋p⦌ ⦋0⦌ 0).op v))
    (map_id_apply S σ)

/-- The operator of a vertex preserves the unit. -/
theorem higherPrism_vertex_one [Coeff R] (v : X _⦋0⦌) :
    higherPrism S R v (1 : Cochain (S ⊗ X) R) = 1 := by
  rw [higherPrism_vertex, map_one]

/-! ## Cochains on sequences of points of the grid -/

/-- The sequence of points of the grid `[q] × [p]` given by two order-preserving maps. -/
private def gridSeq (a : ⦋n⦌ ⟶ ⦋q⦌) (b : ⦋n⦌ ⟶ ⦋p⦌) : List (Fin (q + 1) × Fin (p + 1)) :=
  List.ofFn fun k : Fin (n + 1) => (a.toOrderHom k, b.toOrderHom k)

private theorem gridSeq_inj {m : ℕ} {a : ⦋n⦌ ⟶ ⦋q⦌} {b : ⦋n⦌ ⟶ ⦋p⦌} {a' : ⦋m⦌ ⟶ ⦋q⦌}
    {b' : ⦋m⦌ ⟶ ⦋p⦌} (h : gridSeq a b = gridSeq a' b') :
    (⟨n, a, b⟩ : (n : ℕ) × (⦋n⦌ ⟶ ⦋q⦌) × (⦋n⦌ ⟶ ⦋p⦌)) = ⟨m, a', b'⟩ := by
  have hl := congrArg List.length h
  simp only [gridSeq, List.length_ofFn] at hl
  obtain rfl : n = m := by omega
  have hf := List.ofFn_injective h
  have ha : a = a' := by
    ext k
    exact congrArg (fun z => (Prod.fst z).val) (congrFun hf k)
  have hb : b = b' := by
    ext k
    exact congrArg (fun z => (Prod.snd z).val) (congrFun hf k)
  rw [ha, hb]

open Classical in
/-- The values of a cochain on the simplices of `S ⊗ X` obtained from `σ` and `τ`, as a function
of the sequence of points of the grid. It is zero on sequences which do not come from a pair of
order-preserving maps. -/
private noncomputable def gridValue (c : Cochain (S ⊗ X) R) (σ : S _⦋p⦌) (τ : X _⦋q⦌)
    (l : List (Fin (q + 1) × Fin (p + 1))) : R :=
  if h : ∃ z : (n : ℕ) × (⦋n⦌ ⟶ ⦋q⦌) × (⦋n⦌ ⟶ ⦋p⦌), gridSeq z.2.1 z.2.2 = l then
    c.val h.choose.1 (S.map h.choose.2.2.op σ, X.map h.choose.2.1.op τ)
  else 0

private theorem gridValue_gridSeq (c : Cochain (S ⊗ X) R) (σ : S _⦋p⦌) (τ : X _⦋q⦌)
    (a : ⦋n⦌ ⟶ ⦋q⦌) (b : ⦋n⦌ ⟶ ⦋p⦌) :
    gridValue c σ τ (gridSeq a b) = c.val n (S.map b.op σ, X.map a.op τ) := by
  have h : ∃ z : (n : ℕ) × (⦋n⦌ ⟶ ⦋q⦌) × (⦋n⦌ ⟶ ⦋p⦌), gridSeq z.2.1 z.2.2 = gridSeq a b :=
    ⟨⟨n, a, b⟩, rfl⟩
  rw [gridValue, dite_eq_left h]
  exact congrArg (fun z : (n : ℕ) × (⦋n⦌ ⟶ ⦋q⦌) × (⦋n⦌ ⟶ ⦋p⦌) =>
    c.val z.1 (S.map z.2.2.op σ, X.map z.2.1.op τ)) (gridSeq_inj h.choose_spec)

/-- The shuffles of the images of two order-preserving maps give the operator for the
corresponding simplices of `X` and `S`. -/
private theorem shuffleSum_gridValue {a b : ℕ} (c : Cochain (S ⊗ X) R) (σ : S _⦋p⦌)
    (τ : X _⦋q⦌) (f : ⦋a⦌ ⟶ ⦋q⦌) (g : ⦋b⦌ ⟶ ⦋p⦌) :
    shuffleSum (gridValue c σ τ) (List.ofFn fun k : Fin (a + 1) => f.toOrderHom k)
      (List.ofFn fun k : Fin (b + 1) => g.toOrderHom k) =
      (higherPrism S R (X.map f.op τ) c).val b (S.map g.op σ) := by
  rw [shuffleSum_ofFn, higherPrism_val]
  refine Fintype.sum_congr _ _ fun γ => congrArg ((-1 : ℤ) ^ γ.inv • ·) ?_
  refine (gridValue_gridSeq c σ τ (γ.param ≫ f) (γ.base ≫ g)).trans ?_
  simp only [op_comp, Functor.map_comp, types_comp_apply]

private theorem higherPrism_eq_shuffleSum (c : Cochain (S ⊗ X) R) (σ : S _⦋p⦌) (τ : X _⦋q⦌) :
    (higherPrism S R τ c).val p σ =
      shuffleSum (gridValue c σ τ) (List.ofFn fun k => k) (List.ofFn fun k => k) := by
  have h := shuffleSum_gridValue c σ τ (𝟙 ⦋q⦌) (𝟙 ⦋p⦌)
  simp only [map_id_apply] at h
  exact h.symm

/-- Evaluation at a simplex is additive. -/
private def evalHom (y : S _⦋n⦌) : Cochain S R →+ R where
  toFun c := c.val n y
  map_zero' := rfl
  map_add' _ _ := rfl

/-! ## The inner differential -/

/-- The inner faces of a simplex of `S ⊗ X` delete interior points of the sequence. -/
private theorem gridValue_differential (c : Cochain (S ⊗ X) R) (σ : S _⦋p⦌) (τ : X _⦋q⦌)
    (a : ⦋n⦌ ⟶ ⦋q⦌) (b : ⦋n⦌ ⟶ ⦋p⦌) :
    gridValue (differential c) σ τ (gridSeq a b) =
      innerFaces (gridValue c σ τ) (gridSeq a b) := by
  rw [gridValue_gridSeq]
  cases n with
  | zero =>
    rw [gridSeq, innerFaces_ofFn_one, differential_zero]
    rfl
  | succ n =>
    rw [gridSeq, innerFaces_ofFn, differential_succ]
    refine congrArg inner (funext fun i => ?_)
    refine Eq.trans ?_ (gridValue_gridSeq c σ τ (SimplexCategory.δ i.castSucc.succ ≫ a)
      (SimplexCategory.δ i.castSucc.succ ≫ b)).symm
    simp only [op_comp, Functor.map_comp, types_comp_apply]
    rfl

/-- The boundary identity for shuffles, before the inner faces of `τ` are written out. -/
private theorem higherPrism_differential_val (c : Cochain (S ⊗ X) R) (σ : S _⦋p⦌)
    (τ : X _⦋q⦌) :
    (higherPrism S R τ (differential c)).val p σ =
      innerFaces (fun x => shuffleSum (gridValue c σ τ) x (List.ofFn fun k => k))
          (List.ofFn fun k : Fin (q + 1) => k) +
        (-1 : ℤ) ^ q • (differential (higherPrism S R τ c)).val p σ := by
  have h : (higherPrism S R τ (differential c)).val p σ =
      shuffleSum (innerFaces (gridValue c σ τ)) (List.ofFn fun k => k) (List.ofFn fun k => k) := by
    rw [higherPrism_eq_shuffleSum, shuffleSum_ofFn, shuffleSum_ofFn]
    exact Fintype.sum_congr _ _ fun γ =>
      congrArg _ (gridValue_differential c σ τ γ.param γ.base)
  rw [h, shuffleSum_innerFaces, List.length_ofFn, Nat.add_sub_cancel]
  congr 2
  cases p with
  | zero =>
    rw [innerFaces_ofFn_one, differential_zero]
    rfl
  | succ p =>
    rw [innerFaces_ofFn, differential_succ]
    refine congrArg inner (funext fun i => ?_)
    have hs := shuffleSum_gridValue c σ τ (𝟙 ⦋q⦌) (SimplexCategory.δ i.castSucc.succ)
    simp only [map_id_apply] at hs
    exact hs

/-- The operator of a vertex commutes with the inner differentials. -/
theorem higherPrism_vertex_differential (v : X _⦋0⦌) (c : Cochain (S ⊗ X) R) :
    higherPrism S R v (differential c) = differential (higherPrism S R v c) := by
  ext p σ
  rw [higherPrism_differential_val, innerFaces_ofFn_one, zero_add, pow_zero, one_smul]

/-- The operator of `τ` applied to the inner differential of a cochain. Let `Q = q + 1` be the
dimension of `τ`. The identity is `P_τ (δ c) = ∑ (-1)^i P_{d_i τ} c + (-1)^Q δ (P_τ c)`, where the
sum runs over the inner faces `0 < i < Q`. This is the first identity of Lemma 9.8, multiplied by
`(-1)^(Q + 1)` and solved for `P_τ (δ c)`. The index `i : Fin q` in the statement belongs to the
face without the vertex `i + 1`, and the sign `(-1)^(i + 1)` is contained in `Prism.inner`.
In the proof the faces of a path which cut a corner cancel in pairs, and the remaining inner faces
of `σ` give the differential of the image. -/
theorem higherPrism_differential (τ : X _⦋q + 1⦌) (c : Cochain (S ⊗ X) R) :
    higherPrism S R τ (differential c) =
      inner (fun i : Fin q => higherPrism S R (X.δ i.castSucc.succ τ) c) +
        (-1 : ℤ) ^ (q + 1) • differential (higherPrism S R τ c) := by
  ext p σ
  rw [higherPrism_differential_val, innerFaces_ofFn, Cochain.add_val, Cochain.smul_val]
  congr 1
  change _ = evalHom σ _
  rw [inner, inner, map_sum]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [map_zsmul]
  congr 1
  have hs := shuffleSum_gridValue c σ τ (SimplexCategory.δ i.castSucc.succ) (𝟙 ⦋p⦌)
  simp only [map_id_apply] at hs
  exact hs

/-! ## The product -/

variable [Coeff R] {m : ℤ} {x : Cochain (S ⊗ X) R}

/-- The product rule. If `x` has the total degree `m`, then
`P_τ (x y) = ∑ (-1)^(b (m - a)) P_{τ[0,…,a]} x ⋅ P_{τ[a,…,q]} y`, where the sum runs over
`a + b = q`. The cochain `y` need not be homogeneous. A shuffle path with a cut into pieces with
`a` and `b` parameter steps is a pair of shorter paths. The first path belongs to the face of `τ`
on the vertices `0, …, a` and the second one to the face on the vertices `a, …, q`. -/
theorem higherPrism_mul (τ : X _⦋q⦌) (hx : x ∈ grade (S ⊗ X) R m) (y : Cochain (S ⊗ X) R) :
    higherPrism S R τ (x * y) = splits q fun a b h => koszul (b * (m - a)) •
      (higherPrism S R (slice 0 a (by omega) τ) x * higherPrism S R (slice a b h.le τ) y) := by
  ext p σ
  let κ (i j : ℕ) : ℤ := koszul ((m - i) * j)
  let ψ (l₁ l₂ : List (Fin (q + 1) × Fin (p + 1))) : R :=
    κ (l₁.length - 1) (l₂.length - 1) • (gridValue x σ τ l₁ * gridValue y σ τ l₂)
  -- The Alexander–Whitney product cuts the sequence of points in all possible ways.
  have cut {n : ℕ} (a : ⦋n⦌ ⟶ ⦋q⦌) (b : ⦋n⦌ ⟶ ⦋p⦌) :
      gridValue (x * y) σ τ (gridSeq a b) = cutSum ψ (gridSeq a b) := by
    rw [gridValue_gridSeq, Cochain.mul_val_homogeneous hx, gridSeq, cutSum_ofFn]
    refine splits_congr fun i j h => ?_
    have h₁ := gridValue_gridSeq x σ τ (sliceMap 0 i (by omega) ≫ a) (sliceMap 0 i (by omega) ≫ b)
    have h₂ := gridValue_gridSeq y σ τ (sliceMap i j h.le ≫ a) (sliceMap i j h.le ≫ b)
    simp only [op_comp, Functor.map_comp, types_comp_apply] at h₁ h₂
    simp only [ψ, List.length_ofFn, Nat.add_sub_cancel]
    exact congrArg₂ (fun s t : R => koszul ((m - i) * j) • (s * t)) h₁.symm h₂.symm
  have total : (higherPrism S R τ (x * y)).val p σ =
      shuffleSum (cutSum ψ) (List.ofFn fun k => k) (List.ofFn fun k => k) := by
    rw [higherPrism_eq_shuffleSum, shuffleSum_ofFn, shuffleSum_ofFn]
    exact Fintype.sum_congr _ _ fun γ => congrArg _ (cut γ.param γ.base)
  rw [total, shuffleSum_cutSum, cutSum_ofFn]
  change _ = evalHom σ _
  rw [map_splits]
  refine splits_congr fun a b h => ?_
  rw [cutSum_ofFn, map_zsmul]
  change _ = _ • (higherPrism S R _ x * higherPrism S R _ y).val p σ
  rw [Cochain.mul_val_homogeneous (higherPrism_mem _ hx), smul_splits]
  refine splits_congr fun p₀ p₁ h' => ?_
  rw [shuffleSum_mul κ (gridValue x σ τ) (gridValue y σ τ), shuffleSum_gridValue,
    shuffleSum_gridValue]
  simp only [List.length_ofFn, Nat.add_sub_cancel, κ]
  -- The sign of the inversions across the cut turns one Koszul sign into the other.
  rw [show a + 1 + (p₀ + 1) - 2 = a + p₀ by omega, show b + 1 + (p₁ + 1) - 2 = b + p₁ by omega,
    cochainProduct, smul_smul, smul_smul, ← koszul_natCast, ← koszul_add, ← koszul_add,
    show ((b * p₀ : ℕ) : ℤ) + (m - (a + p₀ : ℕ)) * (b + p₁ : ℕ) =
      b * (m - a) + (m - a - p₀) * p₁ by push_cast; ring]
  rfl

/-! ## The higher prisms of a product -/

/-- The identities of Lemma 9.8 for cochains with values in the fixed ring `R`. The shuffle
operators from the total cochains of `S ⊗ X` to the total cochains of `S` satisfy all identities
required in `HigherCoherence.Prisms`, for the inner differentials and the Alexander–Whitney
products of the two cochain algebras. -/
def higherPrisms (S X : SSet.{u}) (R : Type*) [Ring R] [Coeff R] :
    HigherCoherence.Prisms X (algebra (S ⊗ X) R) (algebra S R) where
  P τ := higherPrism S R τ
  shift τ _ _ hx := higherPrism_mem τ hx
  vertex v _ c _ := (higherPrism_vertex_differential v c).symm
  differential {q} τ _ c _ := by
    change differential (higherPrism S R τ c) -
      koszul (q + 1 : ℕ) • higherPrism S R τ (differential c) = _
    rw [higherPrism_differential, smul_add, koszul_natCast, smul_smul, ← mul_pow, neg_mul_neg,
      one_mul, one_pow, one_smul, sub_add_cancel_right, koszul_add_one, neg_smul,
      ← Nat.cast_succ, koszul_natCast]
  product τ _ _ _ y hx _ := higherPrism_mul τ hx y

/-- The operators of `higherPrisms` are the signed sums over the shuffle paths. -/
theorem higherPrisms_val (τ : X _⦋q⦌) (c : Cochain (S ⊗ X) R) (p : ℕ) (σ : S _⦋p⦌) :
    ((higherPrisms S X R).P τ c).val p σ = ∑ γ : ShufflePath q p,
      (-1 : ℤ) ^ γ.inv • c.val (p + q) (S.map γ.base.op σ, X.map γ.param.op τ) := rfl

end GlobalResolutions.Raw
