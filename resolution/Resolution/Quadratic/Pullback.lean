module

public import Resolution.Quadratic.Maps
public import Resolution.Quadratic.Sections

/-!
# Pull-back of the exterior dg model

A map `(z, y) ↦ (θ z, g(z) y)` of trivial bundles, whose matrices `g(z)` are invertible, pulls back
functions, sections and forms. The operations of Proposition 9.3 for a family of forms and for its
pull-back correspond to each other. Special cases are the restriction to a smaller parameter set or
to a single fibre, the change of a chart of the parameter manifold, and the change of the frame.
-/

@[expose] public section

noncomputable section

open MvPolynomial TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

/-- The composition of smooth functions with a smooth map between open sets. -/
def compSmooth {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {U : Opens X} {U' : Opens Y} (q : X → Y) (smooth : ContDiffOn ℝ ∞ q U)
    (maps : ∀ x ∈ U, q x ∈ U') : smoothOn U' →ₐ[ℝ] smoothOn U where
  toFun f := ⟨fun x ↦ f.1 ⟨q x, maps x x.2⟩, by
    obtain ⟨g, hg, e⟩ := f.2
    exact ⟨g ∘ q, hg.comp smooth maps, fun x ↦ e ⟨q x, maps x x.2⟩⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {V : Opens E} {V' : Opens E'} {n : ℕ} {U : Opens (E × Coord n)}
  {U' : Opens (E' × Coord n)}

/-- The map of trivial bundles over `θ` that is given by the matrix `g` on the fibres. Outside `V'`
the entries of `g` are replaced by zero. -/
def bundleMap (θ : E' → E) (g : Matrix (Fin n) (Fin n) (smoothOn V')) (x : E' × Coord n) :
    E × Coord n :=
  (θ x.1, fun i ↦ ∑ j, extend (g i j).1 x.1 * x.2 j)

variable {θ : E' → E} {g h : Matrix (Fin n) (Fin n) (smoothOn V')}

theorem contDiffOn_bundleMap (hθ : ContDiffOn ℝ ∞ θ V') (hU' : ∀ x ∈ U', x.1 ∈ V') :
    ContDiffOn ℝ ∞ (bundleMap θ g) U' := by
  refine (hθ.comp contDiffOn_fst hU').prodMk (contDiffOn_pi.mpr fun i ↦ .sum fun j _ ↦ ?_)
  exact ((contDiffOn_extend (g i j)).comp contDiffOn_fst hU').mul
    ((contDiff_pi.mp contDiff_snd j).contDiffOn)

/-- The pull-back of the functions along a map of trivial bundles. -/
def pullFunction (hθ : ContDiffOn ℝ ∞ θ V') (hU' : ∀ x ∈ U', x.1 ∈ V')
    (maps : ∀ x ∈ U', bundleMap θ g x ∈ U) : smoothOn U →ₐ[ℝ] smoothOn U' :=
  compSmooth (bundleMap θ g) (contDiffOn_bundleMap hθ hU') maps

/-- The components of a section are composed with a map of trivial bundles and multiplied by a
matrix `h`. If `h` is the inverse of the matrix `g` of the map, then this is the pull-back of
sections in the frames (`isMap_pullVector`). -/
def pullVector (hθ : ContDiffOn ℝ ∞ θ V') (hU' : ∀ x ∈ U', x.1 ∈ V')
    (maps : ∀ x ∈ U', bundleMap θ g x ∈ U) (h : Matrix (Fin n) (Fin n) (smoothOn V')) :
    (Fin n → smoothOn U) →ₛₗ[(pullFunction hθ hU' maps : smoothOn U →+* smoothOn U')]
      (Fin n → smoothOn U') where
  toFun v := (h.map fun a ↦ toSmooth hU' (C a)) *ᵥ fun i ↦ pullFunction hθ hU' maps (v i)
  map_add' v w := by
    rw [← Matrix.mulVec_add]
    exact congrArg _ (funext fun i ↦ map_add _ _ _)
  map_smul' r v := by
    rw [← Matrix.mulVec_smul]
    exact congrArg _ (funext fun i ↦ map_mul _ _ _)

/-- The derivative of a function in the direction of the fibre, after the composition with a map of
trivial bundles. -/
private theorem directional_pullFunction (hθ : ContDiffOn ℝ ∞ θ V') (hU' : ∀ x ∈ U', x.1 ∈ V')
    (maps : ∀ x ∈ U', bundleMap θ g x ∈ U) (r : smoothOn U) (j : Fin n) :
    directional U' (0, Pi.single j 1) (pullFunction hθ hU' maps r) =
      ∑ l, toSmooth hU' (C (g l j)) *
        pullFunction hθ hU' maps (directional U (0, Pi.single l 1) r) := by
  refine Subtype.ext (funext fun x ↦ ?_)
  have smooth := ((contDiffOn_bundleMap (g := g) hθ hU').contDiffAt
    (U'.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  -- the derivative of the map in the direction of the fibre is a column of the matrix
  have column : fderiv ℝ (bundleMap θ g) x (0, Pi.single j 1) =
      (0, fun i ↦ extend (g i j).1 x.1.1) := by
    have line : HasDerivAt
        (fun t : ℝ ↦ (x : E' × Coord n) + t • ((0, Pi.single j 1) : E' × Coord n))
        (0, Pi.single j 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, Pi.single j 1) : E' × Coord n)).const_add
        (x : E' × Coord n)
    have first := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := bundleMap θ g)
      (l' := fderiv ℝ (bundleMap θ g) x) (by simpa using smooth.hasFDerivAt) line
    refine first.unique ?_
    have affine : (bundleMap θ g ∘ fun t : ℝ ↦ (x : E' × Coord n) + t • ((0, Pi.single j 1) :
        E' × Coord n)) = fun t ↦ bundleMap θ g x + t • ((0, fun i ↦ extend (g i j).1 x.1.1) :
          E × Coord n) := by
      funext t
      refine Prod.ext (by simp [bundleMap]) (funext fun i ↦ ?_)
      simp [bundleMap, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_comm]
    rw [affine]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, fun i ↦ extend (g i j).1 x.1.1) :
      E × Coord n)).const_add (bundleMap θ g x)
  have pulled (z : U') : (extend r.1 ∘ bundleMap θ g) z = (pullFunction hθ hU' maps r).1 z :=
    extend_of_mem r.1 (maps z z.2)
  have outer : DifferentiableAt ℝ (extend r.1) (bundleMap θ g x) :=
    differentiableAt_extend r ⟨_, maps x x.2⟩
  rw [directional_apply _ pulled, fderiv_comp _ outer smooth, ContinuousLinearMap.comp_apply,
    column, vertical_eq_sum, map_sum]
  refine Eq.trans ?_ (map_sum (evalAt x : smoothOn U' →+* ℝ) _ _).symm
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul]
  change extend (g l j).1 x.1.1 * _ = value (C (g l j)) (x : E' × Coord n) * _
  rw [value_C _ (hU' x x.2), extend_of_mem _ (hU' x x.2)]
  rfl

variable {B : Matrix (Fin n) (Fin n) (smoothOn V)} {B' : Matrix (Fin n) (Fin n) (smoothOn V')}

/-- **Naturality of the exterior dg model.** Let `(z, y) ↦ (θ z, g(z) y)` be a map of trivial
bundles with invertible matrices `g(z)`, and let the family `B'` be the pull-back of `B`. Then the
pull-back of functions and sections is compatible with the data of the two families, and so with the
operations of Proposition 9.3 (`QuadraticData.IsMap.algebroid`). -/
theorem isMap_pullVector (sym : B.IsSymm) (sym' : B'.IsSymm) (hU : ∀ x ∈ U, x.1 ∈ V)
    (hU' : ∀ x ∈ U', x.1 ∈ V') (hθ : ContDiffOn ℝ ∞ θ V')
    (maps : ∀ x ∈ U', bundleMap θ g x ∈ U) (hg : g * h = 1)
    (form : ∀ (s : V') (hs : θ s ∈ V), B'.map (evalAt s) =
      (g.map (evalAt s))ᵀ * B.map (evalAt ⟨θ s, hs⟩) * g.map (evalAt s)) :
    (quadraticDataOn sym hU).IsMap (quadraticDataOn sym' hU') (pullVector hθ hU' maps h) := by
  let c : smoothOn V' →+* smoothOn U' := (toSmooth hU' : Poly V' n →+* smoothOn U').comp C
  let φ : smoothOn U →ₐ[ℝ] smoothOn U' := pullFunction hθ hU' maps
  have unit (k : Fin n) (i : Fin n) :
      pullVector hθ hU' maps h (Pi.single k 1) i = c (h i k) := by
    change ∑ j, c (h i j) * φ ((Pi.single k 1 : Fin n → smoothOn U) j) = _
    refine (Finset.sum_eq_single k (fun j _ hj ↦ ?_) (by simp)).trans ?_
    · rw [Pi.single_eq_of_ne hj, map_zero, mul_zero]
    · rw [Pi.single_eq_same, map_one, mul_one]
  have inverse : g.map c * h.map c = 1 := by
    rw [← Matrix.map_mul, hg, Matrix.map_one _ (map_zero c) (map_one c)]
  -- the values of the constant polynomials
  have constant (a : smoothOn V') (x : U') : (c a).1 x = a.1 ⟨x.1.1, hU' x x.2⟩ :=
    value_C a (hU' x x.2)
  refine ⟨?_, fun k l ↦ ?_, fun k r ↦ ?_, fun i k j ↦ ?_⟩
  · have coordinate : (fun i ↦ φ (toSmooth hU (X i))) =
        g.map c *ᵥ fun i ↦ toSmooth hU' (X i) := by
      refine funext fun i ↦ Subtype.ext (funext fun x ↦ ?_)
      refine Eq.trans ?_ (map_sum (evalAt x : smoothOn U' →+* ℝ) _ _).symm
      have X_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E}
          {z : E × Coord n} (hz : z.1 ∈ V) (i : Fin n) : value (X i : Poly V n) z = z.2 i := by
        rw [value_of_mem _ hz, fibre, map_X, eval_X]
      refine (X_apply (hU _ (maps x x.2)) i).trans ?_
      change ∑ j, extend (g i j).1 x.1.1 * x.1.2 j = _
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine congrArg₂ (· * ·) ?_ (X_apply (hU' x x.2) j).symm
      exact (extend_of_mem _ (hU' x x.2)).trans (constant _ x).symm
    change h.map c *ᵥ (fun i ↦ φ (toSmooth hU (X i))) = _
    rw [coordinate, Matrix.mulVec_mulVec, mul_eq_one_comm.mp inverse, Matrix.one_mulVec]
    rfl
  · let b : Matrix (Fin n) (Fin n) (smoothOn U') := B.map fun a ↦ φ (toSmooth hU (C a))
    have pulled : B'.map c = (g.map c)ᵀ * b * g.map c := by
      refine Matrix.ext fun i j ↦ Subtype.ext (funext fun x ↦ ?_)
      have hs : θ x.1.1 ∈ V := hU _ (maps x x.2)
      have value (M : Matrix (Fin n) (Fin n) (smoothOn U')) :
          (M i j).1 x = (M.map (evalAt x)) i j := rfl
      have map (M : Matrix (Fin n) (Fin n) (smoothOn V')) :
          (M.map c).map (evalAt x) = M.map (evalAt ⟨x.1.1, hU' x x.2⟩) :=
        Matrix.ext fun i j ↦ constant (M i j) x
      have base : b.map (evalAt x) = B.map (evalAt ⟨θ x.1.1, hs⟩) :=
        Matrix.ext fun i j ↦ value_C (B i j) hs
      rw [value, value, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, map, map, base,
        form _ hs]
    have column (k : Fin n) : pullVector hθ hU' maps h (Pi.single k 1) = (h.map c).col k :=
      funext (unit k)
    have entry : (h.map c)ᵀ * B'.map c * h.map c = b := by
      rw [pulled]
      calc (h.map c)ᵀ * ((g.map c)ᵀ * b * g.map c) * h.map c =
          (g.map c * h.map c)ᵀ * b * (g.map c * h.map c) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = b := by rw [inverse, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    refine (congrFun₂ entry k l).symm.trans ?_
    rw [column, column, Matrix.mul_assoc]
    rfl
  · refine Eq.trans ?_ (QuadraticData.field_apply _ _ _).symm
    change φ (directional U (0, Pi.single k 1) r) =
      ∑ j, pullVector hθ hU' maps h (Pi.single k 1) j * directional U' (0, Pi.single j 1) (φ r)
    simp only [unit, φ, directional_pullFunction, Finset.mul_sum]
    rw [Finset.sum_comm]
    have entry (l : Fin n) : ∑ j, c (h j k) * c (g l j) = if l = k then 1 else 0 := by
      have := congrFun₂ inverse l k
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have (l : Fin n) : ∑ j, c (h j k) * (toSmooth hU' (C (g l j)) *
        pullFunction hθ hU' maps (directional U (0, Pi.single l 1) r)) =
          (if l = k then 1 else 0) * φ (directional U (0, Pi.single l 1) r) := by
      rw [← entry, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
    simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  · rw [unit]
    exact directional_toSmooth_C hU' (h j k) _

end Resolution
