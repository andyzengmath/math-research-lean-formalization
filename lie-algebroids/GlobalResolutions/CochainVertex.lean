module

public import GlobalResolutions.CochainSimplex
public import GlobalResolutions.CohesiveAugmentation
public import GlobalResolutions.SmoothSimplices

/-!
# Vertices and constant simplices of a dg algebra

Let `𝓒` be a commutative dg algebra without elements of negative degree whose elements of degree
zero are the smooth functions on `N` (`HolFol.Cdga.Functions.IsConnected`). For example, `𝓒` is the
Chevalley–Eilenberg algebra of an `L∞`-algebroid `E` over `N` such that `E[1]` lies in negative
degrees. Then the component of degree zero is a homomorphism of dg algebras `ε : 𝓒 → C^∞(N)`, the
augmentation.

The forms along the zero-dimensional simplex are functions of degree zero. So a zero-dimensional
simplex of `𝓒` over `P` maps the elements of positive degree to zero, and it is given by its base
map, which is a smooth map from `P` to `N`.

A smooth map `y : P → N` also gives a simplex of each dimension `p`, which is constant along `Δ^p`.
Its base map is `(x, t) ↦ y x`, and its homomorphism is the composition of the augmentation with the
pull-back of functions along `y`. This is the simplex which one obtains from the vertex `y` with the
map from `Δ^p` to the point.

## Main definitions

* `CochainSimplex.constant`: the constant simplices.
* `CochainSimplex.vertexEquiv`: the vertices are the smooth maps to `N`.

## Main results

* `CochainSimplex.existsUnique_vertex`: each smooth map to `N` is the base map of exactly one
  vertex.
* `CochainSimplex.pullback_vertex`: the pull-back of a vertex along the map to the point is the
  constant simplex.
* `CochainSimplex.eq_pullback_vertex_iff`: the characterization of the constant simplices by the
  base map and the augmentation.
* `CochainSimplex.pullback_constant`, `CochainSimplex.change_constant`,
  `CochainSimplex.comp_constant`: the operations on simplices preserve the constant simplices.
-/

@[expose] public section

open HolFol Set
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners ℝ F H}
  {P : Set X} {R : Set Y} {p q : ℕ}

/-! ### Maps which are constant along the simplex -/

namespace Bar.MCFunctions

/-- A smooth map on `P × Δ^0` gives a smooth map on `P × Δ^p` which is constant along `Δ^p`. -/
theorem Joint.constant {σ : P → ordered 0 → N} (h : Joint I σ) (p : ℕ) :
    Joint I fun x (_ : ordered p) => σ x center := by
  intro x t
  obtain ⟨W, u, ho, hm, hu, he⟩ := h.simplex (p := 0) (q := p)
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) x t
  exact ⟨W, u, ho, hm, hu, fun y s hs =>
    (congrArg (σ y) (Subsingleton.elim _ _)).trans (he y s hs)⟩

/-- If a smooth map on `P × Δ^p` is constant along the simplex, then the differential along the
simplex vanishes on the pull-backs of functions. -/
theorem d_functions_of_constant {y : P → N} (h : Joint I fun x (_ : ordered p) => y x)
    (b : C^∞⟮I, N; ℝ⟯) : ScalarFamily.d P p ((functions h).hom b) = 0 := by
  have h₀ : Joint I fun x (_ : ordered 0) => y x :=
    h.simplex (p := p) (q := 0) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
  have hd := d_functions_pullback h₀ (q := p)
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) b
  rw [ScalarFamily.d_dimension_zero, map_zero] at hd
  exact hd

end Bar.MCFunctions

/-! ### Constant simplices -/

namespace CE.CochainSimplex

variable {C D : Type*} [Ring C] [Algebra ℝ C] [Ring D] [Algebra ℝ D] {𝓒 : Cdga ℝ C} {𝓓 : Cdga ℝ D}
  {f : 𝓒.Functions C^∞⟮I, N; ℝ⟯} {g : 𝓓.Functions C^∞⟮I, N; ℝ⟯} (hf : f.IsConnected)
  (hg : g.IsConnected)

section Constant

variable {y : P → N} (h : Joint I fun x (_ : ordered p) => y x)

/-- **The constant simplex at a smooth map `y : P → N`.** Its base map is `(x, t) ↦ y x`. Its
homomorphism sends an element of `𝓒` to its component of degree zero, which is a function on `N`,
and then to the pull-back of this function along `y`. -/
def constant : CochainSimplex f P p where
  base x _ := y x
  joint := h
  map :=
    { toAlgHom := (functions h).hom.comp hf.augmentation
      map_mem := fun {n c} hc => by
        change (functions h).hom (hf.augmentation c) ∈ ScalarFamily.part P p n
        rcases eq_or_ne n 0 with rfl | hn
        · exact pullFunction_mem h _
        · rw [hf.augmentation_of_mem hn hc, map_zero]
          exact zero_mem _
      map_d := fun c => by
        change (functions h).hom (hf.augmentation (𝓒.d c)) =
          ScalarFamily.d P p ((functions h).hom (hf.augmentation c))
        rw [hf.augmentation_d, map_zero, d_functions_of_constant] }
  map_functions b := congrArg (functions h).hom (hf.augmentation_functions b)

@[simp] theorem constant_base (x : P) (t : ordered p) : (constant hf h).base x t = y x := rfl

theorem constant_map_apply (c : C) :
    (constant hf h).map.toAlgHom c = (functions h).hom (hf.augmentation c) := rfl

/-- The value of the homomorphism of the constant simplex at `y` on an element `c` is the function
whose value at `(x, t)` is the value at `y x` of the component of degree zero of `c`. -/
theorem point_constant_map (c : C) (x : P) (t : ordered p) :
    (ScalarFamily.point x t).hom ((constant hf h).map.toAlgHom c) = hf.augmentation c (y x) :=
  point_functions h _ x t

/-- The pull-back of a constant simplex along a map of simplices is constant. -/
theorem pullback_constant (τ : SimplexMap p q) :
    (constant hf h).pullback τ = constant hf (p := q) (h.simplex τ) :=
  ext rfl (CdgaHom.ext fun c =>
    (congrArg (fun Φ => Φ.hom (hf.augmentation c)) (functions_pullback h τ)).symm)

/-- The change of the parameters of the constant simplex at `y` along `k` is the constant simplex at
`y ∘ k`. -/
theorem change_constant {k : Y → X} (hk : SmoothParameter k R P) :
    (constant hf h).change hk =
      constant hf (y := fun z : R => y ⟨k z, hk.maps z.property⟩) (h.change hk) :=
  ext rfl (CdgaHom.ext fun c =>
    (congrArg (fun Φ => Φ.hom (hf.augmentation c)) (functions_change h hk)).symm)

/-- A homomorphism of dg algebras which is the identity on functions sends constant simplices to
constant simplices. -/
theorem comp_constant (φ : CdgaHom 𝓓 𝓒) (hφ : φ.IsOver g f) :
    (constant hf h).comp φ hφ = constant hg h :=
  ext rfl (CdgaHom.ext fun c => congrArg (functions h).hom (hg.augmentation_map hf hφ c))

end Constant

/-! ### Vertices -/

/-- The homomorphism of a zero-dimensional simplex is the composition of the augmentation with the
pull-back of functions along the base map. In particular it is zero on the elements of positive
degree. -/
theorem vertex_map_apply (a : CochainSimplex f P 0) (c : C) :
    a.map.toAlgHom c = (functions a.joint).hom (hf.augmentation c) := by
  have hc := a.map.map_mem_positive (hf.sub_augmentation_mem c)
  have h0 : (ScalarFamily.cdga P 0).positive ≤ ⊥ := Cdga.positive_le.mpr fun n hn z hz =>
    (ScalarFamily.part_outside P 0 (.inr hn)).le hz
  rw [map_sub a.map.toAlgHom, a.map_functions] at hc
  exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp (h0 hc))

include hf in
/-- A zero-dimensional simplex is determined by its base map. -/
theorem vertex_ext {a b : CochainSimplex f P 0} (h : a.base = b.base) : a = b := by
  refine ext h (CdgaHom.ext fun c => ?_)
  obtain ⟨σ, hσ, Φ, hΦ⟩ := a
  obtain ⟨σ', hσ', Ψ, hΨ⟩ := b
  obtain rfl : σ = σ' := h
  exact (vertex_map_apply hf ⟨σ, hσ, Φ, hΦ⟩ c).trans (vertex_map_apply hf ⟨σ, hσ', Ψ, hΨ⟩ c).symm

/-- The vertex which belongs to a smooth map `P × Δ^0 → N`. -/
def vertexOfJoint {σ : P → ordered 0 → N} (h : Joint I σ) : CochainSimplex f P 0 where
  base := σ
  joint := h
  map := (constant hf (h.constant 0)).map
  map_functions b := ((constant hf (h.constant 0)).map_functions b).trans <| by
    refine congrArg (fun Φ => Φ.hom b) (functions_unique h _ fun b x t => ?_)
    exact (point_functions _ b x t).trans (congrArg (fun s => b (σ x s)) (Subsingleton.elim _ _))

@[simp] theorem vertexOfJoint_base {σ : P → ordered 0 → N} (h : Joint I σ) :
    (vertexOfJoint hf h).base = σ := rfl

include hf in
/-- Each smooth map `P × Δ^0 → N` is the base map of exactly one vertex. -/
theorem existsUnique_vertex {σ : P → ordered 0 → N} (h : Joint I σ) :
    ∃! a : CochainSimplex f P 0, a.base = σ :=
  ⟨vertexOfJoint hf h, rfl, fun _ ha => vertex_ext hf ha⟩

variable (P) in
/-- **The vertices are the smooth maps to `N`.** A zero-dimensional simplex of `𝓒` over `P` is
the same as a smooth map on `P × Δ^0`. -/
def vertexEquiv : CochainSimplex f P 0 ≃ {σ : P → ordered 0 → N // Joint I σ} where
  toFun a := ⟨a.base, a.joint⟩
  invFun σ := vertexOfJoint hf σ.property
  left_inv _ := vertex_ext hf rfl
  right_inv _ := rfl

/-- The pull-back of a vertex along the map from `Δ^p` to the point is the constant simplex at the
base map of the vertex. -/
theorem pullback_vertex (v : CochainSimplex f P 0) (τ : SimplexMap 0 p) :
    v.pullback τ = constant hf (v.joint.constant p) := by
  have hv : v = constant hf (v.joint.constant 0) := vertex_ext hf <|
    funext fun x => funext fun t => congrArg (v.base x) (Subsingleton.elim _ _)
  exact (congrArg (pullback · τ) hv).trans (pullback_constant hf _ τ)

/-- **The constant simplices.** A simplex `a` is the pull-back of a vertex `v` along the map from
`Δ^p` to the point if and only if its base map is `(x, t) ↦ y x`, where `y` is the base map of `v`,
and its homomorphism is the composition of the augmentation with the pull-back of functions along
`y`. -/
theorem eq_pullback_vertex_iff (v : CochainSimplex f P 0) (τ : SimplexMap 0 p)
    (a : CochainSimplex f P p) :
    a = v.pullback τ ↔ (∀ x t, a.base x t = v.base x center) ∧
      ∀ c, a.map.toAlgHom c = (functions (v.joint.constant p)).hom (hf.augmentation c) := by
  rw [pullback_vertex hf]
  constructor
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  · exact fun h => ext (funext fun x => funext fun t => h.1 x t) (CdgaHom.ext h.2)

end CE.CochainSimplex

end GlobalResolutions.Kernel
