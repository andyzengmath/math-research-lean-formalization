module

public import Resolution.Basic
public import Resolution.Quadratic.Maps

/-!
# Exterior elements with smooth coefficients as functions

Let `U` be an open subset of a normed space. An element of the exterior algebra of the free module
`C^∞(U)ⁿ` has a value in the exterior algebra of `ℝⁿ` at every point of `U`. It is determined by its
values. A function with values in the exterior algebra of `ℝⁿ` comes from such an element if and
only if its components are smooth.
-/

@[expose] public section

noncomputable section

open TopologicalSpace
open scoped ContDiff

namespace Resolution

/-- The exterior algebra of a finitely generated module is a finitely generated module. -/
instance finite_exteriorAlgebra {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] : Module.Finite R (ExteriorAlgebra R M) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  have := Module.Finite.of_basis (Pi.basisFun R (Fin n)).ExteriorAlgebra
  exact .of_surjective (ExteriorAlgebra.map f).toLinearMap
    (ExteriorAlgebra.map_surjective_iff.mpr hf)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Opens X} {n : ℕ}

/-- The value of a vector of smooth functions at a point. -/
def vectorAt (x : U) :
    (Fin n → smoothOn U) →ₛₗ[(evalAt x : smoothOn U →+* ℝ)] (Fin n → ℝ) where
  toFun v i := (v i).1 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (U) in
/-- A vector of real numbers as a vector of constant functions. -/
def constantVector : (Fin n → ℝ) →ₛₗ[algebraMap ℝ (smoothOn U)] (Fin n → smoothOn U) where
  toFun v i := algebraMap ℝ (smoothOn U) (v i)
  map_add' v w := funext fun i ↦ map_add _ (v i) (w i)
  map_smul' r v := funext fun i ↦ map_mul _ r (v i)

theorem constantVector_single (i : Fin n) :
    constantVector U (Pi.single i 1) = Pi.single i 1 := by
  funext j
  change algebraMap ℝ (smoothOn U) ((Pi.single i 1 : Fin n → ℝ) j) = _
  rw [Pi.single_apply, Pi.single_apply, apply_ite (algebraMap ℝ (smoothOn U)), map_one, map_zero]

/-- The value of an exterior element with smooth coefficients at a point. -/
def exteriorAt (x : U) :
    ExteriorAlgebra (smoothOn U) (Fin n → smoothOn U) →+* ExteriorAlgebra ℝ (Fin n → ℝ) :=
  exteriorHom (vectorAt x)

variable (U) in
/-- An element of the exterior algebra of `ℝⁿ` as an element with constant coefficients. -/
def constantExterior :
    ExteriorAlgebra ℝ (Fin n → ℝ) →+* ExteriorAlgebra (smoothOn U) (Fin n → smoothOn U) :=
  exteriorHom (constantVector U)

theorem exteriorAt_smul (x : U) (f : smoothOn U)
    (a : ExteriorAlgebra (smoothOn U) (Fin n → smoothOn U)) :
    exteriorAt x (f • a) = f.1 x • exteriorAt x a := exteriorHom_smul _ f a

theorem exteriorAt_ιMulti (x : U) {k : ℕ} (u : Fin k → Fin n → smoothOn U) :
    exteriorAt x (ExteriorAlgebra.ιMulti _ k u) =
      ExteriorAlgebra.ιMulti ℝ k fun i j ↦ (u i j).1 x := exteriorHom_ιMulti _ u

@[simp] theorem exteriorAt_constantExterior (x : U) (y : ExteriorAlgebra ℝ (Fin n → ℝ)) :
    exteriorAt x (constantExterior U y) = y := by
  induction y using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [constantExterior, exteriorHom_algebraMap, exteriorAt, exteriorHom_algebraMap]
    rfl
  | ι v =>
    rw [constantExterior, exteriorHom_ι, exteriorAt, exteriorHom_ι]
    rfl
  | mul y z hy hz => rw [RingHom.map_mul, RingHom.map_mul, hy, hz]
  | add y z hy hz => rw [RingHom.map_add, RingHom.map_add, hy, hz]

/-- The exterior elements with smooth coefficients are combinations of constant ones. -/
private theorem mem_span_constantExterior
    (a : ExteriorAlgebra (smoothOn U) (Fin n → smoothOn U)) :
    a ∈ Submodule.span (smoothOn U) (Set.range (constantExterior U)) := by
  have mem : a ∈ ⨆ i : ℕ, ⋀[smoothOn U]^i (Fin n → smoothOn U) := by
    rw [(DirectSum.Decomposition.isInternal
      fun i : ℕ ↦ ⋀[smoothOn U]^i (Fin n → smoothOn U)).submodule_iSup_eq_top]
    exact Submodule.mem_top
  refine (iSup_le fun k ↦ ?_ : ⨆ i : ℕ, ⋀[smoothOn U]^i (Fin n → smoothOn U) ≤ _) mem
  rw [← span_ιMulti_single, Submodule.span_le]
  rintro _ ⟨I, rfl⟩
  refine Submodule.subset_span ⟨ExteriorAlgebra.ιMulti ℝ k fun j ↦ Pi.single (I j) 1, ?_⟩
  rw [constantExterior, exteriorHom_ιMulti]
  exact congrArg _ (funext fun j ↦ constantVector_single (I j))

/-- An exterior element with smooth coefficients is a combination of the constant elements of a
basis. -/
private theorem exists_eq_sum_constantExterior {κ : Type} [Fintype κ]
    (b : Module.Basis κ ℝ (ExteriorAlgebra ℝ (Fin n → ℝ)))
    (a : ExteriorAlgebra (smoothOn U) (Fin n → smoothOn U)) :
    ∃ f : κ → smoothOn U, a = ∑ k, f k • constantExterior U (b k) := by
  have le : Submodule.span (smoothOn U) (Set.range (constantExterior U)) ≤
      Submodule.span (smoothOn U) (Set.range fun k ↦ constantExterior (n := n) U (b k)) := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    rw [← b.sum_repr y, map_sum]
    refine sum_mem fun k _ ↦ ?_
    rw [constantExterior, exteriorHom_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (le (mem_span_constantExterior a))
  exact ⟨f, hf.symm⟩

private theorem exteriorAt_sum {κ : Type} [Fintype κ] (x : U) (f : κ → smoothOn U)
    (b : κ → ExteriorAlgebra ℝ (Fin n → ℝ)) :
    exteriorAt x (∑ k, f k • constantExterior U (b k)) = ∑ k, (f k).1 x • b k := by
  refine (map_sum (exteriorAt x).toAddMonoidHom _ _).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  exact (exteriorAt_smul x (f k) _).trans (congrArg _ (exteriorAt_constantExterior x (b k)))

/-- An exterior element with smooth coefficients is determined by its values. -/
theorem exteriorAt_ext {a b : ExteriorAlgebra (smoothOn U) (Fin n → smoothOn U)}
    (h : ∀ x, exteriorAt x a = exteriorAt x b) : a = b := by
  let β := Module.finBasis ℝ (ExteriorAlgebra ℝ (Fin n → ℝ))
  obtain ⟨f, rfl⟩ := exists_eq_sum_constantExterior β a
  obtain ⟨g, rfl⟩ := exists_eq_sum_constantExterior β b
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (· • _) (Subtype.ext (funext fun x ↦ ?_))
  have := congrArg (β.repr · k) (h x)
  simpa only [exteriorAt_sum, β.repr_sum_self] using this

/-- The components of the values of an exterior element with smooth coefficients are smooth
functions. -/
theorem smooth_exteriorAt (a : ExteriorAlgebra (smoothOn U) (Fin n → smoothOn U))
    (ℓ : Module.Dual ℝ (ExteriorAlgebra ℝ (Fin n → ℝ))) :
    (fun x ↦ ℓ (exteriorAt x a)) ∈ smoothOn U := by
  let β := Module.finBasis ℝ (ExteriorAlgebra ℝ (Fin n → ℝ))
  obtain ⟨f, rfl⟩ := exists_eq_sum_constantExterior β a
  have : (fun x ↦ ℓ (exteriorAt x (∑ k, f k • constantExterior U (β k)))) =
      ∑ k, ℓ (β k) • (f k).1 := by
    funext x
    rw [exteriorAt_sum, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ (map_smul ℓ _ _).trans (mul_comm _ _)
  rw [this]
  exact sum_mem fun k _ ↦ Subalgebra.smul_mem _ (f k).2 _

/-- A function with values in a subspace `M` of the exterior algebra of `ℝⁿ` whose components are
smooth is given by an exterior element with smooth coefficients, which is a combination of constant
elements of `M`. -/
theorem exists_exteriorAt_eq {M : Submodule ℝ (ExteriorAlgebra ℝ (Fin n → ℝ))}
    {α : U → ExteriorAlgebra ℝ (Fin n → ℝ)} (mem : ∀ x, α x ∈ M)
    (smooth : ∀ ℓ : Module.Dual ℝ (ExteriorAlgebra ℝ (Fin n → ℝ)),
      (fun x ↦ ℓ (α x)) ∈ smoothOn U) :
    ∃ a ∈ Submodule.span (smoothOn U) (constantExterior U '' M), ∀ x, exteriorAt x a = α x := by
  let β := Module.finBasis ℝ M
  choose ℓ hℓ using fun k ↦ LinearMap.exists_extend (β.coord k)
  have coord (k) (x : U) : ℓ k (α x) = β.repr ⟨α x, mem x⟩ k :=
    LinearMap.congr_fun (hℓ k) ⟨_, mem x⟩
  refine ⟨∑ k, (⟨_, smooth (ℓ k)⟩ : smoothOn U) • constantExterior U (β k), sum_mem fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨β k, (β k).2, rfl⟩), fun x ↦ ?_⟩
  rw [exteriorAt_sum]
  simp only [coord]
  refine Eq.trans ?_ (congrArg M.subtype (β.sum_repr ⟨α x, mem x⟩))
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (map_smul M.subtype _ _).symm

/-! ### The exterior powers of degree at least two -/

/-- The value of an element of `exteriorTail` at a point. -/
def tailAt (x : U) :
    exteriorTail (smoothOn U) n →ₛₗ[(evalAt x : smoothOn U →+* ℝ)] exteriorTail ℝ n :=
  tailMap (vectorAt x)

@[simp] theorem coe_tailAt (x : U) (a : exteriorTail (smoothOn U) n) :
    (tailAt x a : ExteriorAlgebra ℝ (Fin n → ℝ)) =
      exteriorAt x (a : ExteriorAlgebra (smoothOn U) (Fin n → smoothOn U)) := rfl

theorem tailAt_ext {a b : exteriorTail (smoothOn U) n} (h : ∀ x, tailAt x a = tailAt x b) :
    a = b := Subtype.ext (exteriorAt_ext fun x ↦ congrArg Subtype.val (h x))

/-- A function with values in the exterior powers of degree at least two whose components are smooth
is given by an element of `exteriorTail`. -/
theorem exists_tailAt_eq {α : U → exteriorTail ℝ n}
    (smooth : ∀ ℓ : Module.Dual ℝ (ExteriorAlgebra ℝ (Fin n → ℝ)),
      (fun x ↦ ℓ (α x)) ∈ smoothOn U) :
    ∃ a : exteriorTail (smoothOn U) n, ∀ x, tailAt x a = α x := by
  obtain ⟨a, mem, ha⟩ := exists_exteriorAt_eq (fun x ↦ (α x).2) smooth
  have le : Submodule.span (smoothOn U) (constantExterior U '' (exteriorTail ℝ n)) ≤
      exteriorTail (smoothOn U) n := by
    rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact (tailMap (constantVector U) ⟨y, hy⟩).2
  exact ⟨⟨a, le mem⟩, fun x ↦ Subtype.ext (ha x)⟩

/-- An exterior element with smooth coefficients is homogeneous of degree `k` if and only if its
values are homogeneous of degree `k`. -/
theorem mem_exteriorPower_iff {k : ℕ} {a : ExteriorAlgebra (smoothOn U) (Fin n → smoothOn U)} :
    a ∈ ⋀[smoothOn U]^k (Fin n → smoothOn U) ↔ ∀ x, exteriorAt x a ∈ ⋀[ℝ]^k (Fin n → ℝ) := by
  refine ⟨fun h x ↦ exteriorHom_mem _ h, fun h ↦ ?_⟩
  obtain ⟨b, mem, hb⟩ := exists_exteriorAt_eq h (smooth_exteriorAt a)
  have le : Submodule.span (smoothOn U) (constantExterior U '' (⋀[ℝ]^k (Fin n → ℝ))) ≤
      ⋀[smoothOn U]^k (Fin n → smoothOn U) := by
    rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact exteriorHom_mem _ hy
  exact exteriorAt_ext hb ▸ le mem

end Resolution
