module

public import Resolution.Bundle.Sections
import Mathlib.Topology.VectorBundle.FiniteDimensional

/-!
# The exterior powers over the total space

The module of smooth sections over the total space is the sum of the modules of the smooth sections
of the pulled-back exterior powers `π^*⋀ⁱ⁺² W`. The sum is direct, because this is true in every
fibre (`StrictDGLieAlgebroid.exists_isMap`).
-/

@[expose] public section

noncomputable section

open Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace Resolution

/-! ### The components of an exterior element -/

section Component

variable {M N : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

/-- The component of degree `k` of an exterior element. -/
def exteriorComponent (k : ℕ) : ExteriorAlgebra ℝ M →ₗ[ℝ] ExteriorAlgebra ℝ M :=
  GradedAlgebra.proj (fun i : ℕ ↦ ⋀[ℝ]^i M) k

theorem exteriorComponent_mem (k : ℕ) (a : ExteriorAlgebra ℝ M) :
    exteriorComponent k a ∈ ⋀[ℝ]^k M := by
  rw [exteriorComponent, GradedAlgebra.proj_apply]
  exact SetLike.coe_mem _

theorem exteriorComponent_of_mem {k : ℕ} {a : ExteriorAlgebra ℝ M} (ha : a ∈ ⋀[ℝ]^k M) :
    exteriorComponent k a = a := by
  rw [exteriorComponent, GradedAlgebra.proj_apply]
  exact DirectSum.decompose_of_mem_same (fun i : ℕ ↦ ⋀[ℝ]^i M) ha

theorem exteriorComponent_of_mem_ne {k l : ℕ} (h : l ≠ k) {a : ExteriorAlgebra ℝ M}
    (ha : a ∈ ⋀[ℝ]^l M) : exteriorComponent k a = 0 := by
  rw [exteriorComponent, GradedAlgebra.proj_apply]
  exact DirectSum.decompose_of_mem_ne (fun i : ℕ ↦ ⋀[ℝ]^i M) ha h

/-- An exterior element is the sum of its components, if all components of degree at least `n`
vanish. -/
theorem sum_exteriorComponent {n : ℕ} {a : ExteriorAlgebra ℝ M}
    (h : ∀ k, n ≤ k → exteriorComponent k a = 0) :
    ∑ k ∈ Finset.range n, exteriorComponent k a = a := by
  classical
  conv_rhs => rw [← DirectSum.sum_support_decompose (fun i : ℕ ↦ ⋀[ℝ]^i M) a]
  refine (Finset.sum_subset (fun k hk ↦ ?_) fun k _ hk ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun k _ ↦ ?_)
  · by_contra hn
    refine (GradedAlgebra.mem_support_iff (fun i : ℕ ↦ ⋀[ℝ]^i M) a k).mp hk (h k ?_)
    simpa using hn
  · by_contra hn
    exact hk ((GradedAlgebra.mem_support_iff (fun i : ℕ ↦ ⋀[ℝ]^i M) a k).mpr hn)
  · rw [exteriorComponent, GradedAlgebra.proj_apply]

/-- The components are compatible with linear maps. -/
theorem map_exteriorComponent (f : M →ₗ[ℝ] N) (k : ℕ) (a : ExteriorAlgebra ℝ M) :
    ExteriorAlgebra.map f (exteriorComponent k a) =
      exteriorComponent k (ExteriorAlgebra.map f a) := by
  induction a using DirectSum.Decomposition.inductionOn (ℳ := fun i : ℕ ↦ ⋀[ℝ]^i M) with
  | zero => rw [map_zero, map_zero, map_zero]
  | @homogeneous i a =>
    by_cases h : i = k
    · subst h
      rw [exteriorComponent_of_mem a.2, exteriorComponent_of_mem (map_mem_exteriorPower f a.2)]
    · rw [exteriorComponent_of_mem_ne h a.2,
        exteriorComponent_of_mem_ne h (map_mem_exteriorPower f a.2), map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- The components of degree zero and one of an element of the sum of the exterior powers of degree
at least two vanish. -/
theorem exteriorComponent_eq_zero_of_mem_iSup {k : ℕ} (hk : k < 2) {a : ExteriorAlgebra ℝ M}
    (ha : a ∈ ⨆ i : ℕ, ⋀[ℝ]^(i + 2) M) : exteriorComponent k a = 0 := by
  have le : ⨆ i : ℕ, ⋀[ℝ]^(i + 2) M ≤
      LinearMap.ker (exteriorComponent k : _ →ₗ[ℝ] ExteriorAlgebra ℝ M) :=
    iSup_le fun i a ha ↦ exteriorComponent_of_mem_ne (by lia) ha
  exact le ha

/-- The exterior powers of degree larger than the rank vanish. -/
theorem exteriorComponent_eq_zero_of_lt [Module.Finite ℝ M] {k : ℕ} (hk : Module.finrank ℝ M < k)
    (a : ExteriorAlgebra ℝ M) : exteriorComponent k a = 0 := by
  have : Subsingleton (⋀[ℝ]^k M) := by
    refine exteriorPower.subsingleton_of_span_eq_top_of_card_lt (Module.finBasis ℝ M)
      (Module.finBasis ℝ M).span_eq k ?_
    simpa using hk
  have := congrArg Subtype.val (Subsingleton.elim
    (⟨exteriorComponent k a, exteriorComponent_mem k a⟩ : ⋀[ℝ]^k M) 0)
  exact this

end Component

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type} [TopologicalSpace S]
  [ChartedSpace E S] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : S → Type}
  [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)] [∀ s, TopologicalSpace (W s)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]

variable (E F W) in
/-- The smooth sections of the pull-back of the exterior power of degree `i + 2`. -/
def exteriorPart (i : ℕ) : Submodule (TotalFunction E F W) (exteriorSections E F W) where
  carrier := {a | ∀ x, a.1 x ∈ ⋀[ℝ]^(i + 2) (W x.proj)}
  add_mem' ha hb x := add_mem (ha x) (hb x)
  zero_mem' _ := zero_mem _
  smul_mem' h _ ha x := Submodule.smul_mem _ (h x) (ha x)

theorem mem_exteriorPart {i : ℕ} {a : exteriorSections E F W} :
    a ∈ exteriorPart E F W i ↔ ∀ x, a.1 x ∈ ⋀[ℝ]^(i + 2) (W x.proj) := Iff.rfl

/-- The projection of the sections to their components of degree `i + 2`. -/
def sectionComponent (i : ℕ) :
    exteriorSections E F W →ₗ[TotalFunction E F W] exteriorPart E F W i where
  toFun a := ⟨⟨fun x ↦ exteriorComponent (i + 2) (a.1 x),
    fun x ↦ Submodule.mem_iSup_of_mem i (exteriorComponent_mem (i + 2) (a.1 x)), fun e _ ℓ ↦
      (a.2.2 e (ℓ ∘ₗ exteriorComponent (i + 2))).congr fun x _ ↦
        congrArg ℓ (map_exteriorComponent (e.linearMapAt ℝ x.proj) (i + 2) (a.1 x))⟩,
    fun x ↦ exteriorComponent_mem (i + 2) (a.1 x)⟩
  map_add' a b := Subtype.ext (exteriorSections_ext fun x ↦
    map_add (exteriorComponent (i + 2)) (a.1 x) (b.1 x))
  map_smul' h a := Subtype.ext (exteriorSections_ext fun x ↦
    map_smul (exteriorComponent (i + 2)) (h x) (a.1 x))

/-- The component of degree `i + 2` of a section of `π^*⋀ⁱ⁺² W` is the section itself. -/
theorem sectionComponent_coe {i : ℕ} (a : exteriorPart E F W i) : sectionComponent i a.1 = a :=
  Subtype.ext (exteriorSections_ext fun x ↦ exteriorComponent_of_mem (a.2 x))

/-- The value of a section is the sum of its components. -/
theorem sum_exteriorComponent_apply [FiniteDimensional ℝ F] (a : exteriorSections E F W)
    (x : TotalSpace F W) :
    ∑ i ∈ Finset.range (Module.finrank ℝ F), exteriorComponent (i + 2) (a.1 x) = a.1 x := by
  have := VectorBundle.finiteDimensional ℝ F W x.proj
  have total := sum_exteriorComponent (n := Module.finrank ℝ F + 2) (a := a.1 x) fun k hk ↦
    exteriorComponent_eq_zero_of_lt (by rw [VectorBundle.finrank_eq ℝ F W]; lia) _
  rwa [Finset.sum_range_succ', Finset.sum_range_succ',
    exteriorComponent_eq_zero_of_mem_iSup (by lia) (a.2.1 x),
    exteriorComponent_eq_zero_of_mem_iSup (by lia) (a.2.1 x), add_zero, add_zero] at total

/-- The smooth sections of the exterior powers of degree at least two are sums of smooth sections of
the single exterior powers. -/
theorem iSup_exteriorPart [FiniteDimensional ℝ F] : ⨆ i, exteriorPart E F W i = ⊤ := by
  refine eq_top_iff.mpr fun a _ ↦ ?_
  have sum : ∑ i ∈ Finset.range (Module.finrank ℝ F), (sectionComponent i a).1 = a := by
    refine exteriorSections_ext fun x ↦ ?_
    let value : exteriorSections E F W →+ ExteriorAlgebra ℝ (W x.proj) :=
      AddMonoidHom.mk' (fun a ↦ a.1 x) fun _ _ ↦ rfl
    exact (map_sum value _ _).trans (sum_exteriorComponent_apply a x)
  rw [← sum]
  exact sum_mem fun i _ ↦ Submodule.mem_iSup_of_mem i (sectionComponent i a).2

end Resolution
