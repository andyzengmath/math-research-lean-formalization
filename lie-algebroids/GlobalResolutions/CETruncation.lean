module

public import GlobalResolutions.CEFamily
public import GlobalResolutions.CEGlobal

@[expose] public section

/-!
# The simplex bounds the contributing degrees

In dimension p, slots i ≥ p have cochain degree above p and evaluate
to zero. For a fixed coefficient map, the slots i < p determine the
extension on the entire algebra.
-/

open Bundle Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {P : Set X} {p : ℕ} {σ : P → ↥(ordered p) → N}
    {E : ℕ → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (E i)]
    {h : Joint I σ}

theorem family_above (v : Values E (functions h)) {i} (hi : p ≤ i) (l : E i) :
    v.value i l = 0 := by
  have hm : v.value i l ∈ ScalarFamily.part P p (degree i) := v.degree_mem i l
  have hgt : (p : ℤ) < degree i := by unfold degree; omega
  rwa [ScalarFamily.part_outside P p (Or.inr hgt), Submodule.mem_bot] at hm

theorem familyMap_ext (v w : Values E (functions h))
    (hv : ∀ i, i < p → ∀ l, v.value i l = w.value i l) : familyMap v = familyMap w := by
  apply ext
  · intro a
    rw [familyMap, familyMap, Values.extend_coeff, Values.extend_coeff]
  · intro i l
    rw [familyMap, familyMap, Values.extend_symbol, Values.extend_symbol]
    rcases lt_or_ge i p with hi | hi
    · exact hv i hi l
    · rw [family_above v hi, family_above w hi]

end

variable {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M] {J : ModelWithCorners ℝ D K}
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {p : ℕ} {σ : M → ↥(ordered p) → N}
    {E : ℕ → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (E i)]
    {h : ChartJoint J I σ}

theorem global_above (v : Values E (globalFunctions h)) {i} (hi : p ≤ i) (l : E i) :
    v.value i l = 0 := by
  apply ManifoldScalar.ext
  intro x
  have hm : ManifoldScalar.atParam J x p (v.value i l) ∈ ScalarSlice.part x p (degree i) :=
    v.degree_mem i l x
  have hgt : (p : ℤ) < degree i := by unfold degree; omega
  rw [map_zero]
  rwa [ScalarSlice.part_outside x p (Or.inr hgt), Submodule.mem_bot] at hm

theorem globalMap_ext (v w : Values E (globalFunctions h))
    (hv : ∀ i, i < p → ∀ l, v.value i l = w.value i l) : globalMap v = globalMap w := by
  apply ext
  · intro a
    rw [globalMap, globalMap, Values.extend_coeff, Values.extend_coeff]
  · intro i l
    rw [globalMap, globalMap, Values.extend_symbol, Values.extend_symbol]
    rcases lt_or_ge i p with hi | hi
    · exact hv i hi l
    · rw [global_above v hi, global_above w hi]

end GlobalResolutions.Kernel.CE
