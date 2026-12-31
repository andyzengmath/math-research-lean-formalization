module

public import GlobalResolutions.CutAssignment
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Sum.Basic
import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Assignments supported on the two sides of a cut

A supported assignment sends each argument to an axis in its own block.
Its two restrictions are bijective even when one block is empty.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Cut

variable {l r a b : ℕ} (q : Fin (l + r) → ℕ)

/-- An argument on either side of the cut avoids all axes on the opposite side. -/
def Supported (e : Assignment q (a + b)) : Prop :=
  (∀ x y, e (frontArg q x) ≠ backAxis l a y) ∧
  (∀ x y, e (backArg q x) ≠ frontAxis r b y)

/-- Restrict a supported bijection to the two blocks. -/
theorem exists_combine {e : Assignment q (a + b)} (he : Supported q e) :
    ∃ (u : Assignment (frontDegree q) a) (v : Assignment (backDegree q) b),
      combine q u v = e := by
  have front (x : Args (frontDegree q)) : ∃ y, frontAxis r b y = e (frontArg q x) := by
    obtain ⟨y | y, h⟩ := (axisJoin l r a b).surjective (e (frontArg q x))
    · exact ⟨y, (axisJoin_front y).symm.trans h⟩
    · exact (he.1 x y (h.symm.trans (axisJoin_back y))).elim
  have back (x : Args (backDegree q)) : ∃ y, backAxis l a y = e (backArg q x) := by
    obtain ⟨y | y, h⟩ := (axisJoin l r a b).surjective (e (backArg q x))
    · exact (he.2 x y (h.symm.trans (axisJoin_front y))).elim
    · exact ⟨y, (axisJoin_back y).symm.trans h⟩
  choose f hf using front
  choose g hg using back
  have h : axisJoin l r a b ∘ Sum.map f g = e ∘ argJoin q := by
    funext x
    cases x <;> simp [hf, hg]
  have hfg : Function.Bijective (Sum.map f g) := by
    rw [← (axisJoin l r a b).bijective.of_comp_iff', h]
    exact e.bijective.comp (argJoin q).bijective
  obtain ⟨hu, hv⟩ := Sum.map_bijective.mp hfg
  refine ⟨Equiv.ofBijective f hu, Equiv.ofBijective g hv, Equiv.ext ?_⟩
  intro x
  change (axisJoin l r a b ∘ Sum.map f g) ((argJoin q).symm x) = e x
  rw [h, Function.comp_apply, Equiv.apply_symm_apply]

theorem supported_iff {e : Assignment q (a + b)} :
    Supported q e ↔ ∃ (u : Assignment (frontDegree q) a) (v : Assignment (backDegree q) b),
      combine q u v = e := by
  refine ⟨exists_combine q, ?_⟩
  rintro ⟨u, v, rfl⟩
  constructor
  · intro x y he
    rw [combine_front, ← axisJoin_front, ← axisJoin_back] at he
    cases (axisJoin l r a b).injective he
  · intro x y he
    rw [combine_back, ← axisJoin_back, ← axisJoin_front] at he
    cases (axisJoin l r a b).injective he

/-- A sum supported on the two blocks separates into two assignment sums. -/
theorem sum_combine {A : Type*} [AddCommMonoid A] (φ : Assignment q (a + b) → A)
    (hφ : ∀ e, φ e ≠ 0 → Supported q e) :
    (∑ e, φ e) = ∑ u : Assignment (frontDegree q) a,
      ∑ v : Assignment (backDegree q) b, φ (combine q u v) := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective _ (combine_injective q) _ _ ?_ (fun _ => rfl)
  intro e he
  by_contra h
  obtain ⟨u, v, hu⟩ := (supported_iff q).mp (hφ e h)
  exact he ⟨(u, v), hu⟩

end GlobalResolutions.Kernel.TimeShuffle.Raw.Cut
