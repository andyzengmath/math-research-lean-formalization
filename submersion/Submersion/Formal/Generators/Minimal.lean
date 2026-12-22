module

public import Submersion.Formal.Generators.Saturation
public import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Relations among a minimal list of Taylor columns

A unit coefficient would let us delete that column. Hence each
coefficient has zero constant term and is a sum of multiples of
the two variables.
-/

@[expose] public section

noncomputable section

namespace Submersion.Formal.Generators

open Set MvPowerSeries

variable {q s : ℕ}

theorem delete {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {c : Fin (s+1) → M} {f : Fin (s+1) → R} (i : Fin (s+1)) (unit : IsUnit (f i))
    (e : ∑ j, f j • c j = 0) :
    Submodule.span R (range (c ∘ i.succAbove)) = Submodule.span R (range c) := by
  refine le_antisymm (Submodule.span_mono (range_comp_subset_range _ _)) ?_
  let N := Submodule.span R (range (c ∘ i.succAbove))
  have rest (j) : c (i.succAbove j) ∈ N := Submodule.subset_span (mem_range_self j)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  rcases i.eq_self_or_eq_succAbove j with h | ⟨l,rfl⟩
  · subst j
    apply (N.smul_mem_iff_of_isUnit unit).mp
    rw [Fin.sum_univ_succAbove _ i] at e
    rw [eq_neg_of_add_eq_zero_left e]
    exact N.neg_mem (N.sum_mem fun k _ ↦ N.smul_mem _ (rest k))
  exact rest l

variable {a : Fin q → Base 2} {c : Fin s → Fin q → Series 2}

theorem nonunit (size : count a = s) (gen : Submodule.span (Series 2) (range c) = taylorImage a)
    {f : Fin s → Series 2} (e : ∑ j, f j • c j = 0) (i : Fin s) : ¬ IsUnit (f i) := by
  cases s with
  | zero => exact i.elim0
  | succ n =>
    intro unit
    have b : count a ≤ n := count_min ⟨_, (delete i unit e).trans gen⟩
    rw [size] at b
    exact Nat.not_succ_le_self n b

theorem split_series {u : Series 2} (h : ¬ IsUnit u) :
    ∃ x y : Series 2, u = indet 0 * x + indet 1 * y := by
  obtain ⟨r,rfl⟩ := base_surjective 2 u
  rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at h
  obtain ⟨g, k, e⟩ := pair h
  refine ⟨baseMap 2 g, baseMap 2 k, ?_⟩
  rw [e, map_add, map_mul, map_mul, taylor_z, taylor_z]

theorem split_relation (size : count a = s)
    (gen : Submodule.span (Series 2) (range c) = taylorImage a)
    {f : Fin s → Series 2} (e : ∑ j, f j • c j = 0) :
    ∃ u v : Fin s → Series 2, f = indet 0 • u + indet 1 • v := by
  choose u v h using fun i ↦ split_series (nonunit size gen e i)
  exact ⟨u,v,funext h⟩

end Submersion.Formal.Generators
