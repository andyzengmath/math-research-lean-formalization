module

public import Submersion.Formal.Quotient

/-!
# The Taylor image of the exact smooth relations

The generating list is chosen in this image before introducing
the joint relation. Surjectivity of the base Taylor map is used
for closure under arbitrary formal multipliers.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

variable {d q s : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def taylorImage (a : Fin q → Base d) : Submodule (Series d) (Fin q → Series d) where
  carrier := {w | ∃ v ∈ relations a, ∀ i, baseMap d (v i) = w i}
  zero_mem' := ⟨0, (relations a).zero_mem, fun _ ↦ map_zero _⟩
  add_mem' := by
    rintro x y ⟨u, hu, e⟩ ⟨v, hv, f⟩
    refine ⟨u+v, (relations a).add_mem hu hv, fun i ↦ ?_⟩
    rw [Pi.add_apply, map_add, e, f, Pi.add_apply]
  smul_mem' := by
    rintro r x ⟨u, h, e⟩
    obtain ⟨t, rfl⟩ := base_surjective d r
    refine ⟨t • u, (relations a).smul_mem t h, fun i ↦ ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, e]

def Generates (a : Fin q → Base d) (s : ℕ) :=
  ∃ c : Fin s → Fin q → Series d, Submodule.span (Series d) (range c) = taylorImage a

theorem has_generators (a : Fin q → Base d) : ∃ s, Generates a s :=
  Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian (taylorImage a))

open scoped Classical in
def count (a : Fin q → Base d) := Nat.find (has_generators a)

theorem count_min {a : Fin q → Base d} (h : Generates a s) : count a ≤ s := by
  classical
  exact Nat.find_min' (has_generators a) h

structure Columns (a : Fin q → Base d) (c : Fin s → Fin q → Base d) : Prop where
  relation : ∀ j, ∑ i, a i * c j i = 0
  span : Submodule.span (Series d) (range fun j i ↦ baseMap d (c j i)) = taylorImage a

theorem minimal_columns (a : Fin q → Base d) :
    ∃ c : Fin (count a) → Fin q → Base d, Columns a c := by
  classical
  obtain ⟨g, hg⟩ := (show Generates a (count a) from Nat.find_spec (has_generators a))
  have incl (j) : g j ∈ taylorImage a := hg ▸ Submodule.subset_span (mem_range_self j)
  have get (j) : ∃ v ∈ relations a, ∀ i, baseMap d (v i) = g j i := incl j
  choose c hc e using get
  exact ⟨c, hc, by simpa only [e] using hg⟩

theorem sliced_relation (a : Fin q → Base d) (F : Fin q → Smooth (Coord d × P))
    (rel : ∑ i, pointProjection _ P (a i) * germ (𝓝 0) (F i) = 0) :
    ∀ᶠ y in 𝓝 (0:P), (fun i ↦ joint d P (F i) y) ∈ taylorImage a := by
  choose f hf using fun i ↦ germ_surjective _ (a i)
  let S := ∑ i, projection (Coord d) P (f i) * F i
  have square (i) : germ (𝓝 0) (projection _ P (f i)) = pointProjection _ P (a i) := by
    rw [← hf i]
    rfl
  have zero : germ (𝓝 0) S = germ _ 0 := by
    simpa only [S, map_sum, map_mul, square, map_zero] using rel
  obtain ⟨U, hu, V, hv, e⟩ := mem_nhds_prod_iff.mp (germ_eq.mp zero)
  filter_upwards [hv] with y hy
  have z : germ (𝓝 0) (slice y S) = germ _ 0 := by
    apply germ_eq.mpr
    filter_upwards [hu] with x hx
    exact e (show (x,y) ∈ U ×ˢ V from ⟨hx, hy⟩)
  refine ⟨fun i ↦ germ (𝓝 0) (slice y (F i)), ?_, fun i ↦ ?_⟩
  · have eq (i) : slice y (projection _ P (f i)) = f i := rfl
    simp only [S, map_sum, map_mul, eq, hf, map_zero] at z
    exact z
  · exact (baseMap_germ _).trans (joint_slice (F i) y).symm

end Submersion.Formal
