module

public import Submersion.Formal.Generators.Restriction

/-!
# Formal generation forces generation of the detected jets

Each formal scalar multiplier can be lifted by Borel realization.
After restricting to the three-space the fourth-component jet
therefore belongs to the real span of the detected columns.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal.Generators

open PowerIdeal PowerIdeal.Graded

variable {d s : ℕ} (n : ℕ) (I : Space →L[ℝ] Coord d) (R : Coord d →L[ℝ] Space)
  {c : Fin s → Fin 4 → Base d} (h : Columns (modelRow n R) c)
  {f : Fin s → Fin 4 → Smooth (Coord d)} (hf : ∀ j i, germ (𝓝 0) (f j i) = c j i)

include h hf

theorem lift_fourth (b : Fin 4 → Smooth Space) (rel : ∑ i, model n i * b i = 0) :
    ∃ g : Fin s → Smooth (Coord d), base d (up n R (b (Fin.last 3))) =
      base d (∑ j, f j (Fin.last 3) * g j) := by
  let v (i) := germ (𝓝 0) (up n R (b i))
  have hv : v ∈ relations (modelRow n R) := by
    change ∑ i, modelRow n R i * v i = 0
    simpa only [v, modelRow, map_sum, map_mul, map_zero] using
      congrArg (germ (𝓝 (0 : Coord d))) (congrArg (up n R) rel)
  have mem : (fun i ↦ base d (up n R (b i))) ∈ taylorImage (modelRow n R) :=
    ⟨v, hv, fun i ↦ baseMap_germ _⟩
  rw [← h.span] at mem
  obtain ⟨u, e⟩ := span_columns.mp mem
  choose t ht using fun j ↦ base_surjective d (u j)
  choose g hg using fun j ↦ germ_surjective _ (t j)
  have eq (j) : base d (g j) = u j := by rw [← baseMap_germ, hg, ht]
  have coef (j i) : base d (f j i) = baseMap d (c j i) := by rw [← baseMap_germ, hf]
  refine ⟨g, ?_⟩
  simp only [map_sum, map_mul, coef, eq]
  exact e _

theorem detected_span (sec : ∀ x, R (I x) = x) (b : Fin 4 → Smooth Space)
    (rel : ∑ i, model n i * b i = 0) :
    detect n (b (Fin.last 3)) ∈ Submodule.span ℝ
      (range fun j ↦ detect n (down n I (f j (Fin.last 3)))) := by
  have lift (j) : liftAt n (fun i ↦ down n I (f j i)) := by
    apply down_relation n I R sec
    simp only [hf]
    exact h.relation j
  obtain ⟨g, eg⟩ := lift_fourth n R h hf b rel
  have e := down_detect n I eg
  rw [down_up n I R sec, map_sum, detect_sum] at e
  rw [e]
  apply Submodule.sum_mem
  intro j _
  rw [map_mul, detect_product n _ (lift j)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))

theorem critical_span (sec : ∀ x, R (I x) = x) :
    (lefschetz (order n) (order n-1) (order n)).ker ≤ Submodule.span ℝ
      (range fun j ↦ detect n (down n I (f j (Fin.last 3)))) := by
  intro v hv
  obtain ⟨b, rel, e⟩ := syzygy n v hv
  have mem := detected_span n I R h hf sec b rel
  rw [e, detect_polynomial] at mem
  exact mem

end Submersion.Formal.Generators
