module

public import Submersion.Compression.Extraction
public import Submersion.Interval.Theorems

/-!
# Global and germ projection flatness and a uniform width

The interval frame gives the explicit width Wq in every flat
case. Restricting a frame along a split linear inclusion of the
base preserves its width.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Compression

open Module Submersion.Interval

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {q : ℕ}

theorem line_width (a : Fin q → Smooth ℝ) (b : Fin q → Smooth (ℝ × P))
    (rel : ∑ i, projection ℝ P (a i) * b i = 0) : Through (projection ℝ P) a b (width q) := by
  have input : Relation univ univ (fun _ : Fin 1 ↦ fun i ↦ (a i).val)
      (fun i ↦ (b i).val) := by
    refine ⟨fun _ i ↦ (show ContDiff ℝ ∞ (a i).val from (a i).2).contDiffOn,
      fun i ↦ (show ContDiff ℝ ∞ (b i).val from (b i).2).contDiffOn, ?_⟩
    intro z _ _
    have r := congrArg (fun f : Smooth (ℝ × P) ↦ f.val z) rel
    simp only [Interval.sum_apply] at r
    exact r
  obtain ⟨C,H,sc,sh,zero,eq⟩ :=
    whole_parameter_frames P _ _ univ_nonempty isOpen_univ inferInstance isOpen_univ _ _ input
  refine ⟨fun i j ↦ ⟨C i j, contDiffOn_univ.mp (sc i j)⟩,
    fun j ↦ ⟨H j, show ContDiff ℝ ∞ (H j) from
      contDiffOn_univ.mp (by simpa using sh j)⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext z
    rw [Interval.sum_apply]
    exact eq z ⟨mem_univ _, mem_univ _⟩ i
  · intro j
    apply Subtype.ext
    funext x
    rw [Interval.sum_apply]
    exact zero x (mem_univ _) 0 j

theorem small_width (dim : finrank ℝ E ≤ 1) (a : Fin q → Smooth E)
    (b : Fin q → Smooth (E × P)) (rel : ∑ i, projection E P (a i) * b i = 0) :
    Through (projection E P) a b (width q) := by
  obtain ⟨i,r,sec⟩ := split_of_finrank_le (E := E) (F := ℝ) (by simpa using dim)
  let I := i.prodMap (ContinuousLinearMap.id ℝ P)
  let R := r.prodMap (ContinuousLinearMap.id ℝ P)
  let A := pull r r.contDiff
  let B := pull R R.contDiff
  have comp (x) : B (projection E P x) = projection ℝ P (A x) := rfl
  have e : ∑ j, projection ℝ P (A (a j)) * B (b j) = 0 := by
    simpa only [map_sum, map_mul, map_zero, comp] using congrArg B rel
  have frame := line_width (A ∘ a) (B ∘ b) e
  have pa (f) : pull i i.contDiff (A f) = f :=
    Subtype.ext (funext fun x ↦ congrArg f.val (sec x))
  have pb (g) : pull I I.contDiff (B g) = g :=
    Subtype.ext (funext fun z ↦ congrArg g.val (Prod.ext (sec z.1) rfl))
  simpa only [Function.comp_def, pa, pb] using frame.map (ψ := projection E P)
    (pull i i.contDiff) (pull I I.contDiff) (fun _ ↦ rfl)

def UniformWidth (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (q N : ℕ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
    ∀ (a : Fin q → Smooth E) (b : Fin q → Smooth (E × V)),
      (∑ i, projection E V (a i) * b i = 0) → Through (projection E V) a b N

/-- The width precedes the fiber, the row and the particular relation. -/
theorem global_germ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ((projection E ℝ).Flat ↔ (pointProjection E ℝ).Flat) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
      1 ≤ finrank ℝ V → ((projection E V).Flat ↔ (projection E ℝ).Flat) ∧
        ((pointProjection E V).Flat ↔ (projection E V).Flat)) ∧
    ((projection E ℝ).Flat → ∀ q, UniformWidth E q (width q)) := by
  obtain ⟨a,b⟩ := dimension_threshold ℝ E (by simp)
  refine ⟨a.trans b.symm, ?_, ?_⟩
  · intro V _ _ _ dim
    obtain ⟨c,d⟩ := dimension_threshold V E dim
    exact ⟨c.trans a.symm, d.trans c.symm⟩
  exact fun flat _ _ _ _ _ ↦ small_width (a.mp flat)

end Submersion.Compression
