module

public import GlobalResolutions.PolynomialFaces

@[expose] public section

/-!
# Extending polynomial forms from a full boundary

To correct facet i, pull its residual form back along the retraction moving
coordinate i to j, multiply by coordinate j and sum over j distinct from i.
On facet i the weights sum to one. On a previously corrected facet k, the
term j = k has weight zero and every other term factors through the overlap.
This constructs a lift in each exterior degree.
-/

noncomputable section

namespace GlobalResolutions.Poly

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- The facet opposite a given vertex. -/
def facet (i : ι) : Finset ι := Finset.univ.erase i

@[simp] theorem mem_facet {i j : ι} : j ∈ facet i ↔ j ≠ i := by
  simp [facet]

private def correction (i : ι) (α : Ambient ι p) : Ambient ι p :=
  ∑ j ∈ facet i, Ambient.weight j (Ambient.pull (move i j) α)

private theorem correction_apply (i : ι) (α : Ambient ι p) (x : ι → ℝ) (v : Fin p → ι → ℝ) :
    (correction i α).val x v =
      ∑ j ∈ facet i, x j * α.val (move i j x) (move i j ∘ v) := by
  rw [correction, Submodule.coe_sum, Finset.sum_apply, sum_apply]
  rfl

private theorem correction_self (i : ι) (α : Ambient ι p) :
    trace (facet i) p (correction i α) = trace (facet i) p α := by
  apply (trace_eq_iff _ _ _).mpr
  intro x hx v hv
  rw [correction_apply]
  have mx (j : ι) : move i j x = x := move_eq_of_zero i j (hx.2 _ (by simp))
  have mv (j : ι) : move i j ∘ v = v :=
    funext fun a => move_eq_of_zero i j ((hv a).2 _ (by simp))
  simp only [mx, mv, ← Finset.sum_mul, hx.sum, one_mul]

private theorem correction_overlap (i k : ι) (α : Ambient ι p)
    (h : trace (facet i ∩ facet k) p α = 0) :
    trace (facet k) p (correction i α) = 0 := by
  apply (trace_zero_iff _ _).mpr
  intro x hx v hv
  rw [correction_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  by_cases hjk : j = k
  · rw [hjk, hx.2 k (by simp), zero_mul]
  have hij := (mem_facet.mp hj).symm
  have hk := mem_facet.mpr hjk
  have sub : (facet k).erase i ⊆ facet i ∩ facet k := by
    intro l hl
    exact Finset.mem_inter.mpr ⟨mem_facet.mpr (Finset.mem_erase.mp hl).1,
      (Finset.mem_erase.mp hl).2⟩
  have zero := (trace_zero_iff _ _).mp h
  have hz := zero _ ((hx.move hij hk).mono sub) (move i j ∘ v)
    (fun a => ((hv a).move hij hk).mono sub)
  rw [hz, mul_zero]

/-- Agreement on all pairwise intersections suffices to extend any
family of polynomial forms. This includes an empty facet. -/
theorem extend_facets (b : ∀ i : ι, Form (facet i) p)
    (compat : ∀ i j, restrict (T := facet i) (S := facet i ∩ facet j)
        Finset.inter_subset_left p (b i) =
      restrict Finset.inter_subset_right p (b j)) :
    ∃ α : Ambient ι p, ∀ i, trace (facet i) p α = b i := by
  suffices ∀ s : Finset ι, ∃ α : Ambient ι p, ∀ i ∈ s, trace (facet i) p α = b i by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨α, hα⟩ := ih
    obtain ⟨β, hβ⟩ := trace_surjective _ _ (b i - trace (facet i) p α)
    refine ⟨α + correction i β, ?_⟩
    intro k hk
    rw [map_add]
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [correction_self, hβ, add_sub_cancel]
    · have zero : trace (facet i ∩ facet k) p β = 0 := by
        rw [← restrict_trace Finset.inter_subset_left, hβ, map_sub, compat,
          ← hα k hk, restrict_trace, restrict_trace, sub_self]
      rw [correction_overlap i k β zero, hα k hk, add_zero]

end GlobalResolutions.Poly
