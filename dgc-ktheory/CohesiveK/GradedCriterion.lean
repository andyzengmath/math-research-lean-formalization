module

public import CohesiveK.HomotopyCriterion

/-!
# The degreewise cohomology test

A cycle and a boundary both decompose degree by degree. This identifies
the coefficient test for a homotopy equivalence with bijectivity on every Hⁿ.
-/

@[expose] public section

noncomputable section

namespace CohesiveK

open Function Module LinearMap

universe u v w

variable {k : Type u} [Field k]

namespace Cubic.Twist

variable (C : Twist k)

theorem sum_proj (x : C.V) : ∑ i ∈ C.support, C.proj i x = x := by
  have h : (∑ i ∈ C.support, C.proj i) = LinearMap.id := by
    apply C.on_pieces
    intro j v hv
    rw [LinearMap.sum_apply, id_apply]
    by_cases hj : j ∈ C.support
    · rw [Finset.sum_eq_single_of_mem j hj]
      · exact (C.projection j).map_id _ hv
      · intro i _ hi
        rw [C.proj_on _ _ _ hv, ite_eq_right hi.symm]
    · rw [C.bounded _ hj, Submodule.mem_bot] at hv
      simp [hv]
  rw [← LinearMap.sum_apply, h, id_apply]

theorem mem_of_proj {x : C.V} {U : Submodule k C.V} (h : ∀ i, C.proj i x ∈ U) :
    x ∈ U := by
  rw [← C.sum_proj x]
  exact U.sum_mem fun i _ ↦ h i

theorem proj_cycle {x : C.V} (hx : C.δ x = 0) (n : ℤ) : C.proj n x ∈ C.cycles n :=
  ⟨(C.projection n).map_mem x, mem_ker.mpr (by rw [C.δ_proj, hx, map_zero])⟩

end Cubic.Twist

namespace Bounded

variable {ι : Type v} {J : Type w} {A : Positive k ι J} {E F : Bounded A}
  {f : E.Space →ₗ[k] F.Space} (hf : Closed E F f)

theorem Closed.quasiIso_of_bijective (h : ∀ n, Bijective (hf.onCohomology n)) :
    QuasiIso E F (constant E F f) := by
  constructor
  · rintro x hx ⟨y, hy⟩
    apply E.M.mem_of_proj
    intro n
    let z : E.M.cycles n := ⟨_, E.M.proj_cycle hx n⟩
    change z ∈ E.boundaries n
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply (h n).injective
    rw [map_zero]
    change hf.onCohomology n ((E.boundaries n).mkQ z) = 0
    rw [hf.onCohomology_mk]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨F.M.proj (n - 1) y, ?_⟩
    change F.M.δ _ = constant E F f (E.M.proj n x)
    rw [F.M.δ_proj, sub_add_cancel, hy, hf.coefficient.proj]
  · intro y hy
    have e : y ∈ F.M.δ.range ⊔ E.M.δ.ker.map (constant E F f) := by
      apply F.M.mem_of_proj
      intro n
      let z : F.M.cycles n := ⟨_, F.M.proj_cycle hy n⟩
      obtain ⟨w, hw⟩ := (h n).surjective ((F.boundaries n).mkQ z)
      obtain ⟨x, rfl⟩ := (E.boundaries n).mkQ_surjective w
      rw [hf.onCohomology_mk, eq_comm, ← sub_eq_zero, ← map_sub] at hw
      have hδ := (Submodule.Quotient.mk_eq_zero _).mp hw
      exact Submodule.mem_sup.mpr ⟨z.val - constant E F f x.val, hδ, _,
        ⟨x.val, x.property.2, rfl⟩, sub_add_cancel _ _⟩
    obtain ⟨b, hb, _, ⟨x, hx, rfl⟩, rfl⟩ := Submodule.mem_sup.mp e
    exact ⟨x, hx, by rwa [add_sub_cancel_right]⟩

/-- Lemma 4.1 expressed using the actual maps of graded cohomology groups. -/
theorem Closed.homotopy_iff_bijective :
    HasInverse E F f ↔ ∀ n, Bijective (hf.onCohomology n) := by
  refine ⟨?_, fun h ↦ hf.homotopy_iff.mpr (hf.quasiIso_of_bijective h)⟩
  rintro ⟨g, hg, hl, hr⟩ n
  exact ⟨(hl.leftInverse hf hg n).injective, (hr.leftInverse hg hf n).surjective⟩

end Bounded

end CohesiveK
