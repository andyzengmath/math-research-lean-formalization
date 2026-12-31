module

public import GlobalResolutions.SectionPull

@[expose] public section

/-!
# Gluing tensor sections along a smooth map

The local tensors determine a field of vectors by agreement on overlaps.
Each dual contraction is smooth on the given cover, so the field determines
a unique global tensor.
-/

open TopologicalSpace
open scoped ContDiff Manifold

namespace GlobalResolutions.Kernel.CE

variable {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M] {J : ModelWithCorners ℝ D K}
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners ℝ F H}
    {φ : M → N} (hφ : ContMDiff J I ∞ φ)
    {G : Type*} [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G]
    [Module.Finite C^∞⟮I, N; ℝ⟯ G] [Module.Projective C^∞⟮I, N; ℝ⟯ G]

theorem sectionEval_injective : Function.Injective (sectionEval hφ (G := G)) := by
  let _ := sectionModule hφ
  intro a b h
  apply (tensorPair C^∞⟮I, N; ℝ⟯ G C^∞⟮J, M; ℝ⟯).injective
  apply LinearMap.ext
  intro l
  apply ContMDiffMap.ext
  intro x
  rw [← sectionEval_test hφ a l x, ← sectionEval_test hφ b l x, h]

theorem sectionTensor_gluing {ι : Type*} (U : ι → Opens M) (hc : ∀ x, ∃ i, x ∈ U i)
    (z : ∀ i, SectionTensor (hφ.comp (contMDiff_subtypeVal (U := U i))) G)
    (he : ∀ i j (x : M) (hi : x ∈ U i) (hj : x ∈ U j),
      sectionEval (hφ.comp (contMDiff_subtypeVal (U := U i))) (z i) ⟨x, hi⟩ =
        sectionEval (hφ.comp (contMDiff_subtypeVal (U := U j))) (z j) ⟨x, hj⟩) :
    ∃! t : SectionTensor hφ G, ∀ i,
      sectionChange hφ (contMDiff_subtypeVal (U := U i)) t = z i := by
  choose index hm using hc
  let h (i : ι) := hφ.comp (contMDiff_subtypeVal (U := U i))
  let b : ∀ x, Fiber (fiberPoint I (φ x)) G :=
    fun x => sectionEval (h (index x)) (z (index x)) ⟨x, hm x⟩
  have agree (i : ι) (y : U i) : b y.val = sectionEval (h i) (z i) y :=
    he (index y.val) i y.val (hm y.val) y.property
  have eq (t : SectionTensor hφ G) : sectionEval hφ t = b ↔
      ∀ i, sectionChange hφ (contMDiff_subtypeVal (U := U i)) t = z i := by
    constructor
    · intro ht i
      apply sectionEval_injective (h i)
      funext y
      rw [sectionEval_change, ht]
      exact agree i y
    · intro ht
      funext x
      refine (sectionEval_change hφ (contMDiff_subtypeVal (U := U (index x))) t
        ⟨x, hm x⟩).symm.trans ?_
      rw [ht]
  refine (existsUnique_congr eq).mp ((sectionEval_existsUnique_iff hφ b).mpr ?_)
  intro l x
  let i := index x
  let y : U i := ⟨x, hm x⟩
  apply (contMDiffAt_subtype_iff
    (f := fun a => Fiber.test (fiberPoint I (φ a)) l (b a)) (x := y)).mp
  let _ := sectionModule (h i)
  let f := tensorPair C^∞⟮I, N; ℝ⟯ G C^∞⟮J, U i; ℝ⟯ (z i) l
  have hf : (fun a : U i => Fiber.test (fiberPoint I (φ a.val)) l (b a.val)) = ⇑f := by
    funext a
    rw [agree i a]
    exact sectionEval_test (h i) (z i) l a
  rw [hf]
  exact f.contMDiff y

end GlobalResolutions.Kernel.CE
