module

public import GlobalResolutions.MCJoint

@[expose] public section

/-!
# Precomposition on the parameter and the simplex
-/

open Set
open scoped ContDiff Manifold

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {E F H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners ℝ F H}
    {P : Set E} {p q : ℕ} {σ : P → ↥(ordered p) → N}
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {Q : Set D} {g : D → E}

theorem Joint.change (hσ : Joint I σ) (hg : SmoothParameter g Q P) :
    Joint I (fun y : Q => σ ⟨g y, hg.maps y.property⟩) := by
  intro y t
  obtain ⟨V, G, hV, hy, hG, eG⟩ := hg.smooth y.val y.property
  obtain ⟨W, u, hW, hm, hu, eu⟩ := hσ ⟨g y, hg.maps y.property⟩ t
  let k := Prod.map G (@id (Times p))
  have hk : ContDiffOn ℝ ∞ k (V ×ˢ univ) := hG.prodMap contDiffOn_id
  have hm' : k (y.val, t.val) ∈ W := by
    change (G y.val, t.val) ∈ W
    rw [← eG ⟨y.property, hy⟩]
    exact hm
  refine ⟨(V ×ˢ univ) ∩ k ⁻¹' W, u ∘ k,
    hk.continuousOn.isOpen_inter_preimage (hV.prod isOpen_univ) hW,
    ⟨⟨hy, mem_univ _⟩, hm'⟩,
    hu.comp (hk.contMDiffOn.mono inter_subset_left) inter_subset_right, ?_⟩
  intro z s hz
  have eq : (g z, s.val) = k (z.val, s.val) :=
    Prod.ext (eG ⟨z.property, hz.1.1⟩) rfl
  exact (eu ⟨g z, hg.maps z.property⟩ s (eq.symm ▸ hz.2)).trans (congrArg u eq)

theorem Joint.simplex (hσ : Joint I σ) (τ : SimplexMap p q) :
    Joint I (fun x (s : ordered q) => σ x ⟨τ.map s, τ.mapsTo_ordered s.property⟩) := by
  intro x s
  obtain ⟨W, u, ho, hm, hu, he⟩ := hσ x ⟨τ.map s, τ.mapsTo_ordered s.property⟩
  let k := Prod.map (@id E) τ.map
  have hk : ContDiff ℝ ∞ k := contDiff_id.prodMap τ.contDiff
  exact ⟨k ⁻¹' W, u ∘ k, ho.preimage hk.continuous, hm,
    hu.comp hk.contMDiff.contMDiffOn Subset.rfl,
    fun y t ht => he y ⟨τ.map t, τ.mapsTo_ordered t.property⟩ ht⟩

end GlobalResolutions.Kernel.Bar.MCFunctions
