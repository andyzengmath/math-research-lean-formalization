import GlobalResolutions

/-!
# The parameter manifold at a chart overlap and along an edge

The initial translation may vary across an arbitrary parameter manifold.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Affine.Examples

variable {E M V : Type*} [NormedAddCommGroup E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Two chart formulas on their actual overlap give the same value. -/
theorem potential_overlap (c d : M) (o : V) (a b : M × V → V →L[ℝ] ℝ)
    (g₀ : M → PosAff) (t : M) (hc : t ∈ (chartAt E c).source)
    (hd : t ∈ (chartAt E d).source) (z : V) :
    let localSolution := fun r : M =>
      familyPotential o (fun p : E × V => a ((chartAt E r).symm p.1, p.2))
        (fun p => b ((chartAt E r).symm p.1, p.2)) (g₀ ∘ (chartAt E r).symm)
    localSolution c (chartAt E c t, z) = localSolution d (chartAt E d t, z) := by
  dsimp only
  rw [familyPotential_pullback, familyPotential_pullback]
  simp only [(chartAt E c).left_inv hc, (chartAt E d).left_inv hd]

variable [NormedSpace ℝ E]

private theorem constant_family {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set V) (v : F) : SmoothFamily E S (fun _ : M × V => v) :=
  fun p _ => ⟨univ, _, isOpen_univ, mem_univ p, contMDiffOn_const, fun _ _ => rfl⟩

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem varying_translation {c : M → ℝ} (hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c) :
    let a := fun _ : M × ℝ => ContinuousLinearMap.id ℝ ℝ
    let g₀ := fun t => (⟨1, c t, one_pos⟩ : PosAff)
    let g := familyPotential 0 a 0 g₀
    SmoothFamily E (Icc 0 1) (fun p => (g p).b) ∧
    ∀ t, HasLogDerivative (Icc 0 1) (a.curry t) 0 (g.curry t) ∧
      ∀ z, (g (t, z)).b = Real.exp z * c t := by
  let g₀ := fun t => (⟨1, c t, one_pos⟩ : PosAff)
  have h := manifold_flat_potential (g₀ := g₀) (convex_Icc _ _) uniqueDiffOn_Icc_zero_one
    (left_mem_Icc.mpr zero_le_one) (constant_family _ (ContinuousLinearMap.id ℝ ℝ))
    (constant_family _ (0 : ℝ →L[ℝ] ℝ)) contMDiff_const hc (by
      intro t
      change Flat (Icc (0 : ℝ) 1) (fun _ => ContinuousLinearMap.id ℝ ℝ) (fun _ => 0)
      constructor <;> intro z hz v w <;> simp [curl, wedge])
  refine ⟨h.2.1, fun t => ⟨(h.2.2 t).1, fun z => ?_⟩⟩
  simp [familyPotential, potential, radial, weighted, Function.curry]

open GlobalResolutions.Kernel

/-- At a zero-dimensional simplex over the singular origin, the initial
family is the entire solution. -/
theorem vertex_family {g₀ : M → PosAff}
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun t => (g₀ t).a))
    (hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun t => (g₀ t).b)) :
    let x := fun _ : M × Times 0 => (0 : ℝ)
    let a := fun _ : M × Times 0 => (0 : Times 0 →L[ℝ] ℝ)
    let g := familyPotential 0 (a + x • a) (a - x • a) g₀
    SmoothFamily E (ordered 0) (fun p => (g p).a) ∧
      SmoothFamily E (ordered 0) (fun p => (g p).b) ∧ ∀ p, g p = g₀ p.1 := by
  have ho : (0 : Times 0) ∈ ordered 0 :=
    ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
  have hx := constant_family (M := M) (E := E) (ordered 0) (0 : ℝ)
  have ha := constant_family (M := M) (E := E) (ordered 0) (0 : Times 0 →L[ℝ] ℝ)
  have h := manifold_flat_correction (g₀ := g₀) ho hx hx ha ha ha hi hj
    (by
      intro t
      change BaseEquation (ordered 0) (fun _ => 0) (fun _ => 0) 0 0
      constructor <;> intro z hz <;>
        simpa using hasFDerivWithinAt_const (0 : ℝ) z (ordered 0) (𝕜 := ℝ))
    (fun _ _ _ _ => 0)
    (by intro t z hz v w; rw [Subsingleton.elim v w]; simp [curl])
    (by intro t z hz v w; rw [Subsingleton.elim v w]; simp [curl, wedge])
    (by intro t z hz v w; rw [Subsingleton.elim v w]; simp [curl])
  obtain ⟨_, _, hr, hs, slices⟩ := h
  refine ⟨hr, hs, ?_⟩
  rintro ⟨t, z⟩
  rw [Subsingleton.elim z (0 : Times 0)]
  obtain ⟨_, _, _, _, h0, _⟩ := slices t
  exact h0

#print axioms potential_overlap
#print axioms varying_translation
#print axioms vertex_family

end GlobalResolutions.Affine.Examples