module

public import Resolution.Bundle.Form
public import Resolution.Bundle.Gluing
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Values of sections, contractions and derivatives in the fibres

The operations of the exterior dg model over a parametrized part of a vector bundle `W` are given by
formulas in a frame. This file expresses their values at a point `ξ` of a fibre `W_s` by operations
of the vector space `W_s`: the contraction with the covector `B(ξ, ·)`, the derivative at `ξ` in the
direction of a vector of `W_s`, and the products of the values of sections of `W`.
-/

@[expose] public section

noncomputable section

open Bundle CliffordAlgebra MvPolynomial TopologicalSpace
open scoped ContDiff Manifold Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type} [TopologicalSpace S]
  [ChartedSpace E S] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : S → Type}
  [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)] [∀ s, TopologicalSpace (W s)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]

/-! ### Derivatives in the direction of the fibres -/

/-- The derivative of a function on the total space at the point `x` of the fibre `W_s` in the
direction of the vector `w` of `W_s`. -/
def verticalDerivative (h : TotalSpace F W → ℝ) (x : TotalSpace F W) (w : W x.proj) : ℝ :=
  deriv (fun t : ℝ ↦ h ⟨x.proj, x.2 + t • w⟩) 0

/-! ### Products of basic sections -/

/-- The product of at least two smooth sections of `W`, as a section over the total space which is
constant along the fibres. -/
def basicWedge [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)] {k : ℕ}
    (u : Fin (k + 2) → Cₛ^∞⟮𝓘(ℝ, E); F, W⟯) : exteriorSections E F W :=
  ⟨fun x ↦ ExteriorAlgebra.ιMulti ℝ (k + 2) fun i ↦ u i x.proj,
    fun _ ↦ Submodule.mem_iSup_of_mem k (ExteriorAlgebra.ιMulti_range ℝ (k + 2) ⟨_, rfl⟩),
    smoothExterior_iff.mpr fun e _ x hx ↦ by
      have hs := e.mem_source.mp hx
      have smooth (i : Fin (k + 2)) : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞
          (fun y : TotalSpace F W ↦ (e ⟨y.proj, u i y.proj⟩).2) x := by
        have base : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun s ↦ (e ⟨s, u i s⟩).2) x.proj :=
          (e.contMDiffAt_section_iff hs).mp (u i).contMDiff.contMDiffAt
        exact base.comp x (Bundle.contMDiff_proj W).contMDiffAt
      refine (SmoothComponentsAt.ιMulti smooth).congr ?_
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      rw [ExteriorAlgebra.map_apply_ιMulti]
      refine congrArg _ (funext fun i ↦ ?_)
      exact congrFun (e.coe_linearMapAt_of_mem (R := ℝ) (e.mem_source.mp hy)) (u i y.proj)⟩

@[simp] theorem basicWedge_apply [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)]
    {k : ℕ} (u : Fin (k + 2) → Cₛ^∞⟮𝓘(ℝ, E); F, W⟯) (x : TotalSpace F W) :
    (basicWedge u).1 x = ExteriorAlgebra.ιMulti ℝ (k + 2) fun i ↦ u i x.proj := rfl

namespace Parametrization

variable [FiniteDimensional ℝ F] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  (κ : Parametrization E F W E') (p : tube κ.domain (Module.finrank ℝ F))

/-- The value of a vector of smooth functions at a point of the trivial bundle, as a vector of the
corresponding fibre of `W`. -/
def valueAt : (Fin (Module.finrank ℝ F) → smoothOn (tube κ.domain (Module.finrank ℝ F))) →ₛₗ[
    (evalAt p : smoothOn (tube κ.domain (Module.finrank ℝ F)) →+* ℝ)] W (κ.base p.1.1) where
  toFun v := coframeMap κ.triv (κ.base p.1.1) (vectorAt p v)
  map_add' v w := by rw [map_add, map_add]
  map_smul' r v := by rw [map_smulₛₗ, map_smul]

theorem valueAt_apply
    (v : Fin (Module.finrank ℝ F) → smoothOn (tube κ.domain (Module.finrank ℝ F))) :
    κ.valueAt p v = coframeMap κ.triv (κ.base p.1.1) (vectorAt p v) := rfl

theorem exteriorHom_valueAt (a : ExteriorAlgebra (smoothOn (tube κ.domain (Module.finrank ℝ F)))
    (Fin (Module.finrank ℝ F) → smoothOn (tube κ.domain (Module.finrank ℝ F)))) :
    exteriorHom (κ.valueAt p) a =
      ExteriorAlgebra.map (coframeMap κ.triv (κ.base p.1.1)) (exteriorAt p a) := by
  rw [← exteriorHom_eq_map]
  exact (exteriorHom_exteriorHom (vectorAt p) (coframeMap κ.triv (κ.base p.1.1)) a).symm

section Smooth

variable [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)]

/-- The value of a section, computed from its pull-back. -/
theorem apply_point (a : exteriorSections E F W) :
    a.1 (κ.point p) = exteriorHom (κ.valueAt p) (κ.pullSection a).1 := by
  rw [exteriorHom_valueAt, ← coe_tailAt, coe_tailAt_pullSection]
  exact (map_coframeMap_frameMap (κ.maps _ (tube_fst_mem p)) _).symm

variable (B : FibreForm E F W)

/-- The contraction with the covector `B(ξ, ·)` at the point `ξ` of a fibre. -/
theorem contractLeft_valueAt (a : ExteriorAlgebra (smoothOn (tube κ.domain (Module.finrank ℝ F)))
    (Fin (Module.finrank ℝ F) → smoothOn (tube κ.domain (Module.finrank ℝ F)))) :
    contractLeft (B.form (κ.base p.1.1) (κ.point p).2 : W (κ.base p.1.1) →ₗ[ℝ] ℝ)
        (exteriorHom (κ.valueAt p) a) =
      exteriorHom (κ.valueAt p) (contractLeft (covector fun j ↦
        toSmooth fst_mem_of_mem_tube (gradient (κ.matrix B) j)) a) := by
  refine contractLeft_exteriorHom _ (fun v ↦ ?_) a
  change B.form (κ.base p.1.1) (coframeMap κ.triv (κ.base p.1.1) p.1.2)
    (coframeMap κ.triv (κ.base p.1.1) (vectorAt p v)) = _
  rw [B.symm]
  refine (κ.form_coframeMap B ⟨p.1.1, tube_fst_mem p⟩ _ _).trans ?_
  let φ : smoothOn (tube κ.domain (Module.finrank ℝ F)) →+* ℝ := evalAt p
  let M : Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ F)) ℝ :=
    (κ.matrix B).map (evalAt ⟨p.1.1, tube_fst_mem p⟩)
  change ∑ i, (v i).1 p * ∑ j, M i j * p.1.2 j = _
  refine Eq.trans ?_ (map_sum φ _ _).symm
  refine Finset.sum_congr rfl fun i _ ↦ Eq.trans ?_ (map_mul φ _ _).symm
  refine congrArg ((v i).1 p * ·) ?_
  change _ = value (gradient (κ.matrix B) i) p
  rw [value_of_mem _ (tube_fst_mem p), gradient, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, fibre, map_C, map_X, eval_C, eval_X]
  rfl

/-- The derivative in the direction of the fibre, computed in a frame. -/
theorem verticalDerivative_point (h : TotalFunction E F W) (c : Coord (Module.finrank ℝ F)) :
    verticalDerivative h (κ.point p) (coframeMap κ.triv (κ.base p.1.1) c) =
      ∑ j, c j * (directional (tube κ.domain (Module.finrank ℝ F)) (0, Pi.single j 1)
        (κ.pullFun h)).1 p := by
  let q (t : ℝ) : E' × Coord (Module.finrank ℝ F) := p + t • ((0, c) : E' × Coord _)
  have mem (t : ℝ) : q t ∈ tube κ.domain (Module.finrank ℝ F) := by
    change (p : E' × Coord (Module.finrank ℝ F)).1 + t • (0 : E') ∈ κ.domain
    rw [smul_zero, add_zero]
    exact tube_fst_mem p
  have point (t : ℝ) : κ.point (q t) = ⟨κ.base p.1.1, coframeMap κ.triv (κ.base p.1.1) p.1.2 +
      t • coframeMap κ.triv (κ.base p.1.1) c⟩ := by
    have (z : E') (hz : z = p.1.1) : (⟨κ.base z, coframeMap κ.triv (κ.base z) (p.1.2 + t • c)⟩ :
        TotalSpace F W) = ⟨κ.base p.1.1, coframeMap κ.triv (κ.base p.1.1) p.1.2 +
          t • coframeMap κ.triv (κ.base p.1.1) c⟩ := by
      subst hz
      rw [map_add, map_smul]
    exact this _ (by change _ + t • (0 : E') = _; rw [smul_zero, add_zero])
  have line : HasDerivAt q (0, c) 0 := by
    simpa [q] using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, c) : E' × Coord _)).const_add
      (p : E' × Coord (Module.finrank ℝ F))
  have start : q 0 = p := by simp [q]
  have outer : HasFDerivAt (extend (κ.pullFun h).1) (fderiv ℝ (extend (κ.pullFun h).1) p)
      (q 0) := by
    rw [start]
    exact (differentiableAt_extend (κ.pullFun h) p).hasFDerivAt
  have eq : (fun t : ℝ ↦ h ⟨κ.base p.1.1, coframeMap κ.triv (κ.base p.1.1) p.1.2 +
      t • coframeMap κ.triv (κ.base p.1.1) c⟩) = extend (κ.pullFun h).1 ∘ q :=
    funext fun t ↦ (congrArg h (point t).symm).trans
      (extend_of_mem (κ.pullFun h).1 (mem t)).symm
  change deriv (fun t : ℝ ↦ h ⟨κ.base p.1.1, coframeMap κ.triv (κ.base p.1.1) p.1.2 +
    t • coframeMap κ.triv (κ.base p.1.1) c⟩) 0 = _
  rw [eq, (outer.comp_hasDerivAt (0 : ℝ) line).deriv, vertical_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, directional_apply _ (g := extend (κ.pullFun h).1) (extend_coe _)]
  rfl

/-- The components of a smooth section of `W` in the frame of a parametrization. -/
def components (u : Cₛ^∞⟮𝓘(ℝ, E); F, W⟯) : Fin (Module.finrank ℝ F) → smoothOn κ.domain := fun i ↦
  ⟨fun z ↦ frameMap κ.triv (κ.base z) (u (κ.base z)) i, by
    have smooth : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, F) ∞
        (fun z ↦ (κ.triv ⟨κ.base z, u (κ.base z)⟩).2) κ.domain :=
      (κ.triv.contMDiffOn_section_baseSet_iff.mp u.contMDiff.contMDiffOn).comp κ.smooth κ.maps
    refine ⟨fun z ↦ modelCoordinates F (κ.triv ⟨κ.base z, u (κ.base z)⟩).2 i,
      contMDiffOn_iff_contDiffOn.mp
      ((((ContinuousLinearMap.proj i).comp (modelCoordinates F).toContinuousLinearMap).contDiff
        |>.contMDiff).comp_contMDiffOn smooth), fun z ↦ ?_⟩
    exact congrFun (frameMap_apply (κ.maps z z.2) (u (κ.base z))).symm i⟩

theorem valueAt_basicSectionOn (u : Cₛ^∞⟮𝓘(ℝ, E); F, W⟯) :
    κ.valueAt p (basicSectionOn fst_mem_of_mem_tube (κ.components u)) = u (κ.base p.1.1) := by
  have : vectorAt p (basicSectionOn fst_mem_of_mem_tube (κ.components u)) =
      frameMap κ.triv (κ.base p.1.1) (u (κ.base p.1.1)) :=
    funext fun i ↦ value_C (κ.components u i) (tube_fst_mem p)
  rw [valueAt_apply, this, coframeMap_frameMap (κ.maps _ (tube_fst_mem p))]

/-- The pull-back of a product of basic sections. -/
theorem pullSection_basicWedge {k : ℕ} (u : Fin (k + 2) → Cₛ^∞⟮𝓘(ℝ, E); F, W⟯) :
    κ.pullSection (basicWedge u) =
      wedge fun i ↦ basicSectionOn fst_mem_of_mem_tube (κ.components (u i)) := by
  refine Subtype.ext (exteriorAt_ext fun p ↦ ?_)
  rw [← coe_tailAt, coe_tailAt_pullSection, coe_wedge, exteriorAt_ιMulti]
  refine (ExteriorAlgebra.map_apply_ιMulti (frameMap κ.triv (κ.base p.1.1))
    fun i ↦ u i (κ.base p.1.1)).trans ?_
  exact congrArg _ (funext fun i ↦ funext fun j ↦
    (value_C (κ.components (u i) j) (tube_fst_mem p)).symm)

/-- The values of the form on two smooth sections of `W`. -/
theorem dotProduct_components (u v : Cₛ^∞⟮𝓘(ℝ, E); F, W⟯) :
    (toSmooth (fst_mem_of_mem_tube (V := κ.domain))
      (C (κ.components u ⬝ᵥ κ.matrix B *ᵥ κ.components v))).1 p =
        B.form (κ.base p.1.1) (u (κ.base p.1.1)) (v (κ.base p.1.1)) := by
  have hz := tube_fst_mem p
  rw [toSmooth_apply, value_C _ hz]
  have := κ.form_coframeMap B ⟨p.1.1, hz⟩ (frameMap κ.triv (κ.base p.1.1) (u (κ.base p.1.1)))
    (frameMap κ.triv (κ.base p.1.1) (v (κ.base p.1.1)))
  rw [coframeMap_frameMap (κ.maps _ hz), coframeMap_frameMap (κ.maps _ hz)] at this
  rw [this]
  let φ : smoothOn κ.domain →+* ℝ := evalAt ⟨p.1.1, hz⟩
  change φ (κ.components u ⬝ᵥ κ.matrix B *ᵥ κ.components v) = _
  rw [RingHom.map_dotProduct]
  exact congrArg _ (funext fun i ↦ RingHom.map_mulVec φ _ _ i)

end Smooth

end Parametrization

end Resolution
