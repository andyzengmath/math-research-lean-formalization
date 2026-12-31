module

public import GlobalResolutions.ManifoldScalarGluing

@[expose] public section

/-!
# Scalar forms on the test site

An open subset of a real normed space has both a chart algebra and a
manifold algebra. Identifying the same slices gives a graded dg isomorphism.
-/

open Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p q : ℕ}
    {U : Opens E} {V : Opens F} {f : Forms E ℝ p}

/-- On an open parameter set the ambient chart criterion is exactly joint smoothness. -/
theorem ambient_criterion {P : Set E} (hP : IsOpen P) :
    SmoothForms P f ↔ ∀ x ∈ P, ChartSmoothAt 𝓘(ℝ, E) f x := by
  constructor
  · intro hf x hx
    unfold ChartSmoothAt
    rw [extChartAt_model_space_eq_id]
    refine ⟨P, hP, hx, ?_⟩
    change SmoothForms (univ ∩ P) f
    rwa [univ_inter]
  · intro h k z hz
    have hs := chartSmoothAt_iff_local.mp (h z.1 hz.1) k z.2 hz.2
    rw [extChartAt_model_space_eq_id] at hs
    obtain ⟨W, g, ho, hm, hg, he⟩ := hs
    exact ⟨W, g, ho, hm, hg, fun _ hw => he ⟨⟨mem_univ _, hw.1.2⟩, hw.2⟩⟩

/-- The same test with the manifold charts inherited by the open subtype. -/
theorem open_criterion (U : Opens E) :
    SmoothForms U f ↔
      ∀ x : U, ChartSmoothAt 𝓘(ℝ, E) (changeParameter (Subtype.val : U → E) f) x := by
  constructor
  · intro hf x
    have hx := (ambient_criterion U.isOpen).mp hf x.val x.property
    exact hx.changeParameter_of_contMDiff contMDiff_subtypeVal
  · intro h k z hz
    let x : U := ⟨z.1, hz.1⟩
    let e := extChartAt 𝓘(ℝ, E) x
    obtain ⟨W, g, ho, hm, hg, he⟩ := chartSmoothAt_iff_local.mp (h x) k z.2 hz.2
    have ht : IsOpen e.target := isOpen_extChartAt_target x
    refine ⟨W ∩ Prod.fst ⁻¹' e.target, g, ho.inter (ht.preimage continuous_fst),
      ⟨hm, mem_extChartAt_target x⟩, hg.mono inter_subset_left, ?_⟩
    intro w hw
    have hy : w.1 ∈ e.target := hw.2.2
    have eq : (e.symm w.1).val = w.1 := e.right_inv hy
    have hwg := he (x := w) ⟨⟨hy, hw.1.2⟩, hw.2.1⟩
    change f k ((e.symm w.1).val, w.2) = g w at hwg
    rwa [eq] at hwg

/-- Reinterpret the same restricted slices as a graded algebra map. -/
def asManifold (U : Opens E) (p : ℕ) :
    Balanced.ScalarMap (ScalarFamily.ringGrade (U : Set E) p) (ManifoldScalar.ringGrade 𝓘(ℝ, E) U p) where
  hom := (AlgHom.pi fun x : U =>
    (ScalarSlice.relabel x.val x p).hom.comp (ScalarFamily.atParam (P := (U : Set E)) x p)).codRestrict
      (ManifoldScalar.algebra 𝓘(ℝ, E) U p) (by
        intro a
        obtain ⟨F, hf, rfl⟩ := ScalarFamily.exists_rep a
        exact (ScalarFamily.locallySmooth_iff _ _).mpr
          ⟨_, (open_criterion U).mp hf, fun _ => rfl⟩)
  preserves ha x := (ScalarSlice.relabel x.val x p).preserves (ha x)

theorem asManifold_ofForm (hf : SmoothForms U f) :
    (asManifold U p).hom (ScalarFamily.ofForm hf) =
      ManifoldScalar.ofForm ((open_criterion U).mp hf) := rfl

theorem asManifold_bijective (U : Opens E) (p : ℕ) :
    Function.Bijective (asManifold U p).hom := by
  constructor
  · intro a b h
    apply ScalarFamily.ext
    intro x
    have he := congrArg (ManifoldScalar.atParam (M := U) 𝓘(ℝ, E) x p) h
    exact congrArg (ScalarSlice.relabel x x.val p).hom he
  · intro a
    obtain ⟨F, hF, rfl⟩ := ManifoldScalar.exists_rep a
    let f : Forms E ℝ p := fun k z =>
      Function.extend Subtype.val (fun x : U => F k (x, z.2)) 0 z.1
    have he : changeParameter (Subtype.val : U → E) f = F := by
      funext k z
      exact Subtype.val_injective.extend_apply (fun x : U => F k (x, z.2)) 0 z.1
    have hf : SmoothForms U f := by
      rw [open_criterion, he]
      exact hF
    refine ⟨ScalarFamily.ofForm hf, ?_⟩
    rw [asManifold_ofForm, ManifoldScalar.ofForm_eq_iff, he]
    exact fun _ _ _ _ => rfl

theorem asManifold_mem (a : ScalarFamily.Space (U : Set E) p) (i : ℤ) :
    (asManifold U p).hom a ∈ ManifoldScalar.part 𝓘(ℝ, E) U p i ↔
      a ∈ ScalarFamily.part (U : Set E) p i := Iff.rfl

theorem asManifold_commutes (U : Opens E) (p : ℕ) :
    (asManifold U p).Commutes (ScalarFamily.dg (U : Set E) p) (ManifoldScalar.dg 𝓘(ℝ, E) U p) :=
  fun a => ManifoldScalar.ext fun x =>
    ScalarSlice.relabel_commutes x.val x p (ScalarFamily.atParam (P := (U : Set E)) x p a)

theorem asManifold_pullback (σ : SimplexMap p q) (a : ScalarFamily.Space (U : Set E) p) :
    (asManifold U q).hom ((ScalarFamily.pullback σ (U : Set E)).hom a) =
      (ManifoldScalar.pullback σ 𝓘(ℝ, E) U).hom ((asManifold U p).hom a) := by
  obtain ⟨F, hf, rfl⟩ := ScalarFamily.exists_rep a
  rw [ScalarFamily.pullback_ofForm, asManifold_ofForm, asManifold_ofForm,
    ManifoldScalar.pullback_ofForm, ManifoldScalar.ofForm_eq_iff]
  intro x k t ht
  rw [σ.changeParameter_pull]

/-- Every smooth map of open subtypes has an ambient representative smooth on its domain. -/
theorem smooth_open_realization (φ : V → U) (hφ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ φ) :
    ∃ g : F → E, MapsTo g V U ∧ ContDiffOn ℝ ∞ g V ∧
      ∀ y : V, g y.val = (φ y).val := by
  let g : F → E := Function.extend Subtype.val (fun y : V => (φ y).val) 0
  have he (y : V) : g y.val = (φ y).val :=
    Subtype.val_injective.extend_apply (fun y : V => (φ y).val) 0 y
  refine ⟨g, ?_, ?_, he⟩
  · intro z hz
    exact (he ⟨z, hz⟩).symm ▸ (φ ⟨z, hz⟩).property
  · have h : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (fun y : V => g y.val) := by
      rw [show (fun y : V => g y.val) = Subtype.val ∘ φ from funext he]
      exact (ContMDiff.subtypeVal_comp_iff U φ).mpr hφ
    intro z hz
    have hz' := (contMDiffAt_subtype_iff (f := g) (U := V) (x := ⟨z, hz⟩)).mp (h _)
    exact hz'.contDiffAt.contDiffWithinAt

variable {g : F → E}

/-- Smoothness only on the open source gives both forms of parameter change. -/
theorem open_change (hg : MapsTo g V U) (hs : ContDiffOn ℝ ∞ g V) :
    SmoothParameter g V U ∧
      ManifoldParameter 𝓘(ℝ, F) 𝓘(ℝ, E) (fun y : V => (⟨g y.val, hg y.property⟩ : U)) := by
  refine ⟨SmoothParameter.of_extends hg ⟨V, g, V.isOpen, Subset.rfl, hs, fun _ _ => rfl⟩, ?_⟩
  apply ManifoldParameter.of_contMDiff
  apply (ContMDiff.subtypeVal_comp_iff U _).mp
  intro y
  exact (contMDiffAt_subtype_iff (f := g) (U := V) (x := y)).mpr
    (hs.contDiffAt (V.isOpen.mem_nhds y.property)).contMDiffAt

theorem asManifold_change (hg : MapsTo g V U) (hs : ContDiffOn ℝ ∞ g V)
    (a : ScalarFamily.Space (U : Set E) p) :
    (asManifold V p).hom ((ScalarFamily.change (open_change hg hs).1 p).hom a) =
      (ManifoldScalar.change (open_change hg hs).2 p).hom ((asManifold U p).hom a) := rfl

end GlobalResolutions.Kernel.Bar.MCFunctions
