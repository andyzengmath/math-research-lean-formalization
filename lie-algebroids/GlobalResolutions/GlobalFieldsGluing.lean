module

public import GlobalResolutions.GlobalFormTest
public import GlobalResolutions.FiberGluing

@[expose] public section

/-!
# Descent of positive fields over a fixed base map

On each parameter open the inherited charts give a change of parameters.
Scalar forms are detected on an open cover. Thus one can check the
differential equation locally and glue compatible solutions degreewise.
-/

open Set TopologicalSpace
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel

variable {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    {J : ModelWithCorners ℝ D K} {p : ℕ} {ι : Type*}

namespace Bar

theorem ManifoldScalar.ext_openCover (W : ι → Opens M) (hc : ∀ x : M, ∃ i, x ∈ W i)
    {a b : ManifoldScalar.Space J M p}
    (h : ∀ i, (ManifoldScalar.change (ManifoldParameter.openInclusion J (W i)) p).hom a =
      (ManifoldScalar.change (ManifoldParameter.openInclusion J (W i)) p).hom b) : a = b := by
  apply ManifoldScalar.ext
  intro x
  obtain ⟨i, hi⟩ := hc x
  let y : W i := ⟨x, hi⟩
  have hs := congrArg (ManifoldScalar.slice J y p).hom (h i)
  rw [ManifoldScalar.slice_change, ManifoldScalar.slice_change] at hs
  have he := congrArg (ScalarSlice.relabel y y.val p).hom hs
  rw [ScalarSlice.relabel_inverse, ScalarSlice.relabel_inverse] at he
  exact he

end Bar

namespace CE

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {σ : M → ↥(ordered p) → N}
    (h : ChartJoint J I σ) (G : ℕ → Type*) [∀ k, AddCommGroup (G k)]
    [∀ k, Module C^∞⟮I, N; ℝ⟯ (G k)]

theorem globalFieldsChange_open_val (b : GlobalFields J I σ G) (U : Opens M) (k : ℕ) :
    (globalFieldsChange G b (ManifoldParameter.openInclusion J U) k).val =
      FiberForm.restrictOpen U (b k).val := by
  funext y t
  exact ((b k).val y.val t).compLinearMap_id

/-- At a fixed base map, equality on overlaps suffices for unique gluing. -/
theorem globalFields_gluingOpen (W : ι → Opens M) (hc : ∀ x : M, ∃ i, x ∈ W i)
    (a : ∀ i, GlobalFields J I (σ ∘ (Subtype.val : W i → M)) G)
    (he : ∀ i j (x : M) (hi : x ∈ W i) (hj : x ∈ W j) k,
      (a i k).val ⟨x, hi⟩ = (a j k).val ⟨x, hj⟩) :
    ∃! b : GlobalFields J I σ G,
      ∀ i, globalFieldsChange G b (ManifoldParameter.openInclusion J (W i)) = a i := by
  have step (k : ℕ) : ∃! c : Along I σ (G k) (k + 1),
      FiberForm.SmoothIn J c ∧ ∀ i, FiberForm.restrictOpen (W i) c = (a i k).val :=
    FiberForm.gluingOpen J (fun x t => fiberPoint I (σ x t)) W hc
      (fun i => (a i k).val) (fun i => (a i k).property) (fun i j x hi hj => he i j x hi hj k)
  choose b hs hb using fun k => (step k).exists
  let B : GlobalFields J I σ G := fun k => ⟨b k, hs k⟩
  refine ⟨B, fun i => ?_, fun c h' => ?_⟩
  · funext k
    exact Subtype.ext ((globalFieldsChange_open_val G B (W i) k).trans (hb k i))
  · funext k
    apply Subtype.ext
    refine (step k).unique ⟨(c k).property, fun i => ?_⟩ ⟨hs k, hb k⟩
    exact (globalFieldsChange_open_val G c (W i) k).symm.trans
      (congrArg Subtype.val (congrFun (h' i) k))

variable [∀ k, Module.Finite C^∞⟮I, N; ℝ⟯ (G k)]
    [∀ k, Module.Projective C^∞⟮I, N; ℝ⟯ (G k)]

/-- Restriction to a parameter cover detects commutation on the entire CE algebra. -/
theorem globalFormMap_commutes_iff_open (b : GlobalFields J I σ G)
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)))
    (W : ι → Opens M) (hc : ∀ x : M, ∃ i, x ∈ W i) :
    (globalFormMap h G b).Commutes Q (ManifoldScalar.dg J M p) ↔
      ∀ i, (globalFormMap (h.change (ManifoldParameter.openInclusion J (W i))) G
        (globalFieldsChange G b (ManifoldParameter.openInclusion J (W i)))).Commutes
          Q (ManifoldScalar.dg J (W i) p) := by
  constructor
  · exact fun hd i => globalFormMap_commutes_change h G b
      (ManifoldParameter.openInclusion J (W i)) hd
  · intro hd z
    apply ManifoldScalar.ext_openCover W hc
    intro i
    have hi := hd i
    rw [globalFormMap_change] at hi
    exact (hi z).trans (ManifoldScalar.change_commutes (ManifoldParameter.openInclusion J (W i))
      p ((globalFormMap h G b).hom z)).symm

/-- Compatible local solutions for the same base map and differential glue uniquely. -/
theorem globalFields_gluingOpen_commutes
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)))
    (W : ι → Opens M) (hc : ∀ x : M, ∃ i, x ∈ W i)
    (a : ∀ i, GlobalFields J I (σ ∘ (Subtype.val : W i → M)) G)
    (he : ∀ i j (x : M) (hi : x ∈ W i) (hj : x ∈ W j) k,
      (a i k).val ⟨x, hi⟩ = (a j k).val ⟨x, hj⟩)
    (hd : ∀ i, (globalFormMap (h.change (ManifoldParameter.openInclusion J (W i))) G
      (a i)).Commutes Q (ManifoldScalar.dg J (W i) p)) :
    ∃! b : GlobalFields J I σ G, (globalFormMap h G b).Commutes Q (ManifoldScalar.dg J M p) ∧
      ∀ i, globalFieldsChange G b (ManifoldParameter.openInclusion J (W i)) = a i := by
  obtain ⟨b, hb, hu⟩ := globalFields_gluingOpen (σ := σ) G W hc a he
  refine ⟨b, ⟨(globalFormMap_commutes_iff_open h G b Q W hc).mpr ?_, hb⟩, fun c h' => hu c h'.2⟩
  intro i
  rw [hb i]
  exact hd i

end CE

end GlobalResolutions.Kernel
