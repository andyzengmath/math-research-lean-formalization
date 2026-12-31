module

public import GlobalResolutions.SmoothPoint
public import GlobalResolutions.TensorReconstruction

@[expose] public section

/-!
# Sections along a smooth map

Pulling back smooth functions gives the scalar action on the source.
For a finite projective module, a field of vectors in the point fibers
comes from a unique tensor exactly when all its dual contractions are
smooth. Evaluation commutes with further pullback.
-/

open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M] {J : ModelWithCorners ℝ D K}
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners ℝ F H}
    {φ : M → N} (hφ : ContMDiff J I ∞ φ)

def sectionScalars : C^∞⟮I, N; ℝ⟯ →ₐ[ℝ] C^∞⟮J, M; ℝ⟯ where
  toFun f := f.comp ⟨φ, hφ⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem sectionScalars_apply (a : C^∞⟮I, N; ℝ⟯) (x : M) :
    sectionScalars hφ a x = a (φ x) := rfl

/-- Install this module locally when forming tensors along a self-map,
where both smooth function rings have the same underlying type. -/
abbrev sectionModule : Module C^∞⟮I, N; ℝ⟯ C^∞⟮J, M; ℝ⟯ :=
  let _ := (sectionScalars hφ).toRingHom.toAlgebra
  Algebra.toModule

abbrev SectionTensor (G : Type*) [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G] :=
  let _ := sectionModule hφ
  G ⊗[C^∞⟮I, N; ℝ⟯] C^∞⟮J, M; ℝ⟯

variable {G : Type*} [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G]

/-- Only the function factor uses the pulled scalar action, even when
both factors are smooth functions on the same manifold. -/
abbrev sectionTmul (g : G) (f : C^∞⟮J, M; ℝ⟯) : SectionTensor hφ G :=
  let _ := sectionModule hφ
  g ⊗ₜ[C^∞⟮I, N; ℝ⟯] f

def sectionEval (z : SectionTensor hφ G) (x : M) : Fiber (fiberPoint I (φ x)) G := by
  let _ := sectionModule hφ
  let _ := (fiberPoint I (φ x)).toAlgebra
  let ev : C^∞⟮J, M; ℝ⟯ →ₗ[C^∞⟮I, N; ℝ⟯] ℝ :=
    ⟨⟨fun f => f x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact TensorProduct.comm C^∞⟮I, N; ℝ⟯ G ℝ (TensorProduct.map LinearMap.id ev z)

theorem sectionEval_tmul (g : G) (f : C^∞⟮J, M; ℝ⟯) (x : M) :
    sectionEval hφ (sectionTmul hφ g f) x =
      f x • Fiber.sectionValue (fiberPoint I (φ x)) g := by
  let _ := (fiberPoint I (φ x)).toAlgebra
  exact TensorProduct.tmul_eq_smul_one_tmul (R := C^∞⟮I, N; ℝ⟯) (f x) g

section Reconstruction

variable [Module.Finite C^∞⟮I, N; ℝ⟯ G] [Module.Projective C^∞⟮I, N; ℝ⟯ G]

theorem sectionEval_test (z : SectionTensor hφ G) (l : G →ₗ[C^∞⟮I, N; ℝ⟯] C^∞⟮I, N; ℝ⟯)
    (x : M) :
    let _ := sectionModule hφ
    Fiber.test (fiberPoint I (φ x)) l (sectionEval hφ z x) =
      tensorPair C^∞⟮I, N; ℝ⟯ G C^∞⟮J, M; ℝ⟯ z l x := by
  let _ := sectionModule hφ
  let _ := (fiberPoint I (φ x)).toAlgebra
  rw [Fiber.test_eq_pair]
  dsimp only [sectionEval]
  rw [TensorProduct.comm_comm, tensorPair_map]
  rfl

theorem sectionEval_existsUnique_iff (b : ∀ x, Fiber (fiberPoint I (φ x)) G) :
    (∃! z : SectionTensor hφ G, sectionEval hφ z = b) ↔
      ∀ l : G →ₗ[C^∞⟮I, N; ℝ⟯] C^∞⟮I, N; ℝ⟯,
        ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun x => Fiber.test (fiberPoint I (φ x)) l (b x)) := by
  let _ := sectionModule hφ
  let _ := (RingHom.pi fun x => fiberPoint I (φ x)).toAlgebra
  let e : C^∞⟮J, M; ℝ⟯ →ₗ[C^∞⟮I, N; ℝ⟯] (M → ℝ) :=
    ⟨⟨fun f => f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have he : Function.Injective e := fun _ _ h => ContMDiffMap.coe_injective h
  let w : (G →ₗ[C^∞⟮I, N; ℝ⟯] C^∞⟮I, N; ℝ⟯) →ₗ[C^∞⟮I, N; ℝ⟯] (M → ℝ) :=
    { toFun l x := Fiber.test (fiberPoint I (φ x)) l (b x)
      map_add' l m := funext fun x =>
        LinearMap.congr_fun (Fiber.test_add (fiberPoint I (φ x)) l m) (b x)
      map_smul' a l := funext fun x =>
        LinearMap.congr_fun (Fiber.test_smul (fiberPoint I (φ x)) a l) (b x) }
  have eq (z : SectionTensor hφ G) : sectionEval hφ z = b ↔
      ∀ l, e (tensorPair _ G _ z l) = w l := by
    constructor
    · rintro rfl l
      exact funext fun x => (sectionEval_test hφ z l x).symm
    · intro h
      funext x
      exact Fiber.ext fun l => (sectionEval_test hφ z l x).trans (congrFun (h l) x)
  refine (existsUnique_congr eq).trans ((existsUnique_tensorPair_iff e he w).trans
    (forall_congr' fun l => ?_))
  change w l ∈ LinearMap.range e ↔ ContMDiff J 𝓘(ℝ, ℝ) ∞ (w l)
  constructor
  · rintro ⟨f, hf⟩
    rw [← hf]
    exact f.contMDiff
  · exact fun hl => ⟨⟨w l, hl⟩, rfl⟩

end Reconstruction

variable {Y L R : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace L] [TopologicalSpace R] [ChartedSpace L R]
    {J' : ModelWithCorners ℝ Y L} {ψ : R → M} (hψ : ContMDiff J' J ∞ ψ)

def sectionChange (z : SectionTensor hφ G) : SectionTensor (hφ.comp hψ) G := by
  let _ := sectionModule hφ
  let _ := sectionModule (hφ.comp hψ)
  let f : C^∞⟮J, M; ℝ⟯ →ₗ[C^∞⟮I, N; ℝ⟯] C^∞⟮J', R; ℝ⟯ :=
    ⟨(sectionScalars hψ).toAddMonoidHom, fun _ _ => rfl⟩
  exact TensorProduct.map LinearMap.id f z

theorem sectionEval_change (z : SectionTensor hφ G) (y : R) :
    sectionEval (hφ.comp hψ) (sectionChange hφ hψ z) y = sectionEval hφ z (ψ y) := by
  let _ := sectionModule hφ
  let _ := sectionModule (hφ.comp hψ)
  let _ := (fiberPoint I (φ (ψ y))).toAlgebra
  dsimp only [sectionEval, sectionChange]
  rw [TensorProduct.map_map]
  rfl

end GlobalResolutions.Kernel.CE
