module

public import GlobalResolutions.FiberForm

@[expose] public section

/-!
# Reconstruction from scalar contractions

Use the pointwise coefficient action on real-valued functions. When evaluations
determine a scalar form, the range condition on all contractions determines
a unique tensor. A finite free presentation reduces this to finitely many
tests, including the empty family for a zero presentation.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE.FiberForm

variable {A X T G M U : Type*} [CommRing A] [AddCommGroup G] [Module A G]
    [AddCommGroup M] [Module A M] [NormedAddCommGroup U] [NormedSpace ℝ U] {k : ℕ}
    (χ : X → T → A →+* ℝ) (w : X → T → M →+ (U [⋀^Fin k]→L[ℝ] ℝ))
    (hw : ∀ x t (a : A) m v, w x t (a • m) v = χ x t a * w x t m v)

private def weights (U : Type*) (k : ℕ) : A →+* (X → T → (Fin k → U) → ℝ) :=
  RingHom.pi fun x => RingHom.pi fun t => RingHom.pi fun _ => χ x t

private def readScalar :
    let _ := (weights χ U k).toAlgebra
    M →ₗ[A] (X → T → (Fin k → U) → ℝ) := by
  let _ := (weights χ U k).toAlgebra
  refine ⟨⟨fun m x t v => w x t m v, ?_⟩, ?_⟩
  · intro m n
    funext x t v
    exact congrArg (fun f : U [⋀^Fin k]→L[ℝ] ℝ => f v) (map_add (w x t) m n)
  · intro a m
    funext x t v
    exact hw x t a m v

private def readFiber (b : FiberForm χ G U k) :
    let _ := (weights χ U k).toAlgebra
    (G →ₗ[A] A) →ₗ[A] (X → T → (Fin k → U) → ℝ) := by
  let _ := (weights χ U k).toAlgebra
  refine ⟨⟨contract b, ?_⟩, ?_⟩
  · intro l m
    funext x t v
    exact LinearMap.congr_fun (Fiber.test_add (χ x t) l m) (b x t v)
  · intro a l
    funext x t v
    exact LinearMap.congr_fun (Fiber.test_smul (χ x t) a l) (b x t v)

private theorem in_range (b : FiberForm χ G U k) (l : G →ₗ[A] A) :
    let _ := (weights χ U k).toAlgebra
    readFiber χ b l ∈ LinearMap.range (readScalar χ w hw) ↔
      ∃ m, ∀ x t v, w x t m v = contract b l x t v := by
  constructor
  · rintro ⟨m, h⟩
    exact ⟨m, fun x t v => congrFun (congrFun (congrFun h x) t) v⟩
  · rintro ⟨m, h⟩
    exact ⟨m, funext fun x => funext fun t => funext (h x t)⟩

theorem existsUnique_iff [Module.Finite A G] [Module.Projective A G]
    (he : ∀ m n, (∀ x t v, w x t m v = w x t n v) → m = n)
    (b : FiberForm χ G U k) :
    (∃! z : G ⊗[A] M, evaluate χ w hw z = b) ↔
      ∀ l, ∃ m, ∀ x t v, w x t m v = contract b l x t v := by
  let _ := (weights χ U k).toAlgebra
  have inj : Function.Injective (readScalar χ w hw) :=
    fun a b h => he a b fun x t v => congrFun (congrFun (congrFun h x) t) v
  have eq (z : G ⊗[A] M) : evaluate χ w hw z = b ↔
      ∀ l, readScalar χ w hw (tensorPair A G M z l) = readFiber χ b l := by
    constructor
    · rintro rfl l
      funext x t v
      exact (contract_evaluate χ w hw z l x t v).symm
    · intro h
      apply ext
      intro l x t v
      exact (contract_evaluate χ w hw z l x t v).trans
        (congrFun (congrFun (congrFun (h l) x) t) v)
  exact (existsUnique_congr eq).trans
    ((existsUnique_tensorPair_iff _ inj _).trans (forall_congr' (in_range χ w hw b)))

include hw in
theorem contractions_iff_coordinates {n : ℕ} {i : G →ₗ[A] Fin n → A}
    {r : (Fin n → A) →ₗ[A] G} (hi : r.comp i = LinearMap.id) (b : FiberForm χ G U k) :
    (∀ l, ∃ m, ∀ x t v, w x t m v = contract b l x t v) ↔
      ∀ j, ∃ m, ∀ x t v, w x t m v = contract b ((LinearMap.proj j).comp i) x t v := by
  let _ := (weights χ U k).toAlgebra
  exact (forall_congr' (in_range χ w hw b)).symm.trans
    ((dual_range_iff hi _ _).trans (forall_congr' fun j => in_range χ w hw b _))

end GlobalResolutions.Kernel.CE.FiberForm
