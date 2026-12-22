module

public import Submersion.Graph.Summand
public import Submersion.Euclidean

/-!
# Transport of split module maps

Composition, restriction of scalars and a linear change of
source coordinates all preserve the exact splitting identity.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Fiber

open Graph

variable {A B S T V : Type} [CommRing A] [CommRing B] [CommRing S] [CommRing T] [CommRing V]
  {φ : A →+* S} {ψ : A →+* T} {χ : A →+* V}

theorem compose (h : Summand φ ψ) (l : Summand ψ χ) : Summand φ χ := by
  let _ := φ.toAlgebra
  let _ := ψ.toAlgebra
  let _ := χ.toAlgebra
  obtain ⟨i, r, e⟩ := h
  obtain ⟨j, s, b⟩ := l
  refine ⟨j.comp i, r.comp s, ?_⟩
  apply LinearMap.ext
  intro x
  have h₁ : s (j (i x)) = i x := LinearMap.congr_fun b _
  exact (congrArg r h₁).trans (LinearMap.congr_fun e x)

theorem scalars (h : Summand φ ψ) (f : B →+* A) :
    Summand (φ.comp f) (ψ.comp f) := by
  let _ := φ.toAlgebra
  let _ := ψ.toAlgebra
  let _ := (φ.comp f).toAlgebra
  let _ := (ψ.comp f).toAlgebra
  obtain ⟨i,r,e⟩ := h
  let j : S →ₗ[B] T :=
    { toFun := i
      map_add' := map_add i
      map_smul' := fun b x ↦ map_smul i (f b) x }
  let s : T →ₗ[B] S :=
    { toFun := r
      map_add' := map_add r
      map_smul' := fun b x ↦ map_smul r (f b) x }
  exact ⟨j, s, LinearMap.ext fun x ↦ LinearMap.congr_fun e x⟩

theorem split_maps (φ : A →+* S) (ψ : A →+* T) (i : S →+* T) (r : T →+* S)
    (up : ∀ a, i (φ a) = ψ a) (down : ∀ a, r (ψ a) = φ a) (back : ∀ x, r (i x) = x) :
    Summand φ ψ := by
  let _ := φ.toAlgebra
  let _ := ψ.toAlgebra
  let j : S →ₗ[A] T :=
    { toFun := i
      map_add' := map_add i
      map_smul' := fun a x ↦ by
        change i (φ a * x) = ψ a * i x
        rw [map_mul, up] }
  let s : T →ₗ[A] S :=
    { toFun := r
      map_add' := map_add r
      map_smul' := fun a x ↦ by
        change r (ψ a * x) = φ a * r x
        rw [map_mul, down] }
  exact ⟨j, s, LinearMap.ext back⟩

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem change_source {p : A →+* Smooth E} {q : A →+* Smooth F}
    (e : E ≃L[ℝ] F) (h : ∀ a, pull e e.contDiff (q a) = p a) : Summand p q := by
  apply split_maps _ _ (pull e.symm e.symm.contDiff) (pull e e.contDiff) _ h
  · exact fun g ↦ Subtype.ext (funext fun x ↦ congrArg g.val (e.symm_apply_apply x))
  intro a
  rw [← h]
  exact Subtype.ext (funext fun x ↦ congrArg (q a).val (e.apply_symm_apply x))

end Submersion.Fiber
