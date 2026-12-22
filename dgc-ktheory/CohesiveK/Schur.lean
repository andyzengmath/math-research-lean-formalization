module

public import CohesiveK.Operators
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Scalar endomorphisms of simple flat connections

A horizontal endomorphism over an algebraically closed field has an
eigenvalue. Subtracting that scalar leaves a horizontal map with kernel.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Rep

open Function Module LinearMap

universe u v

variable {k : Type u} [Field k] {ι : Type v} {P : Set (FreeAlgebra k ι)}
  {S T : Rep P}

theorem Simple.orthogonal (hs : S.Simple) (ht : T.Simple) (hne : ¬ S.Iso T)
    {f : S.V →ₗ[k] T.V} (hf : S.Hom T f) : f = 0 :=
  (hs.bijective_or_zero ht hf).resolve_left (fun b ↦ hne (hf.iso_of_bijective b))

/-- Schur's lemma in the horizontal-map description of the heart. -/
theorem Simple.scalar [IsAlgClosed k] (hs : S.Simple) {f : Module.End k S.V}
    (hf : S.Hom S f) : ∃! c : k, f = c • LinearMap.id := by
  have : Nontrivial S.V := hs.1
  obtain ⟨a, ha⟩ := f.exists_eigenvalue
  obtain ⟨x, hx⟩ := ha.exists_hasEigenvector
  let g := f - a • LinearMap.id
  have hg : S.Hom S g := by
    intro i v
    simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, id_apply, map_sub, map_smul, hf i v]
  have hz : g x = 0 := sub_eq_zero.mpr hx.apply_eq_smul
  have zero : g = 0 :=
    (hs.injective_or_zero hg).resolve_left (fun h ↦ hx.2 (h (hz.trans (map_zero g).symm)))
  refine ⟨a, sub_eq_zero.mp zero, fun b hb ↦ ?_⟩
  exact smul_left_injective k hx.2 ((DFunLike.congr_fun hb x).symm.trans hx.apply_eq_smul)

end CohesiveK.Rep
