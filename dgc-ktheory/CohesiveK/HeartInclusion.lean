module

public import CohesiveK.FiniteHeart
public import CohesiveK.HoKZero
public import CohesiveK.StalkHom

/-!
# The fully faithful inclusion of the heart in H⁰

The functor extends the given horizontal maps to total right modules.
For every categorical short exact row, every cone of its first arrow is
isomorphic to the last object. The ordinary K₀ isomorphism is induced
by this same functor.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open CategoryTheory Function

universe u v w

variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] {J : Type w} (A : Positive k ι J)

/-- The inclusion from horizontal maps to commutator cohomology. -/
def heartFunctor : A.Heart ⥤ Bounded A where
  obj M := stalk 0 M
  map f := (stalk_map 0 (Rep.horizontal f)).closed.hom
  map_id M := by
    apply Closed.class_congr
    exact LinearMap.ext fun _ ↦ extendMap_id _
  map_comp f g := by
    rw [Closed.hom_comp]
    apply Closed.class_congr
    exact LinearMap.ext fun x ↦ (extendMap_comp (A := A) f.val g.val x).symm

variable {A} {M N T : A.Heart}

theorem heartFunctor_map (f : M ⟶ N) :
    (heartFunctor A).map f = (stalk_map 0 (Rep.horizontal f)).closed.hom := rfl

/-- Restriction to the coefficient space is the inverse map on morphisms. -/
theorem heartFunctor_inverse (f : M ⟶ N) :
    (stalkHZero M N ((heartFunctor A).map f)).val = f.val := by
  rw [heartFunctor_map, Closed.hom, stalkHZero_class]
  rfl

variable (A)

def heartFullyFaithful : (heartFunctor A).FullyFaithful where
  preimage {M N} u := stalkHZero M N u
  map_preimage {M N} _ := (stalkHZero M N).injective (Subtype.ext (heartFunctor_inverse _))
  preimage_map f := Subtype.ext (heartFunctor_inverse f)

instance heartFull : (heartFunctor A).Full := (heartFullyFaithful A).full

instance heartFaithful : (heartFunctor A).Faithful := (heartFullyFaithful A).faithful

/-- The Hom equivalence is k-linear. -/
def heartHomEquiv (M N : A.Heart) : (M ⟶ N) ≃ₗ[k] ((heartFunctor A).obj M ⟶
    (heartFunctor A).obj N) := (stalkHZero M N).symm

theorem heartHomEquiv_apply {M N : A.Heart} (f : M ⟶ N) :
    heartHomEquiv A M N f = (heartFunctor A).map f :=
  (stalkHZero M N).symm_apply_eq.mpr (Subtype.ext (heartFunctor_inverse f).symm)

variable {A}

/-- In a short exact sequence, the isomorphism class of the quotient is
the cone class of the specified first arrow of H⁰. -/
theorem heartFunctor_cone (i : M ⟶ N) (p : N ⟶ T) (w : i ≫ p = 0)
    (h : (ShortComplex.mk i p w).ShortExact) :
    coneClass ((heartFunctor A).map i) = ((heartFunctor A).obj T).objClass := by
  obtain ⟨inj, e, surj⟩ := (Rep.shortExact_iff i p w).mp h
  have hi := (stalk_map 0 (Rep.horizontal i)).closed
  have hp := (stalk_map 0 (Rep.horizontal p)).closed
  have zero (x : (stalk 0 M).Space) : extendMap A p.val (extendMap A i.val x) = 0 := by
    have eq : p.val.comp i.val = 0 := LinearMap.ext e.apply_apply_eq_zero
    rw [extendMap_comp, eq, extendMap_zero]
  obtain ⟨B, t, q, c, hq, ⟨g, hg, hl, hr⟩, _⟩ := exact_triangle hi hp zero inj e surj
  have hc : ConeOf ((heartFunctor A).map i) B := ⟨_, hi, t, rfl, c⟩
  exact hc.coneClass_eq.trans (objClass_eq.mpr ⟨q, g, hq, hg, hl, hr⟩)

variable (A)

/-- Inclusion of the abelian category induces the comparison on K₀. -/
def heartToHo : Rep.K₀ A.equations ≃+ HoK₀ A :=
  ((stalkEquiv A).trans (triangleEquiv A)).trans (hoEquiv A)

theorem heartToHo_cls (M : A.Heart) :
    heartToHo A (Rep.cls M) = ((heartFunctor A).obj M).hoClass := by
  change toHo A (toTriangles A (inclusion A (Rep.cls M))) = _
  rw [inclusion_cls, toTriangles_cls, toHo_cls]
  rfl

end CohesiveK.Bounded
