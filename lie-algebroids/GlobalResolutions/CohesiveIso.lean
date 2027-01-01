module

public import GlobalResolutions.CohesiveInternal
import Mathlib.Algebra.Ring.GeomSum

/-!
# Closed isomorphisms of cohesive modules

Let `𝓑` be a commutative dg algebra with functions `f : A → B`. A closed isomorphism of degree zero
from a cohesive module `E` over `𝓑` to a cohesive module `E'` is a right linear map `U` of degree
zero with `d U = 0` which has an inverse of the same kind (`CohesiveModule.ClosedIso`). These are
the isomorphisms in the category of the cohesive modules with the closed morphisms of degree zero.

* There are identities, inverses and compositions (`ClosedIso.refl`, `ClosedIso.symm`,
  `ClosedIso.trans`), and the extension of scalars of a closed isomorphism is a closed isomorphism
  (`ClosedIso.map`).
* If a closed morphism of degree zero has an inverse which is a right linear map of degree zero,
  then the inverse is closed (`ClosedIso.ofInverse`).
* If `κ` is a nilpotent right linear map of degree zero, then `1 - κ` has the inverse `∑ κ ^ j`
  (`GradedProjective.Hom.exists_inverse_of_pow_eq_zero`).
-/

@[expose] public section

noncomputable section

open HolFol GlobalResolutions.Kernel.Balanced

namespace GlobalResolutions

universe u v v' w

variable {A : Type u} [CommRing A] [Algebra ℝ A] {B : Type v} [Ring B] [Algebra ℝ B]
  {𝓑 : Cdga ℝ B} {f : 𝓑.Functions A}

/-! ### Right linear maps of degree zero -/

namespace GradedProjective.Hom

variable {V W : GradedProjective.{u, w} A}

/-- The powers of a right linear map of degree zero are right linear maps of degree zero. -/
theorem pow_mem (κ : Hom V V f 0) (j : ℕ) :
    (κ.1 : Module.End ℝ (V.Tensor f)) ^ j ∈ Hom V V f 0 := by
  induction j with
  | zero => exact (Hom.id V f).2
  | succ j ih =>
    rw [pow_succ]
    exact (comp ⟨_, ih⟩ κ (add_zero 0)).2

/-- If a right linear map `κ` of degree zero is nilpotent, then `1 - κ` has an inverse, which is a
right linear map of degree zero. -/
theorem exists_inverse_of_pow_eq_zero (κ : Hom V V f 0) {n : ℕ}
    (h : (κ.1 : Module.End ℝ (V.Tensor f)) ^ n = 0) :
    ∃ G : Hom V V f 0, comp G (Hom.id V f - κ) (add_zero 0) = Hom.id V f ∧
      comp (Hom.id V f - κ) G (add_zero 0) = Hom.id V f := by
  refine ⟨⟨∑ j ∈ Finset.range n, (κ.1 : Module.End ℝ (V.Tensor f)) ^ j,
    sum_mem fun j _ => pow_mem κ j⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · refine (geom_sum_mul_neg (κ.1 : Module.End ℝ (V.Tensor f)) n).trans ?_
    rw [h, sub_zero]
    rfl
  · refine (mul_neg_geom_sum (κ.1 : Module.End ℝ (V.Tensor f)) n).trans ?_
    rw [h, sub_zero]
    rfl

/-- If `𝓑` has no elements of negative degree, then the right linear maps preserve the elements of
positive degree. -/
theorem apply_mem_positive (h : 𝓑.IsNonneg) {m : ℤ} (F : Hom V W f m) {z : V.Tensor f}
    (hz : z ∈ V.tensorSpan f 𝓑.positive) : F.1 z ∈ W.tensorSpan f 𝓑.positive := by
  have h' : V.tensorSpan f 𝓑.positive ≤ (W.tensorSpan f 𝓑.positive).comap F.1 :=
    tensorSpan_le.2 fun x b hb => by
      rw [Submodule.mem_comap, apply_tmul]
      exact act_mem_tensorSpan (S := ⊤) (fun c _ => h.mul_mem_positive_left c hb)
        (by rw [tensorSpan_top]; trivial)
  exact h' hz

end GradedProjective.Hom

/-! ### Closed isomorphisms -/

namespace CohesiveModule

open GradedProjective

/-- A closed isomorphism of degree zero from `E` to `E'`: a right linear map `U` of degree zero with
`d U = 0` together with a two-sided inverse of the same kind. -/
structure ClosedIso (E E' : CohesiveModule.{u, v, w} f) where
  /-- The isomorphism `U` from `E` to `E'`. -/
  hom : E.Hom E' 0
  /-- The inverse of `U`. -/
  inv : E'.Hom E 0
  /-- The map `U` is closed. -/
  dHom_hom : E.dHom E' (zero_add 1) hom = 0
  /-- The inverse is closed. -/
  dHom_inv : E'.dHom E (zero_add 1) inv = 0
  /-- The map `inv` is a left inverse of `U`. -/
  inv_comp_hom : Hom.comp inv hom (add_zero 0) = Hom.id E.toGradedProjective f
  /-- The map `inv` is a right inverse of `U`. -/
  hom_comp_inv : Hom.comp hom inv (add_zero 0) = Hom.id E'.toGradedProjective f

namespace ClosedIso

variable {E E' E'' : CohesiveModule.{u, v, w} f}

theorem inv_apply_hom_apply (U : ClosedIso E E') (z : E.Tensor f) : U.inv.1 (U.hom.1 z) = z :=
  LinearMap.congr_fun (congrArg Subtype.val U.inv_comp_hom) z

theorem hom_apply_inv_apply (U : ClosedIso E E') (z : E'.Tensor f) : U.hom.1 (U.inv.1 z) = z :=
  LinearMap.congr_fun (congrArg Subtype.val U.hom_comp_inv) z

/-- A morphism `U` of degree zero is closed if and only if it commutes with the
superconnections. -/
theorem dHom_eq_zero_iff {U : E.Hom E' 0} :
    E.dHom E' (zero_add 1) U = 0 ↔ ∀ z, E'.D (U.1 z) = U.1 (E.D z) := by
  constructor
  · intro h z
    have h' : (E.dHom E' (zero_add 1) U).1 z = 0 := by rw [h]; rfl
    rwa [dHom_apply, koszul_zero, one_smul, sub_eq_zero] at h'
  · intro h
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    rw [dHom_apply, koszul_zero, one_smul, h, sub_self]
    rfl

/-- If a closed morphism `U` of degree zero has an inverse which is a right linear map of degree
zero, then `U` is a closed isomorphism. -/
def ofInverse (U : E.Hom E' 0) (hU : E.dHom E' (zero_add 1) U = 0) (T : E'.Hom E 0)
    (h : Hom.comp T U (add_zero 0) = Hom.id E.toGradedProjective f)
    (h' : Hom.comp U T (add_zero 0) = Hom.id E'.toGradedProjective f) : ClosedIso E E' where
  hom := U
  inv := T
  dHom_hom := hU
  dHom_inv := dHom_eq_zero_iff.2 fun z => by
    have h1 (z : E.Tensor f) : T.1 (U.1 z) = z :=
      LinearMap.congr_fun (congrArg Subtype.val h) z
    have h2 (z : E'.Tensor f) : U.1 (T.1 z) = z :=
      LinearMap.congr_fun (congrArg Subtype.val h') z
    rw [← h1 (E.D (T.1 z)), ← dHom_eq_zero_iff.1 hU, h2]
  inv_comp_hom := h
  hom_comp_inv := h'

variable (E) in
/-- The identity. -/
def refl : ClosedIso E E where
  hom := Hom.id E.toGradedProjective f
  inv := Hom.id E.toGradedProjective f
  dHom_hom := dHom_id _
  dHom_inv := dHom_id _
  inv_comp_hom := rfl
  hom_comp_inv := rfl

/-- The inverse of a closed isomorphism. -/
def symm (U : ClosedIso E E') : ClosedIso E' E where
  hom := U.inv
  inv := U.hom
  dHom_hom := U.dHom_inv
  dHom_inv := U.dHom_hom
  inv_comp_hom := U.hom_comp_inv
  hom_comp_inv := U.inv_comp_hom

/-- The composition of two closed isomorphisms. -/
def trans (U : ClosedIso E E') (U' : ClosedIso E' E'') : ClosedIso E E'' where
  hom := Hom.comp U'.hom U.hom (add_zero 0)
  inv := Hom.comp U.inv U'.inv (add_zero 0)
  dHom_hom := dHom_eq_zero_iff.2 fun z => by
    rw [Hom.comp_apply, Hom.comp_apply, dHom_eq_zero_iff.1 U'.dHom_hom,
      dHom_eq_zero_iff.1 U.dHom_hom]
  dHom_inv := dHom_eq_zero_iff.2 fun z => by
    rw [Hom.comp_apply, Hom.comp_apply, dHom_eq_zero_iff.1 U.dHom_inv,
      dHom_eq_zero_iff.1 U'.dHom_inv]
  inv_comp_hom := Subtype.ext <| LinearMap.ext fun z => by
    change U.inv.1 (U'.inv.1 (U'.hom.1 (U.hom.1 z))) = z
    rw [inv_apply_hom_apply, inv_apply_hom_apply]
  hom_comp_inv := Subtype.ext <| LinearMap.ext fun z => by
    change U'.hom.1 (U.hom.1 (U.inv.1 (U'.inv.1 z))) = z
    rw [hom_apply_inv_apply, hom_apply_inv_apply]

/-- The extension of scalars of a closed isomorphism. -/
def map {B' : Type v'} [Ring B'] [Algebra ℝ B'] {𝓑' : Cdga ℝ B'} {f' : 𝓑'.Functions A}
    (φ : CdgaHom 𝓑 𝓑') (hφ : φ.IsOver f f') (U : ClosedIso E E') :
    ClosedIso (E.map φ hφ) (E'.map φ hφ) where
  hom := Hom.map φ hφ U.hom
  inv := Hom.map φ hφ U.inv
  dHom_hom := by rw [← map_dHom, U.dHom_hom, map_zero]
  dHom_inv := by rw [← map_dHom, U.dHom_inv, map_zero]
  inv_comp_hom := by rw [← Hom.map_comp, U.inv_comp_hom, Hom.map_id]
  hom_comp_inv := by rw [← Hom.map_comp, U.hom_comp_inv, Hom.map_id]

/-- A closed isomorphism from `(V, D₁)` to `(W, D₁')` is a closed isomorphism from `(V, D₂)` to
`(W, D₂')` if `D₁ = D₂` and `D₁' = D₂'`. -/
def congr {V W : GradedProjective.{u, w} A} {D₁ D₂ : Connection (V.tensor f) 𝓑.differential}
    {D₁' D₂' : Connection (W.tensor f) 𝓑.differential} (h : D₁ = D₂) (h' : D₁' = D₂')
    (U : ClosedIso (CohesiveModule.mk V D₁) (CohesiveModule.mk W D₁')) :
    ClosedIso (CohesiveModule.mk V D₂) (CohesiveModule.mk W D₂') where
  hom := U.hom
  inv := U.inv
  dHom_hom := by cases h; cases h'; exact U.dHom_hom
  dHom_inv := by cases h; cases h'; exact U.dHom_inv
  inv_comp_hom := U.inv_comp_hom
  hom_comp_inv := U.hom_comp_inv

end ClosedIso

end CohesiveModule

end GlobalResolutions
