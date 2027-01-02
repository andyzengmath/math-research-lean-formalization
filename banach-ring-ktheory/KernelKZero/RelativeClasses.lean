module

public import KernelJets.ScalarRelative
public import KernelKZero.FiniteRankApproximation

/-!
# Maps between groups `K_{ℂ,0}` and classes of idempotents

A homomorphism `f : D → E` of complex algebras without unit sends the class of an idempotent `x` to
the class of `f x` (`scalarRelMap_relCls`). So if `K_{ℂ,0}(D)` is infinite cyclic with the generator
`[x]` and `K_{ℂ,0}(E)` is infinite cyclic with the generator `[f x]`, then `f` induces an
isomorphism of these groups (`scalarRelMap_bijective`).
-/

@[expose] public section

open BanachK EndpointMatrices KernelJets

namespace KernelKZero

variable {D E : Type*} [NonUnitalRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D]
  [NonUnitalRing E] [Module ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]

/-- The classes of equal idempotents are equal. -/
theorem relCls_congr {x y : D} (h : x = y) (hx : IsIdempotentElem x) (hy : IsIdempotentElem y) :
    relCls x hx = relCls y hy := by
  subst h
  rfl

/-- The image of the class of an idempotent is the class of its image. -/
theorem scalarRelMap_relCls (f : D →ₙₐ[ℂ] E) {x : D} (hx : IsIdempotentElem x)
    (hfx : IsIdempotentElem (f x)) : scalarRelMap f (relCls x hx) = relCls (f x) hfx := by
  refine Subtype.ext ?_
  rw [coe_scalarRelMap, coe_relCls, coe_relCls, elemCls, elemCls, KZero.map_cls]
  refine KZero.cls_eq_of_equiv _ _ ?_
  have h : (Matrix.of fun _ _ : Fin 1 ↦ (x : Unitization ℂ D)).map (unitizationMap f) =
      Matrix.of fun _ _ : Fin 1 ↦ ((f x : E) : Unitization ℂ E) := by
    refine Matrix.ext fun _ _ ↦ ?_
    change unitizationMap f (x : Unitization ℂ D) = ((f x : E) : Unitization ℂ E)
    rw [unitizationMap_apply, Unitization.fst_inr, Unitization.snd_inr, Unitization.inl_zero,
      zero_add]
  rw [h]
  exact .refl (isIdempotentElem_of (isIdempotentElem_inr hfx))

/-- Let `K_{ℂ,0}(D)` be infinite cyclic with the generator `[x]`, and let `K_{ℂ,0}(E)` be infinite
cyclic with the generator `[f x]`. Then `f` induces an isomorphism of these groups. -/
theorem scalarRelMap_bijective {f : D →ₙₐ[ℂ] E} {x : D} {y : E} {hx : IsIdempotentElem x}
    {hy : IsIdempotentElem y} (hxy : f x = y)
    (h₁ : Function.Bijective fun n : ℤ ↦ n • relCls x hx)
    (h₂ : Function.Bijective fun n : ℤ ↦ n • relCls y hy) :
    Function.Bijective (scalarRelMap f) := by
  subst hxy
  refine (Function.Bijective.of_comp_iff _ h₁).1 ?_
  convert h₂ using 1
  funext n
  rw [Function.comp_apply, map_zsmul, scalarRelMap_relCls f hx hy]

end KernelKZero
